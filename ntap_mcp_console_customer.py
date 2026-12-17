#!/usr/bin/env python3
"""NetApp Customer MCP - Digital Advisor Console test interface.

A single-file local web app (Python standard library only). It talks to NetApp's
Digital Advisor MCP server and shows everything the logged-in token can see.

HOW IT IS PUT TOGETHER
  Python server (this file)           Browser page (the PAGE string at the bottom)
  -------------------------           --------------------------------------------
  - MCP client + pacer/retries   <--  - tabs, scope picker, tables, exports
  - environment discovery             - every call goes to /api/* on 127.0.0.1
  - .xlsx writer, AutoSupport         - the browser never sees the NetApp token
    downloader, local HTTP API

DATA FLOW
  1. Connect: MCP "initialize", then "tools/list" (a tab is built for each data tool).
  2. Discover ("My environment"): page the `inventory` tool with no filters to list
     every system, plus customer, site and cluster names (see discover()).
  3. Each tab polls its tool per target (all / site / cluster) and shows the rows.

SECURITY NOTES
  - The MCP server address is not part of this file. Enter it on the Connection page (it is
    saved to ~/.config/aiq/server.json on this computer) or set AIQ_MCP_URL.
  - The token is read from AIQ_TOKEN, or ~/.config/aiq/mcp.json if the user opted
    to save it (file mode 600). It is scrubbed from logs and error messages.
  - The local API needs a random per-run key (X-AIQ-Key) and a localhost Host header.

Run:        python3 ntap_mcp_console_customer.py
Optional:   AIQ_MCP_URL (the MCP server address; otherwise enter it on the Connection
            page and it is remembered), AIQ_PORT, AIQ_NO_BROWSER=1

HOW TO PROVIDE YOUR TOKEN
  The token stays on this computer. The browser never sees it and it never appears in
  logs. There are three ways to give it to the app; pick one.

  1. Type it in (simplest).
     Start the app, open the Connection page, paste your Digital Advisor personal
     access token and select Connect. It is kept in memory only and is gone when you
     stop the app.

  2. Type it in and save it for next time.
     Same as above, but tick "Save token on this computer" before selecting Connect.
     The token is written to ~/.config/aiq/mcp.json (readable only by you), and the
     app connects with it automatically on the next start. Select "Forget saved token"
     on the Connection page to delete that file.

  3. Set AIQ_TOKEN before starting the app (nothing is written to disk).
       macOS / Linux (Terminal):
           export AIQ_TOKEN='paste-your-token-here'
           python3 ntap_mcp_console_customer.py
       Windows (PowerShell):
           $env:AIQ_TOKEN = 'paste-your-token-here'
           python3 ntap_mcp_console_customer.py
       Windows (Command Prompt):
           set AIQ_TOKEN=paste-your-token-here
           python3 ntap_mcp_console_customer.py
     The variable only lasts for that terminal window. Do not put the token inside this
     file or in any file you share or commit to a repository.

  Where to get a token: create a personal access token in NetApp Digital Advisor, and
  regenerate it if you think it has been exposed.
"""
import collections
import concurrent.futures
import html
import io
import json
import os
import random
import re
import socket
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
import zipfile
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

# Shown in the page header and on startup. Change BUILD whenever the file changes.
VERSION = "1.0.0"
BUILD = "2026-12-16.18"

# Where to connect. Not stored in this file: it comes from AIQ_MCP_URL or from the address the
# person entered on the Connection page (saved in SERVER_FILE). Empty until one of those is set.
MCP_URL = os.environ.get("AIQ_MCP_URL", "").strip()
# Local files: saved token (optional), settings, and the AutoSupport download root.
CONF_DIR = os.path.expanduser("~/.config/aiq")
TOKEN_FILE = os.path.join(CONF_DIR, "mcp.json")
SETTINGS_FILE = os.path.join(CONF_DIR, "settings.json")
SERVER_FILE = os.path.join(CONF_DIR, "server.json")
ASUP_ROOT = os.path.expanduser("~/Downloads/ASUPDownloads")
# MCP protocol revision we ask for; the server may negotiate a different one.
PROTO = "2025-06-18"

# ----------------------------------------------------------------- state ----


# ----------------------------------------------------------------- state ----
# Process-wide state: the token, the discovered environment, and the local API key.
class State:
    token = None
    token_source = None
    error = None
    env = None
    disc = []
    api_key = "%032x" % random.SystemRandom().getrandbits(128)


ST = State()
# User-editable settings (Settings tab). Saved to settings.json. Never holds the token.
DEFAULTS = {"delay": 0.3, "max_inflight": 3, "asup_concurrency": 2, "asup_delay": 0.5,
            "discovery_search": "", "discovery_query": ""}
SETTINGS = dict(DEFAULTS)
# Rolling in-memory call log shown on the Log tab (tokens are scrubbed before storing).
LOG = collections.deque(maxlen=1500)


# Remove the token (and any 'Bearer ...' text) from a string before it is logged or shown.
def scrub(s):
    s = str(s)
    if ST.token:
        s = s.replace(ST.token, "***")
    return re.sub(r"(?i)(bearer\s+)[A-Za-z0-9._~+/=-]+", r"\1***", s)


# Append a timestamped, scrubbed line to the call log.
def log(msg):
    LOG.append({"t": time.strftime("%H:%M:%S"), "msg": scrub(msg)})


# Token lookup order: AIQ_TOKEN environment variable first, then the saved JSON file.
def load_token():
    t = os.environ.get("AIQ_TOKEN", "").strip()
    if t:
        ST.token, ST.token_source = t, "environment variable AIQ_TOKEN"
        return
    try:
        with open(TOKEN_FILE) as f:
            t = (json.load(f).get("token") or "").strip()
        if t:
            ST.token, ST.token_source = t, TOKEN_FILE
    except (OSError, ValueError):
        pass


# Check an MCP server address typed by the user. https is required (the token is sent with every
# request); plain http is allowed only for this computer, e.g. a local test server.
def clean_url(u):
    u = (u or "").strip()
    p = urllib.parse.urlparse(u)
    if p.scheme not in ("http", "https") or not p.netloc:
        raise MCPError("Enter the full MCP server address, starting with https://")
    if p.scheme == "http" and p.hostname not in ("127.0.0.1", "localhost"):
        raise MCPError("The MCP server address must start with https:// so your token is sent securely.")
    return u


# Use a new server address and remember it for next time (it is not a secret, but the file is
# still owner-only). Any open session with the old server is dropped.
def set_server(u, save=True):
    global MCP_URL
    MCP_URL = clean_url(u)
    MC.connected, MC.session, MC.tools = False, None, []
    if save:
        os.makedirs(CONF_DIR, mode=0o700, exist_ok=True)
        fd = os.open(SERVER_FILE, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w") as f:
            json.dump({"url": MCP_URL}, f)


# At startup: AIQ_MCP_URL wins, otherwise the address saved on the last run.
def load_server():
    global MCP_URL
    if MCP_URL:
        return
    try:
        with open(SERVER_FILE) as f:
            MCP_URL = clean_url(json.load(f).get("url"))
    except (OSError, ValueError, MCPError):
        pass


# Write the token to a new owner-only (mode 600) JSON file. Only called if the user ticked 'save'.
def save_token(t):
    os.makedirs(CONF_DIR, mode=0o700, exist_ok=True)
    fd = os.open(TOKEN_FILE, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w") as f:
        json.dump({"token": t}, f)
    os.chmod(TOKEN_FILE, 0o600)
    ST.token, ST.token_source = t, TOKEN_FILE


# Load saved settings, ignoring unknown keys.
def load_settings():
    try:
        with open(SETTINGS_FILE) as f:
            SETTINGS.update({k: v for k, v in json.load(f).items() if k in DEFAULTS})
    except (OSError, ValueError):
        pass


# Persist settings (pacing values, AutoSupport options, optional GraphQL discovery query).
def save_settings():
    os.makedirs(CONF_DIR, mode=0o700, exist_ok=True)
    with open(SETTINGS_FILE, "w") as f:
        json.dump(SETTINGS, f)


# ----------------------------------------------------------------- pacer ----


# ----------------------------------------------------------------- pacer ----
# One shared pacer for every MCP call: a minimum delay between call starts plus a
# cap on calls in flight. Settings can change while running; values are re-read each call.
class Pacer:
    """One pacer for every MCP call: min delay between starts + max in flight."""

    def __init__(self):
        self.cv = threading.Condition()
        self.inflight = 0
        self.next_time = 0.0

    def acquire(self):
        with self.cv:
            while self.inflight >= max(1, int(SETTINGS["max_inflight"])):
                self.cv.wait()
            self.inflight += 1
            now = time.time()
            t = max(now, self.next_time)
            self.next_time = t + max(0.0, float(SETTINGS["delay"]))
        if t > now:
            time.sleep(t - now)

    def release(self):
        with self.cv:
            self.inflight -= 1
            self.cv.notify()


# The single shared instance used by the MCP client and the AutoSupport downloader.
PACER = Pacer()


# Error types: any MCP failure / token rejected (401, 403) / session expired (404).
class MCPError(Exception):
    pass


class AuthError(MCPError):
    pass


class SessionExpired(MCPError):
    pass


# Read a JSON-RPC reply. Servers may answer with plain JSON or a text/event-stream (SSE);
# for SSE we pick the event whose id matches our request.
def parse_body(body, ctype, want_id):
    text = body.decode("utf-8", "replace")
    if "event-stream" in ctype:
        data, found = [], None
        for line in text.splitlines() + [""]:
            if line.startswith("data:"):
                data.append(line[5:].strip())
            elif line == "" and data:
                try:
                    obj = json.loads("\n".join(data))
                    if isinstance(obj, dict) and ("result" in obj or "error" in obj) and \
                            (want_id is None or obj.get("id") == want_id):
                        found = obj
                except ValueError:
                    pass
                data = []
        if found is None:
            raise MCPError("no JSON-RPC reply in event stream")
        return found
    try:
        return json.loads(text)
    except ValueError:
        raise MCPError("reply was not JSON: " + text[:200])


# Minimal MCP client over streamable HTTP (JSON-RPC 2.0): initialize, tools/list, tools/call.
class MCP:
    def __init__(self):
        self.session = None
        self.proto = PROTO
        self.tools = []
        self.connected = False
        self.lock = threading.RLock()
        self._id = 0

    def next_id(self):
        with self.lock:
            self._id += 1
            return self._id

    # One HTTP POST through the pacer. Retries up to 5 times on 429, 5xx and network errors with
    # increasing waits that respect Retry-After. 401/403 stop immediately (token problem).
    def _http(self, payload, label):
        data = json.dumps(payload).encode()
        attempt = 0
        while True:
            reason, retry_after = None, None
            PACER.acquire()
            try:
                headers = {"Content-Type": "application/json",
                           "Accept": "application/json, text/event-stream",
                           "Authorization": "Bearer " + (ST.token or "")}
                if self.session:
                    headers["Mcp-Session-Id"] = self.session
                if payload.get("method") != "initialize":
                    headers["MCP-Protocol-Version"] = self.proto
                req = urllib.request.Request(MCP_URL, data=data, headers=headers, method="POST")
                t0 = time.time()
                try:
                    with urllib.request.urlopen(req, timeout=120) as r:
                        body, ctype, hdrs = r.read(), r.headers.get("Content-Type", ""), r.headers
                    log("%s ok %.1fs" % (label, time.time() - t0))
                    return ctype, hdrs, body
                except urllib.error.HTTPError as e:
                    code = e.code
                    detail = e.read()[:200].decode("utf-8", "replace")
                    if code in (401, 403):
                        raise AuthError("HTTP %d: token rejected or not allowed" % code)
                    if code == 404 and self.session and payload.get("method") != "initialize":
                        raise SessionExpired("session expired")
                    if code == 429 or code >= 500:
                        reason = "HTTP %d" % code
                        retry_after = e.headers.get("Retry-After")
                    else:
                        raise MCPError("HTTP %d: %s" % (code, detail))
                except (urllib.error.URLError, TimeoutError, ConnectionError, socket.timeout) as e:
                    reason = "network: %s" % getattr(e, "reason", e)
            finally:
                PACER.release()
            attempt += 1
            if attempt > 5:
                raise MCPError("gave up after 5 retries (%s)" % reason)
            wait = min(60.0, 2.0 ** attempt)
            try:
                wait = max(wait, float(retry_after))
            except (TypeError, ValueError):
                pass
            wait += random.uniform(0, 0.5)
            log("%s %s - retry %d/5 in %.1fs" % (label, reason, attempt, wait))
            time.sleep(wait)

    # Send one JSON-RPC request and return (result, response headers). If the server says the
    # session expired, reconnect once and retry.
    def rpc(self, method, params=None, _retry=True):
        mid = self.next_id()
        msg = {"jsonrpc": "2.0", "id": mid, "method": method}
        if params is not None:
            msg["params"] = params
        label = method if method != "tools/call" else "call " + str((params or {}).get("name"))
        try:
            ctype, hdrs, body = self._http(msg, label)
        except SessionExpired:
            if not _retry:
                raise
            log("session expired - reconnecting")
            self.connect()
            return self.rpc(method, params, False)
        obj = parse_body(body, ctype, mid)
        if "error" in obj:
            raise MCPError(str((obj["error"] or {}).get("message", obj["error"])))
        return obj.get("result"), hdrs

    # Handshake: initialize -> notifications/initialized -> tools/list (following paging).
    def connect(self):
        if not ST.token:
            raise AuthError("no token configured")
        with self.lock:
            self.session, self.connected = None, False
            res, hdrs = self.rpc("initialize", {"protocolVersion": PROTO, "capabilities": {},
                                                "clientInfo": {"name": "aiq-console", "version": VERSION}}, False)
            self.session = hdrs.get("Mcp-Session-Id")
            self.proto = (res or {}).get("protocolVersion", PROTO)
            self._http({"jsonrpc": "2.0", "method": "notifications/initialized"}, "initialized")
            tools, cursor = [], None
            for _ in range(50):
                r, _h = self.rpc("tools/list", {"cursor": cursor} if cursor else {}, False)
                tools += r.get("tools", [])
                cursor = r.get("nextCursor")
                if not cursor:
                    break
            self.tools = tools
            self.connected = True
            ST.error = None
            log("connected: %d tools" % len(tools))

    # Call a tool by name and return the raw MCP result (content blocks / structuredContent).
    def call(self, name, arguments):
        if not self.connected:
            self.connect()
        res, _h = self.rpc("tools/call", {"name": name, "arguments": arguments or {}})
        return res


# The one shared client instance.
MC = MCP()


# Turn an MCP tool result into Python data: structuredContent if present, else the text parsed as JSON.
def parse_result(res):
    res = res or {}
    if res.get("structuredContent") is not None:
        return res["structuredContent"]
    text = "\n".join(c.get("text", "") for c in res.get("content", []) if c.get("type") == "text")
    try:
        return json.loads(text)
    except ValueError:
        return text


# ------------------------------------------------------------- discovery ----


# Look for a 'next page' cursor in a reply (pageInfo.endCursor / nextCursor / ...), up to 3 levels deep.
# A pageInfo with hasNextPage false means 'no more' and wins over any other cursor-like field.
def find_cursor(data, depth=0):
    if isinstance(data, dict):
        pi = data.get("pageInfo")
        if isinstance(pi, dict) and "hasNextPage" in pi:
            return str(pi["endCursor"]) if pi.get("hasNextPage") and pi.get("endCursor") else None
        for k in ("nextCursor", "next_cursor", "endCursor", "nextPageToken", "nextToken"):
            if data.get(k):
                return str(data[k])
        if depth < 3:
            for v in data.values():
                if isinstance(v, dict):
                    c = find_cursor(v, depth + 1)
                    if c:
                        return c
    return None


# Recursively scan a reply for systems, customers and sites without knowing the exact shape.
# A dict with a serial number is a system; nested customer/site/cluster objects are attached to it.
# Adapting to a different reply shape usually means adding key names here.
def walk_env(o, ctx, systems, customers, sites):
    if isinstance(o, list):
        for x in o:
            walk_env(x, ctx, systems, customers, sites)
    elif isinstance(o, dict):
        low = {k.lower(): v for k, v in o.items()}

        def g(*names):
            for n in names:
                v = low.get(n)
                if isinstance(v, (str, int)) and not isinstance(v, bool) and str(v) != "":
                    return str(v)
            return None
        ctx = dict(ctx)
        serial, cid = g("serialnumber", "serial", "serialno"), g("customerid", "customer_id")
        site = g("sitename", "site_name", "siteid", "site")
        if not serial and not cid and "customerId" not in ctx and g("id") and \
                any(isinstance(low.get(k), list) for k in ("sites", "systems")):
            cid = g("id")
        if cid:
            ctx["customerId"] = cid
        if serial:
            s = systems.setdefault(serial, {"serial": serial})
            for k, v in (("customerId", cid or ctx.get("customerId")), ("site", site or ctx.get("site")),
                         ("systemId", g("systemid", "system_id", "id")),
                         ("siteId", g("siteid", "site_id") or ctx.get("siteId")),
                         ("clusterId", g("clusterid", "cluster_id")), ("clusterName", g("clustername", "cluster_name")), ("hostname", g("hostname", "name")),
                         ("platform", g("platformtype", "platform")), ("model", g("model", "platformmodel"))):
                if v and not s.get(k):
                    s[k] = v
        else:
            if cid:
                customers.setdefault(cid, g("customername", "name") or "")
            if site:
                ctx["site"] = site
                sites.add((ctx.get("customerId", ""), site))
            if isinstance(low.get("sites"), list):
                for x in low["sites"]:
                    if isinstance(x, str):
                        sites.add((ctx.get("customerId", ""), x))
        for k, v in o.items():
            if k.lower() == "customer" and isinstance(v, dict):
                lv = {kk.lower(): vv for kk, vv in v.items()}
                ccid = next((str(lv[kk]) for kk in ("customerid", "id") if isinstance(lv.get(kk), (str, int)) and str(lv[kk]) != ""), None)
                if ccid:
                    customers.setdefault(ccid, str(lv.get("name") or lv.get("customername") or ""))
                    if serial:
                        systems[serial].setdefault("customerId", ccid)
                    ctx["customerId"] = ccid
            if k.lower() in ("site", "cluster") and isinstance(v, dict) and serial:
                lv = {kk.lower(): vv for kk, vv in v.items()}
                kid = next((str(lv[kk]) for kk in ("id", k.lower() + "id") if isinstance(lv.get(kk), (str, int)) and str(lv[kk]) != ""), None)
                knm = next((str(lv[kk]) for kk in ("name", k.lower() + "name") if isinstance(lv.get(kk), str)), "")
                if k.lower() == "site":
                    if kid:
                        systems[serial].setdefault("siteId", kid)
                    if knm:
                        systems[serial].setdefault("site", knm)
                else:
                    if kid:
                        systems[serial].setdefault("clusterId", kid)
                    if knm:
                        systems[serial].setdefault("clusterName", knm)
            if k.lower() == "sites" and isinstance(v, list):
                for it in v:
                    if isinstance(it, dict):
                        nm = next((str(x) for kk, x in it.items() if kk.lower() in ("name", "sitename", "siteid", "id")
                                   and isinstance(x, (str, int))), None)
                        c2 = dict(ctx)
                        if nm:
                            c2["site"] = nm
                            sites.add((ctx.get("customerId", ""), nm))
                        walk_env(it, c2, systems, customers, sites)
                    elif isinstance(it, str):
                        sites.add((ctx.get("customerId", ""), it))
            elif isinstance(v, (dict, list)):
                walk_env(v, ctx, systems, customers, sites)


# Find a tool definition (name, inputSchema) from the connected server by name.
def tool_named(name):
    return next((t for t in MC.tools if t.get("name") == name), None)


# Choose an argument name for a tool: first preferred name that exists, else its first required string.
def pick_arg(tool, prefs):
    props = (tool.get("inputSchema") or {}).get("properties", {})
    for p in prefs:
        if p in props:
            return p
    for r in (tool.get("inputSchema") or {}).get("required", []):
        if (props.get(r) or {}).get("type") == "string":
            return r
    return None


# Record one discovery call (arguments, size, a sample of the reply) for the Discovery diagnostics
# panel / saved diagnostics file, and raise if the tool reported an error.
def disc_step(tool, args, res):
    data = parse_result(res)
    txt = data if isinstance(data, str) else json.dumps(data)
    ST.disc.append({"tool": tool, "arguments": scrub(json.dumps(args))[:600], "isError": bool(res.get("isError")),
                    "replyChars": len(txt), "replySample": scrub(txt[:1500]),
                    "replyFull": scrub(txt[:300000]) if len(ST.disc) < 3 else "(omitted)"})
    if res.get("isError"):
        raise MCPError(scrub(txt)[:400])
    return data


# Find the largest list of objects in a reply (the 'rows' of a result).
def best_list(data, depth=0):
    best = None
    if isinstance(data, list) and data and isinstance(data[0], dict):
        best = data
    if isinstance(data, dict) and depth < 4:
        for v in data.values():
            c = best_list(v, depth + 1)
            if c and (best is None or len(c) > len(best)):
                best = c
    return best


# Cluster names from the ontapClusters tool, paged. Best effort: a failure is logged, not fatal.
def load_clusters():
    """Cluster names from the ontapClusters tool (best effort)."""
    t = tool_named("ontapClusters")
    out = {}
    if not t:
        return out
    props = (t.get("inputSchema") or {}).get("properties", {})
    args = {}
    if "pageSize" in props:
        args["pageSize"] = int(min(props["pageSize"].get("maximum", 500), 500))
    seen, after = set(), None
    try:
        for _ in range(200):
            a = dict(args)
            if after and "after" in props:
                a["after"] = after
            data = disc_step("ontapClusters", a, MC.call("ontapClusters", a))
            recs = best_list(data) or []
            new = 0
            for r in recs:
                low = {k.lower(): v for k, v in r.items()}
                cid = next((str(low[k]) for k in ("id", "clusterid") if isinstance(low.get(k), (str, int)) and str(low[k]) != ""), None)
                if cid and cid not in seen:
                    seen.add(cid)
                    new += 1
                    out[cid] = next((str(low[k]) for k in ("name", "clustername", "hostname") if isinstance(low.get(k), str)), "")
            if not new:
                break
            cur = find_cursor(data)
            if cur:
                after = cur
            elif len(recs) >= args.get("pageSize", 10):
                after = str(len(seen))
            else:
                break
    except Exception as e:
        log("cluster list failed: %s" % e)
    return out


# Build 'My environment'. Default: page the inventory tool with no filters (everything this login
# can see), then derive customers, sites, clusters and systems from the replies.
# If a GraphQL query is saved in Settings it is run through the execute tool instead.
def discover():
    """List everything the login can see by paging the inventory tool with no filters
    (or run the GraphQL query saved in Settings)."""
    if not MC.connected:
        MC.connect()
    ST.disc = []
    results = []
    exe, inv = tool_named("execute"), tool_named("inventory")
    query = SETTINGS["discovery_query"].strip()
    if query and exe:
        arg = pick_arg(exe, ["query", "graphql", "statement", "document"]) or "query"
        args = {arg: query}
        results.append(disc_step("execute", args, MC.call("execute", args)))
    elif inv:
        props = (inv.get("inputSchema") or {}).get("properties", {})
        args = {}
        if "pageSize" in props:
            args["pageSize"] = int(min(props["pageSize"].get("maximum", 500), 500))
        seen, after = set(), None
        for _ in range(400):
            a = dict(args)
            if after and "after" in props:
                a["after"] = after
            data = disc_step("inventory", a, MC.call("inventory", a))
            results.append(data)
            page = {}
            walk_env(data, {}, page, {}, set())
            new = set(page) - seen
            seen |= new
            if not new:
                break
            cur = find_cursor(data)
            if cur:
                after = cur
            elif len(page) >= args.get("pageSize", 10):
                after = str(len(seen))
            else:
                break
    else:
        raise MCPError("server has no 'inventory' tool; set a GraphQL query in Settings")
    systems, customers, sites = {}, {}, set()
    walk_env(results, {}, systems, customers, sites)
    for s_ in systems.values():
        if s_.get("customerId"):
            customers.setdefault(s_["customerId"], "")
        if s_.get("site"):
            sites.add((s_.get("customerId", ""), s_["site"]))
    if len(customers) == 1:
        only = next(iter(customers))
        for s_ in systems.values():
            s_.setdefault("customerId", only)
    if not customers:
        customers[""] = "(your customer)"
    clusters = {}
    for s_ in systems.values():
        if s_.get("clusterId"):
            clusters.setdefault(s_["clusterId"], s_.get("clusterName", ""))
    for cid, nm in load_clusters().items():
        if not clusters.get(cid):
            clusters[cid] = nm
    site_map = {}
    for s_ in systems.values():
        nm = s_.get("site") or s_.get("siteId")
        if nm:
            site_map[s_.get("siteId") or nm] = s_.get("site") or nm
    known = set(site_map.values()) | set(site_map)
    for sc_ in sites:
        if sc_[1] not in known:
            site_map[sc_[1]] = sc_[1]
    ST.env = {"customers": [{"id": k, "name": v} for k, v in sorted(customers.items())],
              "sites": sorted("%s|%s" % (k, v) for k, v in site_map.items()),
              "siteList": [{"id": k, "name": v} for k, v in sorted(site_map.items(), key=lambda kv: kv[1].lower())],
              "clusters": [{"id": k, "name": v or k} for k, v in sorted(clusters.items(), key=lambda kv: (kv[1] or kv[0]).lower())],
              "systems": sorted(systems.values(), key=lambda x: (x.get("customerId", ""), x["serial"])),
              "fetchedAt": time.strftime("%Y-%m-%d %H:%M:%S")}
    log("environment: %d customers, %d sites, %d clusters, %d systems" % (len(customers), len(site_map), len(clusters), len(systems)))
    if not systems:
        raise MCPError("The inventory reply contained no systems. Click 'Save discovery diagnostics to Downloads' on the Connection tab.")
    return ST.env


# ------------------------------------------------------------------ xlsx ----

# ------------------------------------------------------------------ xlsx ----
# Minimal .xlsx writer (an .xlsx is a zip of XML parts) so no third-party packages are needed.
# Input spec: {sheets:[{name, columns:[{h,w,t}], rows:[[...]], freeze, filter}]}.
_ILLEGAL = re.compile("[\x00-\x08\x0b\x0c\x0e-\x1f]")


# 0 -> A, 25 -> Z, 26 -> AA ...
def col_letter(i):
    s = ""
    i += 1
    while i:
        i, r = divmod(i - 1, 26)
        s = chr(65 + r) + s
    return s


# Escape text for XML, dropping control characters Excel rejects, and cap cell length.
def xml_text(v):
    return html.escape(_ILLEGAL.sub("", str(v))[:32000], quote=False)


# Build the workbook bytes: header row (bold), widths, frozen header row, autofilter.
def build_xlsx(spec):
    sheets = spec.get("sheets") or []
    if not sheets:
        raise ValueError("no sheets")
    parts, names = {}, []
    for n, sh in enumerate(sheets, 1):
        name = re.sub(r"[\[\]:*?/\\]", " ", str(sh.get("name") or "Sheet%d" % n))[:31] or "Sheet%d" % n
        names.append(name)
        cols = sh.get("columns") or []
        rows = sh.get("rows") or []
        x = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
             '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">']
        if sh.get("freeze", True) and cols:
            x.append('<sheetViews><sheetView workbookViewId="0"><pane ySplit="1" topLeftCell="A2" '
                     'activePane="bottomLeft" state="frozen"/></sheetView></sheetViews>')
        if cols:
            x.append("<cols>")
            for i, c in enumerate(cols, 1):
                x.append('<col min="%d" max="%d" width="%s" customWidth="1"/>' % (i, i, float(c.get("w") or 14)))
            x.append("</cols>")
        x.append("<sheetData>")
        if cols:
            x.append('<row r="1">')
            for i, c in enumerate(cols):
                x.append('<c r="%s1" t="inlineStr" s="1"><is><t>%s</t></is></c>' % (col_letter(i), xml_text(c.get("h", ""))))
            x.append("</row>")
        for ri, row in enumerate(rows, 2 if cols else 1):
            x.append('<row r="%d">' % ri)
            for ci, v in enumerate(row):
                if v is None or v == "":
                    continue
                ref = "%s%d" % (col_letter(ci), ri)
                typ = (cols[ci].get("t") if ci < len(cols) else None) or "s"
                if typ == "n" and isinstance(v, (int, float)) and not isinstance(v, bool):
                    x.append('<c r="%s"><v>%s</v></c>' % (ref, repr(v)))
                else:
                    # Text with line breaks (lists of items) gets the wrap-text style so Excel shows each on its own line.
                    st = ' s="2"' if "\n" in str(v) else ""
                    x.append('<c r="%s"%s t="inlineStr"><is><t xml:space="preserve">%s</t></is></c>' % (ref, st, xml_text(v)))
            x.append("</row>")
        x.append("</sheetData>")
        if sh.get("filter", True) and cols and rows:
            x.append('<autoFilter ref="A1:%s%d"/>' % (col_letter(len(cols) - 1), len(rows) + 1))
        x.append("</worksheet>")
        parts["xl/worksheets/sheet%d.xml" % n] = "".join(x)
    ct = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
          '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
          '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
          '<Default Extension="xml" ContentType="application/xml"/>'
          '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
          '<Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>']
    wb = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
          '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
          'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><sheets>']
    rel = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
           '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">']
    for n, name in enumerate(names, 1):
        ct.append('<Override PartName="/xl/worksheets/sheet%d.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>' % n)
        wb.append('<sheet name="%s" sheetId="%d" r:id="rId%d"/>' % (html.escape(name), n, n))
        rel.append('<Relationship Id="rId%d" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet%d.xml"/>' % (n, n))
    rel.append('<Relationship Id="rId%d" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/></Relationships>' % (len(names) + 1))
    wb.append("</sheets></workbook>")
    ct.append("</Types>")
    styles = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
              '<styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
              '<fonts count="2"><font><sz val="11"/><name val="Calibri"/></font>'
              '<font><b/><sz val="11"/><name val="Calibri"/></font></fonts>'
              '<fills count="2"><fill><patternFill patternType="none"/></fill><fill><patternFill patternType="gray125"/></fill></fills>'
              '<borders count="1"><border><left/><right/><top/><bottom/><diagonal/></border></borders>'
              '<cellStyleXfs count="1"><xf numFmtId="0" fontId="0" fillId="0" borderId="0"/></cellStyleXfs>'
              '<cellXfs count="3"><xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/>'
              '<xf numFmtId="0" fontId="1" fillId="0" borderId="0" xfId="0" applyFont="1"/>'
              '<xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0" applyAlignment="1">'
              '<alignment vertical="top" wrapText="1"/></xf></cellXfs>'
              '<cellStyles count="1"><cellStyle name="Normal" xfId="0" builtinId="0"/></cellStyles></styleSheet>')
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("[Content_Types].xml", "".join(ct))
        z.writestr("_rels/.rels", '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                   '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                   '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/></Relationships>')
        z.writestr("xl/workbook.xml", "".join(wb))
        z.writestr("xl/_rels/workbook.xml.rels", "".join(rel))
        z.writestr("xl/styles.xml", styles)
        for k, v in parts.items():
            z.writestr(k, v)
    return buf.getvalue()


# ------------------------------------------------------------- autosupport --


# ------------------------------------------------------------- autosupport --
# Background AutoSupport download job: state, counters and a log lines the page polls.
class Asup:
    def __init__(self):
        self.reset()
        self.thread = None

    def reset(self):
        self.running = False
        self.cancel = False
        self.files = []
        self.counts = {"nodes": 0, "nodes_done": 0, "downloaded": 0, "skipped": 0, "failed": 0}
        self.lines = []
        self.logfile = None
        self.lock = threading.Lock()

    def note(self, msg):
        msg = scrub(msg)
        line = "%s %s" % (time.strftime("%H:%M:%S"), msg)
        with self.lock:
            self.lines.append(line)
            self.lines = self.lines[-300:]
        if self.logfile:
            try:
                with open(self.logfile, "a") as f:
                    f.write(line + "\n")
            except OSError:
                pass

    # Snapshot for the header badge and Connection tab. The token itself is never included.
    def status(self):
        with self.lock:
            return {"running": self.running, "counts": dict(self.counts), "files": list(self.files)[-400:],
                    "lines": list(self.lines)[-60:], "dir": ASUP_ROOT, "logfile": self.logfile}


# The one shared job object.
ASUP = Asup()


# Make a string safe to use in a file or folder name.
def safe_name(s, n=80):
    return re.sub(r"[^A-Za-z0-9._-]+", "_", str(s)).strip("_")[:n] or "x"


# Find AutoSupport entries in a reply: dicts that have a download link and a subject.
# If the real reply uses other field names for the link, add them here.
def collect_asups(o, out):
    if isinstance(o, list):
        for x in o:
            collect_asups(x, out)
    elif isinstance(o, dict):
        low = {k.lower(): v for k, v in o.items()}
        url = next((low[k] for k in ("downloadurl", "download_url", "url", "link", "href", "downloadlink")
                    if isinstance(low.get(k), str) and low[k].startswith("http")), None)
        subj = low.get("subject") or low.get("title") or low.get("name")
        if url and subj:
            date = next((str(low[k]) for k in ("date", "timestamp", "generated", "generatedat", "created", "createdat")
                         if low.get(k)), "")
            out.append({"url": url, "subject": str(subj), "date": date, "id": str(low.get("id", ""))})
        else:
            for v in o.values():
                if isinstance(v, (dict, list)):
                    collect_asups(v, out)


# Download one AutoSupport file: skip if already complete, write to .part, check size and that it
# is not an HTML error page, retry with backoff, then rename into place.
def asup_download(item, node_dir):
    host = urllib.parse.urlparse(MCP_URL).netloc
    ext = os.path.splitext(urllib.parse.urlparse(item["url"]).path)[1] or ".7z"
    name = "%s_%s_%s%s" % (safe_name(item["date"][:19]), safe_name(item["subject"], 60), safe_name(item["id"], 24), ext)
    path = os.path.join(node_dir, name)
    if os.path.exists(path) and os.path.getsize(path) > 0 and not os.path.exists(path + ".part"):
        ASUP.counts["skipped"] += 1
        return {"file": name, "status": "skipped (already downloaded)", "bytes": os.path.getsize(path)}
    last = ""
    for attempt in range(1, 6):
        if ASUP.cancel:
            return {"file": name, "status": "cancelled", "bytes": 0}
        PACER.acquire()
        try:
            headers = {}
            if urllib.parse.urlparse(item["url"]).netloc == host and ST.token:
                headers["Authorization"] = "Bearer " + ST.token
            req = urllib.request.Request(item["url"], headers=headers)
            with urllib.request.urlopen(req, timeout=300) as r:
                ctype = r.headers.get("Content-Type", "")
                want = int(r.headers.get("Content-Length") or 0)
                if "text/html" in ctype.lower():
                    raise MCPError("server returned an HTML page, not a file")
                with open(path + ".part", "wb") as f:
                    got = 0
                    while True:
                        b = r.read(65536)
                        if not b:
                            break
                        f.write(b)
                        got += len(b)
            if got == 0 or (want and got != want):
                raise MCPError("incomplete file (%d of %d bytes)" % (got, want))
            os.replace(path + ".part", path)
            ASUP.counts["downloaded"] += 1
            return {"file": name, "status": "downloaded", "bytes": got}
        except (MCPError, urllib.error.URLError, OSError, ValueError) as e:
            last = str(getattr(e, "reason", e))
            code = getattr(e, "code", 0)
            if code and code not in (429,) and code < 500:
                break
        finally:
            PACER.release()
        wait = min(60, 2 ** attempt) + random.uniform(0, 0.5)
        ASUP.note("retry %d/5 for %s (%s) in %.1fs" % (attempt, name, last, wait))
        time.sleep(wait)
    try:
        os.remove(path + ".part")
    except OSError:
        pass
    ASUP.counts["failed"] += 1
    return {"file": name, "status": "failed: " + last, "bytes": 0}


# For one node: ask the autosupport tool for matches, keep the newest N whose subject contains
# the filter text, and download them to ~/Downloads/ASUPDownloads/<hostname>/.
def asup_node(node, subject, newest):
    tool = tool_named("autosupport")
    props = (tool.get("inputSchema") or {}).get("properties", {})
    args = {}
    sk = next((k for k in props if re.search("serial", k, re.I)), None) or \
        next((k for k in props if re.fullmatch(r"system_?ids?", k, re.I)), None)
    if sk:
        args[sk] = [node["serial"]] if (props[sk].get("type") == "array") else node["serial"]
    ck = next((k for k in props if re.fullmatch(r"customer_?id", k, re.I)), None)
    if ck and node.get("customerId"):
        args[ck] = node["customerId"]
    fk = next((k for k in props if re.search("subject|contains|filter|search", k, re.I)), None)
    if fk and props[fk].get("type", "string") == "string":
        args[fk] = subject
    lk = next((k for k in props if re.fullmatch(r"limit|count|size|top|page_?size|max", k, re.I)), None)
    if lk:
        args[lk] = min(max(newest, 1) * 10, int(props[lk].get("maximum") or 50))
    host = node.get("hostname") or node["serial"]
    try:
        res = MC.call("autosupport", args)
        if res.get("isError"):
            raise MCPError(str(parse_result(res))[:200])
        items = []
        collect_asups(parse_result(res), items)
        items = [i for i in items if subject.lower() in i["subject"].lower()]
        items.sort(key=lambda i: i["date"], reverse=True)
        items = items[:newest]
        if not items:
            ASUP.note("%s: no matching AutoSupports" % host)
        node_dir = os.path.join(ASUP_ROOT, safe_name(host))
        os.makedirs(node_dir, exist_ok=True)
        for it in items:
            if ASUP.cancel:
                break
            r = asup_download(it, node_dir)
            r["node"] = host
            with ASUP.lock:
                ASUP.files.append(r)
            ASUP.note("%s %s %s" % (host, r["file"], r["status"]))
    except Exception as e:  # keep going on other nodes
        ASUP.counts["failed"] += 1
        ASUP.note("%s: failed: %s" % (host, e))
    ASUP.counts["nodes_done"] += 1


# Does this system fall inside the chosen scope (all / one site / chosen clusters)?
def node_in_scope(n, sc):
    if sc.get("scope") == "site":
        return sc.get("siteId") in (n.get("siteId"), n.get("site"))
    if sc.get("scope") == "cluster":
        return n.get("clusterId") in (sc.get("clusterIds") or [])
    return True


# Run the whole job on a worker thread pool, one task per node, and write a log file for the run.
def asup_run(subject, newest, conc, sc):
    try:
        nodes = [n for n in (ST.env or {}).get("systems", []) if node_in_scope(n, sc)]
        ASUP.counts["nodes"] = len(nodes)
        os.makedirs(os.path.join(ASUP_ROOT, "_logs"), exist_ok=True)
        ASUP.logfile = os.path.join(ASUP_ROOT, "_logs", "run-%s.log" % time.strftime("%Y%m%d-%H%M%S"))
        ASUP.note("start: subject contains %r, newest %d per node, %d nodes" % (subject, newest, len(nodes)))
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, conc)) as ex:
            for n in nodes:
                ex.submit(lambda n=n: None if ASUP.cancel else asup_node(n, subject, newest))
        ASUP.note("finished%s" % (" (cancelled)" if ASUP.cancel else ""))
    finally:
        ASUP.running = False


# ------------------------------------------------------------------ HTTP ----


# ------------------------------------------------------------------ HTTP ----
# Local web server. Threaded with a large listen queue so parallel page requests never fail.
class Srv(ThreadingHTTPServer):
    request_queue_size = 128
    daemon_threads = True


# Local API used by the page. Everything except GET / needs the per-run X-AIQ-Key header,
# and requests must be addressed to 127.0.0.1 / localhost (blocks DNS-rebinding tricks).
class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *a):
        pass

    def send(self, code, body, ctype="application/json", extra=None):
        b = body if isinstance(body, bytes) else body.encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(b)))
        self.send_header("Cache-Control", "no-store")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(b)

    def js(self, obj, code=200):
        self.send(code, json.dumps(obj))

    # Reject requests whose Host header is not localhost.
    def host_ok(self):
        return self.headers.get("Host", "").split(":")[0] in ("127.0.0.1", "localhost")

    # GET: serves the page (key injected) and read-only API endpoints (status, tools, env, log, ...).
    def do_GET(self):
        if not self.host_ok():
            return self.send(403, "forbidden", "text/plain")
        path = self.path.split("?")[0]
        if path == "/":
            page = PAGE.replace("__KEY__", ST.api_key).replace("__BUILD__", BUILD).replace("__VERSION__", VERSION)
            return self.send(200, page, "text/html; charset=utf-8")
        if self.headers.get("X-AIQ-Key") != ST.api_key:
            return self.js({"error": "bad key"}, 403)
        try:
            if path == "/api/status":
                return self.js(self.status())
            if path == "/api/tools":
                return self.js({"tools": MC.tools})
            if path == "/api/env":
                return self.js({"env": ST.env})
            if path == "/api/settings":
                return self.js({"settings": SETTINGS})
            if path == "/api/disc":
                return self.js({"disc": [{k: v for k, v in d.items() if k != "replyFull"} for d in ST.disc]})
            if path == "/api/log":
                return self.js({"log": list(LOG)[-400:]})
            if path == "/api/asup/status":
                return self.js(ASUP.status())
        except Exception as e:
            return self.js({"error": scrub(e)})
        self.send(404, "{}")

    def status(self):
        return {"connected": MC.connected, "toolCount": len(MC.tools), "hasToken": bool(ST.token),
                "tokenSource": ST.token_source, "tokenSaved": os.path.exists(TOKEN_FILE), "error": ST.error, "build": BUILD, "version": VERSION,
                "mcpUrl": MCP_URL, "hasUrl": bool(MCP_URL), "env": ST.env and {"customers": len(ST.env["customers"]),
                                                      "sites": len(ST.env["sites"]), "systems": len(ST.env["systems"]),
                                                      "fetchedAt": ST.env["fetchedAt"]}}

    # POST: token save/forget, connect, tool calls (/api/call), settings, xlsx export, AutoSupport control.
    def do_POST(self):
        if not self.host_ok() or self.headers.get("X-AIQ-Key") != ST.api_key:
            return self.js({"error": "forbidden"}, 403)
        try:
            n = int(self.headers.get("Content-Length") or 0)
            body = json.loads(self.rfile.read(n) or b"{}")
            path = self.path.split("?")[0]
            if path == "/api/server":
                set_server(body.get("url"))
                return self.js(self.status())
            if path == "/api/token":
                t = (body.get("token") or "").strip()
                if not t:
                    return self.js({"error": "empty token"})
                if body.get("save"):
                    save_token(t)
                else:
                    ST.token, ST.token_source = t, "this session only (not saved to disk)"
                MC.connected = False
                return self.api_connect()
            if path == "/api/token/forget":
                try:
                    os.remove(TOKEN_FILE)
                except OSError:
                    pass
                if ST.token_source == TOKEN_FILE:
                    ST.token, ST.token_source, MC.connected = None, None, False
                return self.js(self.status())
            if path == "/api/disc/save":
                d = os.path.expanduser("~/Downloads")
                os.makedirs(d, exist_ok=True)
                fp = os.path.join(d, "aiq_discovery_diagnostics.json")
                fd = os.open(fp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
                with os.fdopen(fd, "w") as f:
                    json.dump({"build": BUILD, "tools": [{"name": t.get("name"), "inputSchema": t.get("inputSchema")} for t in MC.tools],
                               "steps": ST.disc, "error": ST.error}, f, indent=1)
                return self.js({"path": fp})
            if path == "/api/connect":
                return self.api_connect()
            if path == "/api/call":
                res = MC.call(body.get("name"), body.get("arguments") or {})
                return self.js({"result": res})
            if path == "/api/env/refresh":
                return self.js({"env": discover()})
            if path == "/api/settings":
                for k, d in DEFAULTS.items():
                    if k in body:
                        SETTINGS[k] = type(d)(body[k]) if not isinstance(d, str) else str(body[k])
                save_settings()
                return self.js({"settings": SETTINGS})
            if path == "/api/xlsx":
                data = build_xlsx(body)
                return self.send(200, data, "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet")
            if path == "/api/asup/start":
                if ASUP.running:
                    return self.js({"error": "already running"})
                if not tool_named("autosupport"):
                    return self.js({"error": "server has no autosupport tool"})
                ASUP.reset()
                ASUP.running = True
                SETTINGS["asup_concurrency"] = int(body.get("concurrency") or SETTINGS["asup_concurrency"])
                ASUP.thread = threading.Thread(target=asup_run, daemon=True, args=(
                    str(body.get("subject") or "WEEKLY_LOG"), max(1, int(body.get("newest") or 1)),
                    int(SETTINGS["asup_concurrency"]), {"scope": body.get("scope"), "siteId": body.get("siteId"),
                                                         "clusterIds": body.get("clusterIds")}))
                ASUP.thread.start()
                return self.js({"ok": True})
            if path == "/api/asup/cancel":
                ASUP.cancel = True
                return self.js({"ok": True})
        except Exception as e:
            ST.error = scrub(e) if isinstance(e, AuthError) else ST.error
            log("error: %s" % e)
            return self.js({"error": scrub(e)})
        self.js({"error": "not found"}, 404)

    # Connect to the MCP server, then discover the environment. A discovery failure keeps the
    # connection and shows the reason, so the diagnostics can be saved.
    def api_connect(self):
        try:
            if not MCP_URL:
                raise MCPError("Enter the MCP server address on the Connection page first.")
            MC.connect()
            try:
                discover()
            except Exception as e:
                log("discovery failed: %s" % e)
                ST.error = "Connected, but discovery failed: " + scrub(e)
        except Exception as e:
            ST.error = scrub(e)
            log("connect failed: %s" % e)
        self.js(self.status())


# Entry point: load token and settings, pick the first free port from 8787, open the browser.
def main():
    load_token()
    load_server()
    load_settings()
    srv, port = None, int(os.environ.get("AIQ_PORT", "8787"))
    for p in range(port, port + 30):
        try:
            srv = Srv(("127.0.0.1", p), Handler)
            port = p
            break
        except OSError:
            continue
    if not srv:
        sys.exit("no free port found")
    print("NetApp Customer MCP - Digital Advisor Console test interface %s build %s" % (VERSION, BUILD))
    print("Open http://127.0.0.1:%d  (Ctrl+C to stop)" % port)
    if not os.environ.get("AIQ_NO_BROWSER"):
        threading.Timer(0.5, lambda: webbrowser.open("http://127.0.0.1:%d" % port)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("bye")


# ----------------------------------------------------------------------------
# The whole browser UI: HTML + CSS + JavaScript in one string. __KEY__, __BUILD__ and __VERSION__
# are filled in when the page is served. Layout of the script below:
#   helpers -> schema-driven forms -> tables/exports -> header -> tabs -> init
# ----------------------------------------------------------------------------
PAGE = r"""<!doctype html><html><head><meta charset="utf-8"><title>NetApp Customer MCP - Digital Advisor Console test interface</title>
<style>
:root{color-scheme:light;--bg:#F2F5F9;--surface:#fff;--surface2:#F7F9FC;--line:#DDE3EC;--line2:#EAEEF5;--text:#0E1A2B;--text2:#47566B;--text3:#7A889C;--accent:#2D6BFF;--accent-h:#1F58E6;--accentbg:#E8EFFF;--ok:#0E9384;--okbg:#DDF5F1;--warn:#A86A06;--warnbg:#FFF1D1;--bad:#C92A43;--badbg:#FDE8EB;--code:#F0F3F8;--side:#0B1626;--sidetext:#AEBCD2;--sideline:#1C2C45;--ring:rgba(45,107,255,.35);--shadow:0 1px 2px rgba(14,26,43,.05),0 14px 32px -18px rgba(14,26,43,.28)}
[data-theme=dark]{color-scheme:dark;--bg:#0A1220;--surface:#101A2C;--surface2:#142036;--line:#243149;--line2:#1B2840;--text:#E7EDF7;--text2:#A8B6CB;--text3:#74849C;--accent:#5B8DFF;--accent-h:#7BA3FF;--accentbg:#16284B;--ok:#2BC4B1;--okbg:#0F2E2C;--warn:#F2B84B;--warnbg:#33270F;--bad:#FF7A8C;--badbg:#3A1620;--code:#0C1626;--side:#08101D;--ring:rgba(91,141,255,.45);--shadow:0 1px 2px rgba(0,0,0,.3),0 14px 32px -18px rgba(0,0,0,.6)}
*{box-sizing:border-box}
html,body{height:100%}
body{margin:0;font:14px/1.5 ui-sans-serif,-apple-system,BlinkMacSystemFont,"SF Pro Text","Segoe UI",Roboto,"Helvetica Neue",Arial,sans-serif;color:var(--text);background:var(--bg);font-variant-numeric:tabular-nums;-webkit-font-smoothing:antialiased}
h1,h2,h3,h4,p{margin:0}
code,pre,.mono{font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace}
.app{display:grid;grid-template-columns:260px minmax(0,1fr);min-height:100vh}
/* sidebar */
.side{background:var(--side);color:var(--sidetext);display:flex;flex-direction:column;position:sticky;top:0;height:100vh;border-right:1px solid var(--sideline)}
.brand{display:flex;gap:12px;align-items:center;padding:20px 18px 18px}
.bt{display:flex;flex-direction:column;line-height:1.25;min-width:0}.bt b{color:#fff;font-size:14px;font-weight:650;letter-spacing:-.005em}.bt span{font-size:12px;color:#8A9BB5}
#nav{flex:1;overflow:auto;padding:4px 10px 12px}
.grp{margin:10px 0 6px}.grp:not(:has(button)){display:none}
.gl{padding:0 10px 6px;font-size:12px;font-weight:600;color:#6F819C}
.nav-i{display:flex;align-items:center;justify-content:flex-start;gap:11px;width:100%;height:36px;padding:0 10px;border:0;border-radius:8px;background:transparent;color:var(--sidetext);font:inherit;font-weight:500;text-align:left;cursor:pointer;position:relative;transition:background .12s,color .12s}
.nav-i:hover{background:rgba(255,255,255,.06);color:#fff}
.nav-i.on{background:rgba(91,141,255,.18);color:#fff}
.nav-i.on::before{content:"";position:absolute;left:-10px;top:8px;bottom:8px;width:3px;border-radius:0 3px 3px 0;background:#5B8DFF}
.nav-i .ic{flex:none;width:18px;height:18px}.nav-i .nl{flex:1;min-width:0;text-align:left;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.nav-i .ic{opacity:.85}.nav-i.on .ic{opacity:1;color:#8FB0FF}
.nl{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.sfoot{padding:12px 14px 16px;border-top:1px solid var(--sideline);display:flex;flex-direction:column;gap:10px}
#theme{display:flex;align-items:center;gap:10px;height:34px;padding:0 10px;border:1px solid var(--sideline);border-radius:8px;background:transparent;color:var(--sidetext);font:inherit;cursor:pointer}
#theme:hover{background:rgba(255,255,255,.06);color:#fff}
.ver{font-size:12px;color:#6F819C}
/* top bar + content */
.content{min-width:0;display:flex;flex-direction:column}
.top{display:flex;justify-content:space-between;align-items:flex-end;gap:20px;flex-wrap:wrap;padding:24px 32px 18px;border-bottom:1px solid var(--line);background:var(--surface)}
#pagetitle{font-size:24px;font-weight:650;letter-spacing:-.02em;line-height:1.2}
#pagesub{margin-top:4px;color:var(--text2);max-width:70ch}
.tr{display:flex;align-items:center;gap:10px;flex-wrap:wrap}
.chips{display:flex;gap:6px;flex-wrap:wrap}
.chip{display:inline-flex;align-items:center;gap:6px;height:26px;padding:0 10px;border-radius:999px;background:var(--surface2);border:1px solid var(--line);color:var(--text2);font-size:12.5px;font-weight:500}
.chip b{color:var(--text);font-weight:650}
.chip.ok{background:var(--okbg);border-color:transparent;color:var(--ok)}.chip.bad{background:var(--badbg);border-color:transparent;color:var(--bad)}
.pill{display:inline-flex;align-items:center;gap:8px;height:30px;padding:0 12px;border-radius:999px;font-weight:600;font-size:13px;border:1px solid transparent}
.pill .sub{font-weight:500;opacity:.8}
.pill.ok{background:var(--okbg);color:var(--ok)}.pill.bad{background:var(--badbg);color:var(--bad)}
/* Connecting state: amber pill whose dot sends out a pulse ring while the app is working */
.pill.wait{background:var(--warnbg);color:var(--warn)}
.pill.wait .dot{animation:ping 1.2s ease-out infinite}
@keyframes ping{0%{box-shadow:0 0 0 0 color-mix(in srgb,currentColor 55%,transparent)}100%{box-shadow:0 0 0 9px transparent}}
.dot{width:8px;height:8px;border-radius:50%;background:currentColor;box-shadow:0 0 0 3px color-mix(in srgb,currentColor 22%,transparent)}
main{padding:24px 32px 56px;max-width:1500px;width:100%}
/* Only the selected page shows. !important because layout classes such as .stack set display too. */
.panel:not(.on){display:none!important}.panel.on{display:block}.panel.on.stack{display:flex}
.stack{display:flex;flex-direction:column;gap:16px}
/* controls */
button,input,select,textarea{font:inherit;color:inherit}
button{display:inline-flex;align-items:center;justify-content:center;gap:8px;height:34px;padding:0 14px;border:1px solid var(--line);border-radius:8px;background:var(--surface);color:var(--text);font-weight:550;cursor:pointer;transition:background .12s,border-color .12s,box-shadow .12s}
button:hover{background:var(--surface2);border-color:color-mix(in srgb,var(--text3) 45%,var(--line))}
button.p{background:var(--accent);border-color:var(--accent);color:#fff;box-shadow:inset 0 1px 0 rgba(255,255,255,.18)}
button.p:hover{background:var(--accent-h);border-color:var(--accent-h)}
button:disabled{opacity:.45;cursor:default;pointer-events:none}
button.busy{position:relative;color:transparent}
button.busy::after{content:"";position:absolute;width:15px;height:15px;border-radius:50%;border:2px solid rgba(255,255,255,.4);border-top-color:#fff;animation:spin .7s linear infinite}
@keyframes spin{to{transform:rotate(360deg)}}
:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
input:not([type=checkbox]),select,textarea{height:34px;padding:0 11px;border:1px solid var(--line);border-radius:8px;background:var(--surface);transition:border-color .12s,box-shadow .12s}
textarea{height:auto;min-height:84px;padding:9px 11px;width:100%;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:12.5px;line-height:1.5;resize:vertical}
input:not([type=checkbox]):focus,select:focus,textarea:focus{outline:none;border-color:var(--accent);box-shadow:0 0 0 3px var(--ring)}
::placeholder{color:var(--text3)}
.sw{appearance:none;-webkit-appearance:none;width:38px;height:22px;border-radius:999px;background:var(--line);position:relative;cursor:pointer;flex:none;transition:background .15s;margin:0}
.sw::after{content:"";position:absolute;top:3px;left:3px;width:16px;height:16px;border-radius:50%;background:#fff;box-shadow:0 1px 2px rgba(0,0,0,.3);transition:transform .15s}
.sw:checked{background:var(--accent)}.sw:checked::after{transform:translateX(16px)}
input[type=checkbox]:not(.sw){width:16px;height:16px;accent-color:var(--accent);margin:0}
.ic{display:inline-flex;flex:none}
/* surfaces */
.card{background:var(--surface);border:1px solid var(--line);border-radius:14px}
.pad{padding:18px 20px}
.ch{font-size:14px;font-weight:650;padding:14px 18px 0}
.tcard{overflow:hidden}
.note{color:var(--text3);font-size:13px;max-width:80ch}
.muted{color:var(--text2)}.small{font-size:12.5px}
.err{color:var(--bad)}
.err:not(:empty){background:var(--badbg);border-radius:10px;padding:10px 14px;border-left:3px solid var(--bad);font-weight:500}
.actions{display:flex;gap:8px;align-items:center;flex-wrap:wrap;margin-top:16px}
.actions .muted{margin-left:6px}
.pbar{flex:1 1 140px;min-width:100px;height:4px;border-radius:4px;background:var(--line2);overflow:hidden;opacity:0;transition:opacity .2s}
.pbar.on{opacity:1}.pbar i{display:block;height:100%;width:0;background:var(--accent);border-radius:4px;transition:width .25s}
/* scope picker */
.scope{display:flex;flex-direction:column;align-items:stretch;gap:12px}
.scope-top{display:flex;align-items:center;gap:12px;flex-wrap:wrap}
.scope > select{width:min(440px,100%)}
.slabel{font-size:13px;font-weight:600;color:var(--text2)}
.seg{display:inline-flex;gap:2px;padding:3px;border-radius:10px;background:var(--surface2);border:1px solid var(--line)}
.seg button{height:28px;padding:0 12px;border:0;background:transparent;border-radius:7px;color:var(--text2);font-weight:550}
.seg button:hover{background:transparent;color:var(--text)}
.seg button.on{background:var(--surface);color:var(--accent);box-shadow:0 1px 2px rgba(14,26,43,.12),0 0 0 1px var(--line)}
/* Per-cluster picker: search box and selected count on one row, then a full-width checklist */
.clwrap{display:flex;flex-direction:column;gap:8px;width:100%}
.clhead{display:flex;align-items:center;gap:12px}
.clhead .sbox{flex:1;min-width:0}
.clcount{font-size:12.5px;color:var(--text3);white-space:nowrap;font-variant-numeric:tabular-nums}
.cl{max-height:240px;overflow-y:auto;overflow-x:hidden;border:1px solid var(--line);border-radius:10px;padding:6px;background:var(--surface)}
.cl label{display:grid;grid-template-columns:16px minmax(0,1fr);align-items:center;column-gap:10px;padding:6px 8px;border-radius:6px;cursor:pointer}.cl label:hover{background:var(--surface2)}
.cl input[type=checkbox]{margin:0;width:16px;height:16px;padding:0;accent-color:var(--accent)}
.cl label span{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.cl label.all{position:sticky;top:-6px;z-index:1;margin:-6px -6px 4px;padding:9px 14px;border-radius:9px 9px 0 0;background:var(--surface2);border-bottom:1px solid var(--line);font-weight:600}
/* forms */
.grid{display:grid;grid-template-columns:minmax(150px,230px) minmax(220px,560px);gap:12px 20px;align-items:start;margin:4px 0}
.grid>label{font-weight:550;color:var(--text2);padding-top:7px;overflow-wrap:anywhere}
.grid input:not([type=checkbox]),.grid select{width:100%}
.help{font-size:12.5px;color:var(--text3);margin-top:4px;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden;cursor:pointer}.help.open{-webkit-line-clamp:unset}
.field{display:flex;flex-direction:column;gap:6px}.field>label{font-weight:550;color:var(--text2)}
.hint{font-size:12.5px;color:var(--text3)}
.two{display:grid;grid-template-columns:minmax(0,1.25fr) minmax(0,1fr);gap:16px;align-items:start}
.srow{display:flex;gap:12px;align-items:flex-start;padding:10px 0}.srow+.srow{border-top:1px solid var(--line2)}
.srow>label{display:flex;gap:12px;align-items:flex-start;cursor:pointer}
dl.kv{display:grid;grid-template-columns:110px 1fr;gap:10px 14px;margin:0}dl.kv dt{color:var(--text3)}dl.kv dd{margin:0;overflow-wrap:anywhere}
/* folds */
details.fold{padding:0}
details.fold>summary{list-style:none;cursor:pointer;display:flex;align-items:center;gap:10px;padding:14px 18px;font-weight:600;color:var(--text)}
details.fold>summary::-webkit-details-marker{display:none}
details.fold>summary::before{content:"";width:7px;height:7px;border-right:2px solid var(--text3);border-bottom:2px solid var(--text3);transform:rotate(-45deg);transition:transform .15s;margin-right:2px}
details.fold[open]>summary::before{transform:rotate(45deg)}
.fold-b{padding:0 18px 18px}
details.fold.plain{border:0;background:transparent}details.fold.plain>summary{padding:6px 2px;color:var(--accent);font-weight:550}
.about ul{margin:4px 0 4px 20px;padding:0;color:var(--text2);font-size:13px;line-height:1.55;max-width:80ch}.about li{margin:4px 0}
pre{background:var(--code);border:1px solid var(--line2);border-radius:10px;padding:12px 14px;overflow:auto;max-height:320px;font-size:12px;line-height:1.55;margin:8px 0}
/* tables */
.tbar{display:flex;align-items:center;gap:12px;padding:14px 18px;border-bottom:1px solid var(--line2);flex-wrap:wrap}
.sbox{display:flex;align-items:center;gap:8px;height:34px;padding:0 11px;border:1px solid var(--line);border-radius:8px;background:var(--surface);color:var(--text3);min-width:260px}
.sbox:focus-within{border-color:var(--accent);box-shadow:0 0 0 3px var(--ring)}
.sbox input{border:0!important;box-shadow:none!important;background:transparent;height:30px;padding:0;flex:1;min-width:0;color:var(--text)}
.count{color:var(--text2);font-size:13px}.sp{flex:1}
.tw{overflow:auto;max-height:560px}
table{border-collapse:separate;border-spacing:0;font-size:13px;width:100%}
th,td{padding:9px 14px;text-align:left;max-width:380px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;border-bottom:1px solid var(--line2)}
th{position:sticky;top:0;background:var(--surface2);color:var(--text2);font-weight:600;cursor:pointer;user-select:none;border-bottom:1px solid var(--line);z-index:1}
th:hover{color:var(--text)}th.asc::after{content:" \25B4";color:var(--accent)}th.desc::after{content:" \25BE";color:var(--accent)}
tbody tr:hover td{background:var(--surface2)}tbody tr:last-child td{border-bottom:0}
td.num,th.num{text-align:right}td:first-child{font-weight:600}
.empty{display:flex;flex-direction:column;align-items:flex-start;gap:6px;padding:34px 24px;color:var(--text2)}
.empty b{color:var(--text);font-size:15px;font-weight:650}.empty p{max-width:60ch}
/* overview */
.home{display:flex;flex-direction:column;gap:18px}
.hero{display:grid;grid-template-columns:minmax(220px,.8fr) minmax(0,1.6fr);gap:40px;padding:30px 32px;box-shadow:var(--shadow);background:linear-gradient(160deg,var(--surface) 55%,color-mix(in srgb,var(--accent) 7%,var(--surface)))}
.big{font-size:72px;line-height:1;font-weight:650;letter-spacing:-.045em}
.bigl{margin-top:8px;font-size:16px;font-weight:600}
.hs{margin-top:6px;color:var(--text2);max-width:34ch}
.mixh{font-weight:600;margin-bottom:12px}
.mix{display:flex;gap:3px;height:22px;border-radius:7px;overflow:hidden}
.mix i{display:block;height:100%;width:0;border-radius:3px;transition:width .9s cubic-bezier(.2,.7,.2,1)}
.legend{display:grid;grid-template-columns:repeat(auto-fill,minmax(210px,1fr));gap:8px 24px;margin-top:16px}
.lg{display:flex;align-items:center;gap:9px}.lg i{width:10px;height:10px;border-radius:3px;flex:none}.lg span{flex:1;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.lg b{font-weight:650}.lg em{font-style:normal;color:var(--text3);width:42px;text-align:right}
.cols{display:grid;grid-template-columns:minmax(0,1.1fr) minmax(0,1fr);gap:18px;align-items:start}
.sect-h{font-size:15px;font-weight:650;padding:16px 20px 6px}
.rows{padding:4px 8px 10px}
.row{display:flex;align-items:center;gap:14px;padding:11px 12px;border-radius:10px;cursor:pointer;border:0;background:transparent;width:100%;text-align:left;height:auto;font-weight:400}
.row:hover{background:var(--surface2)}
.row .ric{flex:none;width:34px;height:34px;border-radius:9px;background:var(--accentbg);color:var(--accent);display:flex;align-items:center;justify-content:center}
.row .rt{flex:1;min-width:0}.row .rt b{display:block;font-weight:600}.row .rt span{color:var(--text2);font-size:13px}
.bars{padding:6px 20px 18px;display:flex;flex-direction:column;gap:11px}
.br{display:grid;grid-template-columns:minmax(80px,150px) 1fr 34px;gap:12px;align-items:center}.br span{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.br b{text-align:right}
.br i{display:block;height:8px;border-radius:5px;background:var(--line2);position:relative;overflow:hidden}.br i::after{content:"";position:absolute;inset:0;width:var(--w);background:var(--accent);border-radius:5px;opacity:.85}
.stamp{color:var(--text3);font-size:12.5px}
/* capacity ledger */
.kpis:empty{display:none}
.ledger{display:grid;grid-template-columns:repeat(4,minmax(0,1fr))}
.ledger>div{padding:18px 22px;border-right:1px solid var(--line2)}.ledger>div:last-child{border-right:0}
.ledger span{display:block;color:var(--text2);font-size:13px}.ledger b{display:block;font-size:28px;font-weight:650;letter-spacing:-.02em;margin-top:2px}.ledger em{font-style:normal;color:var(--text3);font-size:13px;font-weight:500;margin-left:4px}
.util{padding:0 22px 20px}.util .ub{height:10px;border-radius:6px;background:var(--line2);overflow:hidden}.util .ub i{display:block;height:100%;background:var(--accent);border-radius:6px}.util p{margin-top:8px;color:var(--text2);font-size:13px}
/* log */
.logv{background:var(--code);border:1px solid var(--line2);border-radius:12px;padding:10px 4px;max-height:640px;overflow:auto;font:12px/1.7 ui-monospace,SFMono-Regular,Menlo,monospace}
.logv div{padding:0 14px;white-space:pre-wrap}.logv .t{color:var(--text3);margin-right:10px}.logv .w{color:var(--warn)}.logv .e{color:var(--bad)}
/* toasts */
/* Help links and the pop-up that opens from them */
.tw td a{color:var(--accent);text-decoration:none;font-weight:500}.tw td a:hover{text-decoration:underline}.tw td .sep{color:var(--text3)}
.help-link{display:inline-flex;align-items:center;gap:6px;height:auto;padding:0;border:0;background:none;color:var(--accent);font:inherit;font-weight:600;cursor:pointer;vertical-align:baseline}
.help-link:hover{background:none;text-decoration:underline}
.help-link .q{display:inline-grid;place-items:center;width:16px;height:16px;border-radius:50%;border:1.5px solid currentColor;font-size:11px;line-height:1}
.hint .help-link,.note .help-link,.muted .help-link{margin-left:6px}
.modal-back{position:fixed;inset:0;z-index:60;display:grid;place-items:center;padding:24px;background:rgba(5,10,20,.55);backdrop-filter:blur(3px)}
.modal{width:min(640px,100%);max-height:min(80vh,720px);display:flex;flex-direction:column;border-radius:16px;background:var(--surface);color:var(--text);border:1px solid var(--line);box-shadow:0 24px 60px rgba(0,0,0,.35)}
.modal-h{display:flex;align-items:center;justify-content:space-between;gap:12px;padding:18px 22px 14px;border-bottom:1px solid var(--line)}
.modal-h h2{margin:0;font-size:18px}
.modal-h button{height:30px;width:30px;padding:0;border-radius:8px}
.modal-b{padding:16px 22px 22px;overflow:auto;line-height:1.55}
.modal-b h4{margin:18px 0 6px;font-size:14px}.modal-b h4:first-child{margin-top:0}
.modal-b p{margin:0 0 10px;color:var(--text2)}
.modal-b ul{margin:0 0 10px;padding-left:20px;color:var(--text2)}.modal-b li{margin:3px 0}
.modal-b pre{margin:0 0 12px;padding:12px 14px;border-radius:10px;background:var(--surface2);border:1px solid var(--line);font:12.5px/1.5 ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;color:var(--text);white-space:pre-wrap;overflow:auto}
#toasts{position:fixed;right:20px;bottom:20px;display:flex;flex-direction:column;gap:8px;z-index:50}
.toast{background:#0B1626;color:#fff;padding:11px 16px;border-radius:10px;box-shadow:0 12px 30px -10px rgba(0,0,0,.5);max-width:420px;font-weight:500;border-left:3px solid #5B8DFF;transition:opacity .4s,transform .4s}
.toast.bad{border-color:#FF7A8C}.toast.ok{border-color:#2BC4B1}.toast.out{opacity:0;transform:translateY(6px)}
@media(max-width:1000px){.hero,.cols,.two{grid-template-columns:1fr}.ledger{grid-template-columns:repeat(2,1fr)}.ledger>div:nth-child(2){border-right:0}}
@media(max-width:860px){.app{grid-template-columns:1fr}.side{position:static;height:auto}#nav{display:flex;gap:6px;overflow-x:auto;padding:0 10px 10px}.grp{display:flex;margin:0;gap:4px}.gl,.sfoot{display:none}.nav-i{width:auto}.nav-i.on::before{display:none}.top,main{padding-left:18px;padding-right:18px}.grid{grid-template-columns:1fr}}
@media(prefers-reduced-motion:reduce){*{transition:none!important;animation:none!important}}
</style></head><body>
<div class="app">
<aside class="side">
 <div class="brand">
  <div class="bt"><b>NetApp Customer MCP</b><span>Digital Advisor Console test interface</span></div></div>
 <nav id="nav" aria-label="Sections">
  <div class="grp" id="g-conn"></div>
  <div class="grp" id="g-data"><div class="gl">Digital Advisor data</div></div>
  <div class="grp" id="g-ops"><div class="gl">Operations</div></div>
  <div class="grp" id="g-dev"><div class="gl">Developer</div></div>
 </nav>
 <div class="sfoot"><button id="theme" title="Switch between dark and light"><span class="ic-slot"></span><span class="lbl">Dark mode</span></button><div class="ver">Version __VERSION__, build __BUILD__</div></div>
</aside>
<div class="content">
 <header class="top">
  <div class="ttl"><h1 id="pagetitle">Overview</h1><p id="pagesub"></p></div>
  <div class="tr"><div id="envsum" class="chips"></div>
   <span id="badge" class="pill wait"><i class="dot"></i><span>Connecting\u2026</span></span>
   <button id="refresh" title="Re-read your systems from Digital Advisor"><span class="ic-slot"></span><span class="lbl">Refresh</span></button>
   <button id="dlsys" class="p" title="Download every system as an Excel file" disabled><span class="ic-slot"></span><span class="lbl">Download systems</span></button></div>
 </header>
 <main id="main"></main>
</div></div>
<div id="toasts" role="status" aria-live="polite"></div>
<script>
// Browser side. KEY is the per-run key the server injected; every request must send it.
const KEY="__KEY__", $=s=>document.querySelector(s);
const esc=s=>String(s==null?"":s).replace(/[&<>"]/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c]));
// Call the local Python server (never NetApp directly). Throws if the reply has an 'error'.
async function api(path,body){const o={headers:{"X-AIQ-Key":KEY,"Content-Type":"application/json"}};
 if(body!==undefined){o.method="POST";o.body=JSON.stringify(body)}
 const r=await fetch(path,o);const j=await r.json();if(j.error)throw new Error(j.error);return j}
// Tiny DOM helper: el('div',{class:'x'}, child, ...) builds an element.
function el(tag,attrs,...kids){const e=document.createElement(tag);for(const[k,v]of Object.entries(attrs||{})){
 if(k==="class")e.className=v;else if(k.startsWith("on"))e.addEventListener(k.slice(2),v);else e.setAttribute(k,v)}
 for(const c of kids.flat())if(c!=null)e.append(c.nodeType?c:document.createTextNode(c));return e}
const S={tools:[],env:null,status:{},tabs:{},scopes:[]};
// ---------- icons
// Small stroke icons drawn for this app. icon(name,size) returns a <span> holding an inline SVG.
const ICONS={dot:'<circle cx="12" cy="12" r="3"/>',
 home:'<path d="M3 11l9-8 9 8v9a1 1 0 0 1-1 1h-5v-6H9v6H4a1 1 0 0 1-1-1z"/>',
 plug:'<path d="M9 2v6M15 2v6M6 8h12v3a6 6 0 0 1-12 0zM12 17v5"/>',
 grid:'<rect x="3" y="3" width="7" height="7" rx="1.5"/><rect x="14" y="3" width="7" height="7" rx="1.5"/><rect x="3" y="14" width="7" height="7" rx="1.5"/><rect x="14" y="14" width="7" height="7" rx="1.5"/>',
 server:'<rect x="3" y="4" width="18" height="6" rx="1.5"/><rect x="3" y="14" width="18" height="6" rx="1.5"/><path d="M7 7h.01M7 17h.01"/>',
 layers:'<path d="M12 3l9 5-9 5-9-5z"/><path d="M3 13l9 5 9-5"/>',
 database:'<ellipse cx="12" cy="5" rx="8" ry="3"/><path d="M4 5v6c0 1.7 3.6 3 8 3s8-1.3 8-3V5M4 11v6c0 1.7 3.6 3 8 3s8-1.3 8-3v-6"/>',
 alert:'<path d="M12 3l10 18H2z"/><path d="M12 10v5M12 18h.01"/>',
 lifebuoy:'<circle cx="12" cy="12" r="9"/><circle cx="12" cy="12" r="3.5"/><path d="M5.6 5.6l3.9 3.9M14.5 14.5l3.9 3.9M18.4 5.6l-3.9 3.9M9.5 14.5l-3.9 3.9"/>',
 trend:'<path d="M3 17l6-6 4 4 8-9M15 6h6v6"/>',
 upcircle:'<circle cx="12" cy="12" r="9"/><path d="M12 16V8M8.5 11.5L12 8l3.5 3.5"/>',
 search:'<circle cx="11" cy="11" r="7"/><path d="M20 20l-4-4"/>',
 cycle:'<path d="M21 12a9 9 0 0 1-15.5 6.2M3 12A9 9 0 0 1 18.5 5.8M18.5 2v4h-4M5.5 22v-4h4"/>',
 download:'<path d="M12 3v12M7 11l5 5 5-5M4 20h16"/>',
 gauge:'<path d="M4 18a8 8 0 1 1 16 0"/><path d="M12 18l4-6"/>',
 sliders:'<path d="M4 7h10M18 7h2M4 17h2M10 17h10"/><circle cx="16" cy="7" r="2"/><circle cx="8" cy="17" r="2"/>',
 code:'<path d="M8 8l-5 4 5 4M16 8l5 4-5 4M14 5l-4 14"/>',
 list:'<path d="M8 6h13M8 12h13M8 18h13M3 6h.01M3 12h.01M3 18h.01"/>',
 sun:'<circle cx="12" cy="12" r="4"/><path d="M12 2v2M12 20v2M2 12h2M20 12h2M5 5l1.5 1.5M17.5 17.5L19 19M5 19l1.5-1.5M17.5 6.5L19 5"/>',
 moon:'<path d="M20 14.5A8 8 0 1 1 9.5 4 6.5 6.5 0 0 0 20 14.5z"/>',
 chev:'<path d="M9 6l6 6-6 6"/>'};
function icon(n,size){const s=el("span",{class:"ic"});const z=size||18;
 s.innerHTML='<svg viewBox="0 0 24 24" width="'+z+'" height="'+z+'" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'+(ICONS[n]||ICONS.dot)+'</svg>';return s}
// Pick an icon for a tool from its name.
function toolIcon(name){const n=name.toLowerCase();const m=[["summary","grid"],["inventor","server"],["cluster","layers"],["volume","database"],["risk","alert"],["case","lifebuoy"],["forecast","trend"],["upgrade","upcircle"],["lifecycle","cycle"],["search","search"]].find(x=>n.includes(x[0]));return m?m[1]:"dot"}
// ---------- theme, header icons, toasts
(function(){let t=null;try{t=localStorage.getItem("aiq-theme")}catch(e){}
  if(!t)t=(window.matchMedia&&matchMedia("(prefers-color-scheme: dark)").matches)?"dark":"light";
  $("#refresh .ic-slot").append(icon("cycle",16));$("#dlsys .ic-slot").append(icon("download",16));
  const apply=v=>{document.documentElement.dataset.theme=v;$("#theme .lbl").textContent=v==="dark"?"Light mode":"Dark mode";
   $("#theme .ic-slot").replaceChildren(icon(v==="dark"?"sun":"moon",16));try{localStorage.setItem("aiq-theme",v)}catch(e){}};
  apply(t);$("#theme").onclick=()=>apply(document.documentElement.dataset.theme==="dark"?"light":"dark")})();
// Short message in the corner; kind is "ok", "bad" or empty.
function toast(msg,kind){const t=el("div",{class:"toast "+(kind||"")},msg);$("#toasts").append(t);setTimeout(()=>t.classList.add("out"),4200);setTimeout(()=>t.remove(),4700)}
// ---------- help pop-ups
// Plain-language directions that open in a dialog from any "?" help link on a page.
// Each block is [kind, content]: h = heading, p = paragraph, ul = list, code = command lines.
const HELP={
 token:{title:"Providing your token",body:[
  ["p","Enter the MCP server address first (see the link under that field). The token stays on this computer. The browser never sees it and it never appears in logs. Pick one of these three ways to give it to the app."],
  ["h","1. Type it in"],["p","Open the Connection page, paste your Digital Advisor personal access token and select Connect. It is kept in memory only and is gone when you stop the app."],
  ["h","2. Type it in and save it"],["p","Turn on \u201cSave token on this computer\u201d before you select Connect. The token is written to ~/.config/aiq/mcp.json, readable only by you, and the app connects with it on the next start. Select \u201cForget saved token\u201d to delete the file."],
  ["h","3. Set AIQ_TOKEN before starting the app"],["p","Nothing is written to disk. The variable lasts only for that terminal window."],
  ["p","macOS or Linux (Terminal):"],["code","export AIQ_TOKEN='paste-your-token-here'\npython3 ntap_mcp_console_customer.py"],
  ["p","Windows (PowerShell):"],["code","$env:AIQ_TOKEN = 'paste-your-token-here'\npython3 ntap_mcp_console_customer.py"],
  ["p","Windows (Command Prompt):"],["code","set AIQ_TOKEN=paste-your-token-here\npython3 ntap_mcp_console_customer.py"],
  ["p","Never put the token inside the .py file or in anything you share or commit to a repository. If you think it was exposed, create a new token in Digital Advisor."]]},
 server:{title:"MCP server address",body:[
  ["p","This is the web address of the Digital Advisor MCP server your organization uses. It is not built into this app, so each person enters it once."],
  ["h","Where to get it"],
  ["ul",["Ask the person who gave you access to Digital Advisor, or Mike Palic.","It starts with https:// and is used exactly as you type it. Plain http:// is accepted only for a test server on this computer."]],
  ["h","How it is saved"],
  ["ul",["It is saved automatically when you select Connect or Reconnect. There is no separate save button.","It is written to ~/.config/aiq/server.json on this computer, a small file that only you can read. It holds the address only, never your token.","The next time you start the app the field is filled in for you. If a token is saved too, or AIQ_TOKEN is set, the app also connects by itself.","To change it, type a new address and select Connect. The new one replaces the old one.","The address is not stored in the app file or in the repository, so each person enters their own."]],
  ["h","Setting it without typing"],
  ["p","Set AIQ_MCP_URL before starting the app and that address is used instead of the saved one. Nothing is written to the file unless you change the address in the field and select Connect."]]},
 scope:{title:"Choosing a scope",body:[
  ["p","Scope sets which systems a page reads. Filters under \u201cAdvanced filters\u201d are optional and narrow the results further."],
  ["ul",["All systems: reads everything your token can see.","By site: reads one site. Pick it from the list.","Per cluster: reads only the clusters you tick. Use the search box to find a name, and Select all to tick every match."]],
  ["p","If a list is empty, press Refresh at the top of the page to read your environment again."]]},
 diagnostics:{title:"Discovery diagnostics",body:[
  ["p","This shows what the app asked Digital Advisor while it built your list of systems, sites and clusters, and what came back."],
  ["ul",["Use \u201cSave diagnostics to Downloads\u201d to write it to a file you can send to whoever is supporting you.","It can include system and cluster names, so check it before sharing outside your company.","It never includes your token."]]]},
 capacity:{title:"How capacity is split",body:[
  ["p","Digital Advisor reports capacity per system. The app adds it up by platform family and shows raw, usable, used and free space in TiB (the source values are in KiB)."],
  ["ul",["ONTAP is split into AFF, FAS and ASA using each system's model.","Any gap between those and the customer-level ONTAP total appears as \u201cONTAP (not split)\u201d. This only happens when the scope is All systems.","E-Series and StorageGRID are shown as their own families."]]]},
 asup:{title:"How AutoSupport downloads work",body:[
  ["ul",["Files go to the ASUPDownloads folder inside your Downloads folder, with one subfolder per node.","Files already downloaded in full are skipped, so Start also resumes an interrupted run.","Failed downloads retry automatically with a growing wait. A web page returned in place of a file is rejected and counted as a failure.","\u201cSubject contains\u201d filters by AutoSupport type, for example WEEKLY_LOG. \u201cNewest per node\u201d limits how many files are taken per node.","A run log is saved in a _logs folder next to the downloads."]]]},
 pacing:{title:"Pacing",body:[
  ["p","Digital Advisor limits how fast it can be called. These settings keep the app under that limit."],
  ["ul",["Delay between calls: the minimum gap between requests.","Calls in flight: how many requests may be in progress together.","On a 429 or 5xx reply the app waits longer, honours the server's Retry-After header, and retries up to 5 times. A 401 or 403 stops immediately because the token is the problem."]],
  ["p","If you see many retries in the Log page, raise the delay or lower the calls in flight."]]},
 discovery:{title:"Discovery query",body:[
  ["p","By default the app lists your systems automatically by reading the inventory tool page by page. You normally do not need to change anything here."],
  ["p","If you want to use your own read-only GraphQL query instead, paste it in the box. It is sent through the execute tool. Leave the box empty to go back to the automatic method."]]}};
// A small "? label" link that opens the pop-up for a topic.
function helpLink(topic,label){return el("button",{type:"button",class:"help-link",onclick:()=>openHelp(topic)},el("span",{class:"q","aria-hidden":"true"},"?"),el("span",{},label||"More help"))}
function openHelp(topic){const h=HELP[topic];if(!h)return;const prev=document.activeElement;
 const body=el("div",{class:"modal-b"});
 h.body.forEach(([k,v])=>{if(k==="h")body.append(el("h4",{},v));else if(k==="p")body.append(el("p",{},v));else if(k==="code")body.append(el("pre",{},v));else if(k==="ul")body.append(el("ul",{},v.map(x=>el("li",{},x))))});
 const close=()=>{back.remove();document.removeEventListener("keydown",key);if(prev&&prev.focus)prev.focus()};
 const key=e=>{if(e.key==="Escape")close()};
 const x=el("button",{type:"button","aria-label":"Close",onclick:close},"\u2715");
 const back=el("div",{class:"modal-back",onclick:e=>{if(e.target===back)close()}},el("div",{class:"modal",role:"dialog","aria-modal":"true","aria-label":h.title},el("div",{class:"modal-h"},el("h2",{},h.title),x),body));
 document.body.append(back);document.addEventListener("keydown",key);x.focus()}
// Tabs: addTab registers a panel and a sidebar item in a group (conn, data, ops, dev);
// showTab switches panels, updates the page title and runs the tab's onShow hook.
function addTab(id,label,panel,onShow,opt){opt=opt||{};S.tabs[id]={panel,onShow,label,sub:opt.sub||""};panel.classList.add("panel");$("#main").append(panel);
  const b=el("button",{class:"nav-i",onclick:()=>showTab(id),"data-id":id},icon(opt.icon||"dot",18),el("span",{class:"nl"},label));
  $("#g-"+(opt.group||"data")).append(b)}
function showTab(id){for(const[k,t]of Object.entries(S.tabs))t.panel.classList.toggle("on",k===id);
  document.querySelectorAll("#nav button").forEach(b=>b.classList.toggle("on",b.dataset.id===id));
  const t=S.tabs[id];$("#pagetitle").textContent=t.label;$("#pagesub").textContent=t.sub||"";if(t.onShow)t.onShow()}
// Always write the product name as ONTAP, whatever case the server used ("Ontap", "ontap").
function ontap(t){return String(t).replace(/\bontap\b/gi,"ONTAP")}
// 'ontapClusters' -> 'ONTAP Clusters' for tab labels.
function pretty(n){return ontap(n.replace(/[_-]+/g," ").replace(/([a-z])([A-Z])/g,"$1 $2").replace(/^./,c=>c.toUpperCase()))}
// ---------- result handling
// resText/parseRes unwrap an MCP result; records() picks the list of rows out of a reply;
// flatten() turns nested JSON into dotted columns (a.b.c); shape() summarises a reply for Diagnostics.
function resText(res){return (res.content||[]).filter(c=>c.type==="text").map(c=>c.text).join("\n")}
function parseRes(res){if(res.structuredContent!=null)return res.structuredContent;const t=resText(res);try{return JSON.parse(t)}catch(e){return t}}
function records(d){if(Array.isArray(d))return d.map(x=>typeof x==="object"&&x?x:{value:x});
 if(d&&typeof d==="object"){let best=null;(function w(o,depth){if(depth>3||!o||typeof o!=="object")return;
 for(const v of Object.values(o)){if(Array.isArray(v)&&v.length&&typeof v[0]==="object"){if(!best||v.length>best.length)best=v}else w(v,depth+1)}})(d,0);
 return best||[d]}return [{value:d}]}
// say() turns a list of objects into readable text instead of raw JSON. At the top level each item
// goes on its own line; an item with a displayName becomes "Name (link)", any other item becomes
// "field: value, field: value".
function say(v,top){if(v==null)return "";
 if(Array.isArray(v))return v.map(x=>say(x,false)).filter(Boolean).join(top?"\n":"; ");
 if(typeof v==="object"){if(typeof v.displayName==="string")return v.url?v.displayName+" ("+v.url+")":v.displayName;
  return Object.entries(flatten(v,"",{})).filter(([k,x])=>x!==""&&x!=null).map(([k,x])=>k+": "+x).join(", ")}
 return String(v)}
// Every serial number found anywhere in a record (for example inside riskInstances), in order, without repeats.
function serialsOf(o,out){out=out||[];if(Array.isArray(o))o.forEach(x=>serialsOf(x,out));
 else if(o&&typeof o==="object")for(const[k,v]of Object.entries(o)){if(/^serial(number|no)?$/i.test(k)&&(typeof v==="string"||typeof v==="number")){const t=String(v);if(t&&!out.includes(t))out.push(t)}else serialsOf(v,out)}
 return out}
// Serial number -> hostname from the systems already read for this environment.
function hostMap(){const m=new Map();((S.env&&S.env.systems)||[]).forEach(x=>{if(x.serial&&(x.hostname||x.clusterName))m.set(String(x.serial),x.hostname||x.clusterName)});return m}
function flatten(o,p,out){if(o&&typeof o==="object"&&!Array.isArray(o)){const ks=Object.keys(o);if(!ks.length&&p)out[p]="";
 for(const k of ks)flatten(o[k],p?p+"."+k:k,out)}
 else if(Array.isArray(o)){if(o.every(x=>x==null||typeof x!=="object"))out[p]=o.join(", ");else out[p]=say(o,true)}
 else out[p||"value"]=o;return out}
function shape(d,depth=0){if(Array.isArray(d))return "array["+d.length+"]"+(d.length&&depth<2?" of "+JSON.stringify(shape(d[0],depth+1)):"");
 if(d&&typeof d==="object"){if(depth>2)return "object";const o={};for(const k of Object.keys(d).slice(0,15))o[k]=shape(d[k],depth+1);return o}return typeof d}
// Same idea as the Python find_cursor: find the 'next page' cursor, honouring pageInfo.hasNextPage.
function findCursor(d,depth=0){if(d&&typeof d==="object"&&!Array.isArray(d)){const pi=d.pageInfo;if(pi&&typeof pi==="object"&&"hasNextPage" in pi)return pi.hasNextPage&&pi.endCursor?String(pi.endCursor):null;
 for(const k of["nextCursor","next_cursor","endCursor","nextPageToken","nextToken"])if(d[k])return String(d[k]);
 if(depth<3)for(const v of Object.values(d)){if(v&&typeof v==="object"&&!Array.isArray(v)){const c=findCursor(v,depth+1);if(c)return c}}}return null}
function moreHint(d){return !!(d&&typeof d==="object"&&(d.hasMore||d.hasNextPage||(d.pageInfo&&d.pageInfo.hasNextPage)))}
// ---------- schema form
// Every tool tab's filter form is generated from the tool's own inputSchema, so new tools and
// new filters appear automatically. enums/booleans -> dropdown with '(not set)', arrays -> comma
// text (or JSON if the items are objects), numbers are checked, objects are JSON. None are required.
function schemaType(p){const t=Array.isArray(p.type)?p.type.find(x=>x!=="null"):p.type;return t||(p.enum?"string":"string")}
function makeField(key,p,isReq){const t=schemaType(p);let input,get;
 if(p.enum){input=el("select",{},el("option",{value:""},"(not set)"),p.enum.map(v=>el("option",{value:JSON.stringify(v)},String(v))));
  get=()=>input.value===""?undefined:JSON.parse(input.value)}
 else if(t==="boolean"){input=el("select",{},el("option",{value:""},"(not set)"),el("option",{value:"true"},"true"),el("option",{value:"false"},"false"));
  get=()=>input.value===""?undefined:input.value==="true"}
 else if(t==="integer"||t==="number"){input=el("input",{type:"text",placeholder:t});
  get=()=>{const v=input.value.trim();if(v==="")return undefined;const n=Number(v);
   if(Number.isNaN(n)||(t==="integer"&&!Number.isInteger(n)))throw new Error(key+" must be a "+t);return n}}
 else if(t==="array"&&schemaType(p.items||{})==="object"){input=el("textarea",{placeholder:'JSON array, e.g. [{"serialNumber":"..."}]'});
  get=()=>{const v=input.value.trim();if(v==="")return undefined;try{const j=JSON.parse(v);if(!Array.isArray(j))throw 0;return j}catch(e){throw new Error(key+" must be a JSON array")}}}
 else if(t==="array"){input=el("input",{type:"text",placeholder:"comma-separated"});const nt=schemaType(p.items||{});
  get=()=>{const v=input.value.trim();if(v==="")return undefined;return v.split(",").map(s=>s.trim()).filter(Boolean).map(s=>{
   if(nt==="integer"||nt==="number"){const n=Number(s);if(Number.isNaN(n))throw new Error(key+": '"+s+"' is not a number");return n}return s})}}
 else if(t==="object"){input=el("textarea",{placeholder:"JSON object"});
  get=()=>{const v=input.value.trim();if(v==="")return undefined;try{return JSON.parse(v)}catch(e){throw new Error(key+" is not valid JSON")}}}
 else{input=el("input",{type:"text"});get=()=>input.value===""?undefined:input.value}
 const help=el("div",{class:"help",title:"click to expand",onclick:e=>e.currentTarget.classList.toggle("open")},p.description||"");
 return{key,req:isReq,get,nodes:[el("label",{},key),el("div",{},input,p.description?help:null)]}}
// Build the form grid; args() collects only the fields the user filled in.
function buildForm(props,required,skip){const f=Object.keys(props).filter(k=>!skip.includes(k)).map(k=>makeField(k,props[k],required.includes(k)));
 f.sort((a,b)=>(b.req-a.req));const grid=el("div",{class:"grid"},f.flatMap(x=>x.nodes));
 return{grid,args(){const a={};for(const x of f){const v=x.get();if(v!==undefined)a[x.key]=v;}return a}}}
// ---------- tables / export
// One sortable, searchable table (max 500 rows on screen; downloads include every row).
// Numbers are right-aligned; the first column is emphasised; headers stay visible while scrolling.
function emptyState(title,text){return el("div",{class:"empty"},el("b",{},title),el("p",{},text))}
// Table cells: "Name (https://link)" lines become a clickable Name, and a bare web address becomes a
// link too. Only http and https links are made clickable; everything else is shown as plain text.
function linkify(v){const lines=String(v).split("\n");
 return lines.map(l=>{let m=/^(.*?)\s*\((https?:\/\/[^\s)]+)\)\s*$/.exec(l);
  if(m)return '<a href="'+esc(m[2])+'" target="_blank" rel="noopener noreferrer" title="'+esc(m[2])+'">'+esc(ontap(m[1]||m[2]))+'</a>';
  if(/^https?:\/\/\S+$/.test(l))return '<a href="'+esc(l)+'" target="_blank" rel="noopener noreferrer">'+esc(l)+'</a>';
  return esc(ontap(l))}).join('<span class="sep"> \u00b7 </span>')}
function table(host,cols,rows,onExport){host.innerHTML="";let sortC=null,asc=true,filt="";
 const fi=el("input",{type:"search",placeholder:"Search results","aria-label":"Search results",oninput:e=>{filt=e.target.value.toLowerCase();draw()}});
 const info=el("span",{class:"count"});const wrap=el("div",{class:"tw"});
 const exp=onExport?el("div",{class:"tr"},el("span",{class:"slabel"},"Export"),el("div",{class:"seg"},el("button",{onclick:()=>onExport("xlsx",cur())},"Excel"),
  el("button",{onclick:()=>onExport("csv",cur())},"CSV"),el("button",{onclick:()=>onExport("json",cur())},"JSON"))):null;
 host.append(el("div",{class:"tbar"},el("label",{class:"sbox"},icon("search",16),fi),info,el("span",{class:"sp"}),exp),wrap);
 function cur(){let r=rows;if(filt)r=r.filter(x=>cols.some(c=>String(x[c]??"").toLowerCase().includes(filt)));
  if(sortC)r=[...r].sort((a,b)=>{const x=a[sortC],y=b[sortC];const c=(typeof x==="number"&&typeof y==="number")?x-y:String(x??"").localeCompare(String(y??""),undefined,{numeric:true});return asc?c:-c});return r}
 function draw(){const r=cur();info.textContent=r.length.toLocaleString()+(r.length===1?" row":" rows")+(r.length>500?", showing the first 500":"");
  if(!r.length){wrap.replaceChildren(emptyState(rows.length?"No rows match your search":"No rows returned","Clear the search box, or poll again with a different scope."));return}
  const isNum=c=>rows.slice(0,50).every(x=>x[c]===""||x[c]==null||typeof x[c]==="number");
  wrap.innerHTML="<table><thead><tr>"+cols.map(c=>"<th data-c=\""+esc(c)+"\" class=\""+(isNum(c)?"num ":"")+(sortC===c?(asc?"asc":"desc"):"")+"\">"+esc(ontap(c))+"</th>").join("")+"</tr></thead><tbody>"+
  r.slice(0,500).map(x=>"<tr>"+cols.map(c=>"<td class=\""+(typeof x[c]==="number"?"num":"")+"\" title=\""+esc(x[c])+"\">"+(typeof x[c]==="number"?esc(x[c].toLocaleString(undefined,{maximumFractionDigits:2})):linkify(x[c]??""))+"</td>").join("")+"</tr>").join("")+"</tbody></table>";
  wrap.querySelectorAll("th").forEach(th=>th.onclick=()=>{const c=th.dataset.c;if(sortC===c)asc=!asc;else{sortC=c;asc=true}draw()})}
 draw()}
function csvOf(cols,rows){const q=v=>{v=String(v==null?"":v);return /[",\n]/.test(v)?'"'+v.replace(/"/g,'""')+'"':v};
 return [cols.map(q).join(",")].concat(rows.map(r=>cols.map(c=>q(r[c])).join(","))).join("\r\n")}
function saveBlob(blob,name){const a=el("a",{href:URL.createObjectURL(blob),download:name});document.body.append(a);a.click();a.remove()}
// Excel is built by the Python server (/api/xlsx); CSV and JSON are built here.
async function saveXlsx(spec,name){const r=await fetch("/api/xlsx",{method:"POST",headers:{"X-AIQ-Key":KEY,"Content-Type":"application/json"},body:JSON.stringify(spec)});
 if(!r.ok)throw new Error("export failed");saveBlob(await r.blob(),name)}
function colSpec(cols,rows){return cols.map(c=>{const vals=rows.slice(0,200).map(r=>r[c]).filter(v=>v!==""&&v!=null);
 const num=vals.length&&vals.every(v=>typeof v==="number");const w=Math.min(50,Math.max(10,c.length+2,...vals.map(v=>String(v).length+1)));return{h:c,w,t:num?"n":"s"}})}
// Workbook layout: Data sheet, Targets sheet (every target polled + result), About sheet.
function dataSpec(cols,rows,targets,about){return{sheets:[{name:"Data",columns:colSpec(cols,rows),rows:rows.map(r=>cols.map(c=>r[c]??"")),freeze:true,filter:true},
 {name:"Targets",columns:[{h:"Target",w:28},{h:"Type",w:12},{h:"Status",w:12},{h:"Rows",w:8,t:"n"},{h:"Message",w:60}],rows:targets.map(t=>[t.label,t.type,t.status,t.rows,t.msg||""]),freeze:true,filter:true},
 {name:"About",columns:[{h:"Item",w:24},{h:"Value",w:70}],rows:about,freeze:true,filter:false}]}}
function exporter(name,targetsFn,aboutFn,colsKeep){return async(kind,rows)=>{const cols=colsKeep();const stamp=new Date().toISOString().slice(0,16).replace(/[:T]/g,"-");
 try{if(kind==="xlsx")await saveXlsx(dataSpec(cols,rows,targetsFn(),aboutFn(rows.length)),name+"-"+stamp+".xlsx");
 else if(kind==="csv")saveBlob(new Blob([csvOf(cols,rows)],{type:"text/csv"}),name+"-"+stamp+".csv");
 else saveBlob(new Blob([JSON.stringify(rows.map(r=>r.__rec||r),null,2)],{type:"application/json"}),name+"-"+stamp+".json")}catch(e){toast(e.message,"bad")}}}
// ---------- header / status
// Refresh the connection pill, the environment chips and the overview page.
function paintChips(){const e=$("#envsum");e.replaceChildren();const s=S.status;if(!s.env)return;
 const cl=S.env&&S.env.clusters?S.env.clusters.length:null;
 [[s.env.systems,"systems"],[s.env.sites,"sites"],[cl,"clusters"]].forEach(([n,l])=>{if(n!=null)e.append(el("span",{class:"chip"},el("b",{},String(n)),l))})}
// While the app is busy connecting or reading systems S.busy holds the message and the badge pulses.
function paintBadge(){const s=S.status||{},b=$("#badge");
 if(S.busy){b.className="pill wait";b.replaceChildren(el("i",{class:"dot"}),el("span",{},S.busy));return}
 b.className="pill "+(s.connected?"ok":"bad");
 b.replaceChildren(el("i",{class:"dot"}),el("span",{},s.connected?"Connected":"Not connected"),s.connected?el("span",{class:"sub"},s.toolCount+" tools"):null)}
function busy(msg){S.busy=msg;paintBadge()}
async function refreshStatus(){try{const s=await api("/api/status");S.status=s;paintBadge();
 paintChips();$("#dlsys").disabled=!(s.env&&s.env.systems);
 if(S.connStatus)S.connStatus();if(S.renderHome)S.renderHome()}catch(e){}}
async function loadEnv(){const r=await api("/api/env");S.env=r.env;paintChips();if(S.renderHome)S.renderHome()}
async function loadTools(){S.tools=(await api("/api/tools")).tools||[]}
$("#refresh").onclick=async()=>{const b=$("#refresh"),l=b.querySelector(".lbl");b.disabled=true;l.textContent="Refreshing";
 busy("Reading your systems\u2026");try{await api("/api/env/refresh",{});await loadEnv();S.scopes.forEach(w=>w.fill());toast("Environment refreshed","ok")}catch(x){toast(x.message,"bad")}
 b.disabled=false;l.textContent="Refresh";busy(null);refreshStatus()};
$("#dlsys").onclick=async()=>{await loadEnv();const sy=S.env.systems;const rows=sy.map(s=>[s.customerId||"",s.site||"",s.clusterName||s.clusterId||"",s.serial,s.systemId||"",s.hostname||"",s.platform||"",s.model||""]);
 const cols=["Customer","Site","Cluster","Serial","System ID","Hostname","Platform","Model"].map(h=>({h,w:18}));
 try{await saveXlsx({sheets:[{name:"Systems",columns:cols,rows},{name:"About",columns:[{h:"Item",w:20},{h:"Value",w:50}],rows:[["Generated",new Date().toISOString()],["Fetched",S.env.fetchedAt],["Systems",sy.length]],filter:false}]},"my-systems.xlsx");toast("Systems downloaded","ok")}catch(e){toast(e.message,"bad")}};
// ---------- connection tab
// Token entry (optionally saved to a local JSON file), connect/reconnect, status and discovery diagnostics.
function connectionTab(){const stat=el("div"),msg=el("div",{class:"err"}),tok=el("input",{type:"password",placeholder:"Paste your personal access token",autocomplete:"off","aria-label":"Personal access token"});
 const remember=el("input",{type:"checkbox",id:"remember",class:"sw"});
 // MCP server address: entered once, saved on this computer, and prefilled next time.
 const srv=el("input",{type:"url",placeholder:"https://\u2026",autocomplete:"off",spellcheck:"false","aria-label":"MCP server address"});
 const saveServer=async()=>{const v=srv.value.trim();if(v&&v!==(S.status.mcpUrl||""))await api("/api/server",{url:v})};
 const run=async fn=>{msg.textContent="";busy("Connecting\u2026");try{await fn();busy("Reading your systems\u2026")}catch(e){msg.textContent=e.message}try{await afterConnect()}finally{busy(null)}};
 const go=el("button",{class:"p",onclick:()=>run(async()=>{await saveServer();if(tok.value.trim()){await api("/api/token",{token:tok.value,save:remember.checked});tok.value=""}else await api("/api/connect",{})})},"Connect");
 const re=el("button",{onclick:()=>run(async()=>{await saveServer();await api("/api/connect",{})})},"Reconnect");
 const forget=el("button",{onclick:async()=>{if(!confirm("Delete the saved token file from this computer?"))return;try{await api("/api/token/forget",{});toast("Saved token deleted","ok")}catch(e){msg.textContent=e.message}await afterConnect()}},"Forget saved token");
 const dg=el("pre"),dmsg=el("span",{class:"muted small"});
 const saveD=el("button",{onclick:async()=>{try{const r=await api("/api/disc/save",{});dmsg.textContent="Saved to "+r.path}catch(e){dmsg.textContent=e.message}}},"Save diagnostics to Downloads");
 const showD=async()=>{try{const d=(await api("/api/disc")).disc;dg.textContent=d.length?JSON.stringify(d,null,2):"No discovery calls yet."}catch(e){}};
 S.afterDisc=showD;
 S.connStatus=()=>{const s=S.status,e=S.env;forget.style.display=s.tokenSaved?"":"none";if(!srv.value&&s.mcpUrl)srv.value=s.mcpUrl;
  stat.innerHTML='<dl class="kv"><dt>Server</dt><dd class="mono">'+(s.hasUrl?esc(s.mcpUrl):"<b>Not set</b>")+'</dd><dt>Token</dt><dd>'+(s.hasToken?esc(s.tokenSource):"<b>Not set</b>")+'</dd><dt>Tools</dt><dd>'+(s.connected?s.toolCount+" available":"Not connected")+'</dd><dt>Environment</dt><dd>'+
   (s.env?s.env.systems+" systems, "+s.env.sites+" sites"+(e&&e.clusters?", "+e.clusters.length+" clusters":"")+(s.env.fetchedAt?"<br><span class=muted>Updated "+esc(s.env.fetchedAt)+"</span>":""):"Not discovered yet")+'</dd></dl>'+
   (s.error?'<div class="err" style="margin-top:14px">'+esc(s.error)+'</div>':"")};
 return el("div",{class:"stack"},el("div",{class:"two"},
  el("section",{class:"card pad"},el("h3",{style:"font-size:16px;margin-bottom:14px"},"Connect to Digital Advisor"),
   el("div",{class:"field"},el("label",{},"MCP server address"),srv,el("div",{class:"hint"},"Saved on this computer so you only enter it once.",helpLink("server","Where do I find this?"))),
   el("div",{class:"field"},el("label",{},"Personal access token"),tok),
   el("div",{class:"srow"},el("label",{for:"remember"},remember,el("span",{},el("b",{style:"font-weight:600"},"Save token on this computer"),el("div",{class:"hint"},"Writes ~/.config/aiq/mcp.json, readable only by you. Leave this off to keep the token for this session only.",helpLink("token","More help"))))),
   el("div",{class:"actions",style:"margin-top:6px"},go,re,forget),msg,
   el("p",{class:"hint",style:"margin-top:16px"},"The token stays on this computer. The browser never sees it and it never appears in logs. You can also set AIQ_TOKEN before starting the app.",helpLink("token","How to provide your token"))),
  el("section",{class:"card pad"},el("h3",{style:"font-size:16px;margin-bottom:14px"},"Status"),stat)),
  el("details",{class:"fold card"},el("summary",{},"Discovery diagnostics"),el("div",{class:"fold-b"},el("p",{class:"hint"},"What the app asked the server while building your environment. Save it to Downloads if you need to share it. It may include system names.",helpLink("diagnostics","About this")),el("div",{class:"actions"},saveD,dmsg),dg)))}
// After (re)connecting: reload tools and environment, refill scope pickers, rebuild tool tabs.
async function afterConnect(){await refreshStatus();await loadTools();await loadEnv();S.scopes.forEach(w=>w.fill());buildDynamicTabs();if(S.afterDisc)S.afterDisc()}
// ---------- tools tab
// Raw view of every tool: description, schema, and a box to run it with JSON arguments.
function toolsTab(){const root=el("div",{class:"stack"});const list=el("div",{class:"stack"});root.append(list);
 S.renderTools=()=>{list.innerHTML="";if(!S.tools.length){list.append(el("section",{class:"card"},emptyState("No tools yet","Connect on the Connection tab and the server's tools appear here.")));return}
  for(const t of S.tools){const out=el("pre",{},"");out.style.display="none";const arg=el("textarea",{},"{}");
  const run=el("button",{class:"p",onclick:async()=>{out.style.display="";out.textContent="Running…";try{const a=JSON.parse(arg.value||"{}");out.textContent=JSON.stringify((await api("/api/call",{name:t.name,arguments:a})).result,null,2)}catch(e){out.textContent="Error: "+e.message}}},"Run tool");
  list.append(el("details",{class:"fold card"},el("summary",{},el("span",{class:"mono"},t.name),el("span",{class:"muted",style:"font-weight:400;overflow:hidden;text-overflow:ellipsis;white-space:nowrap"},blurbOf(t))),
   el("div",{class:"fold-b"},describeTool(t),el("p",{class:"slabel",style:"margin:12px 0 4px"},"Input schema"),el("pre",{},JSON.stringify(t.inputSchema||{},null,2)),el("p",{class:"slabel",style:"margin:12px 0 4px"},"Arguments (JSON)"),arg,el("div",{class:"actions"},run),out)))}};
 return root}
// ---------- scope picker (All / By site / Per cluster)
// Shared by every tool tab, Capacity and AutoSupport. get() returns the choice or throws a
// friendly message (e.g. 'Tick at least one cluster').
function scopeWidget(){let val="all";
 const seg=el("div",{class:"seg",role:"group","aria-label":"Scope"});
 const btns=[["all","All systems"],["site","By site"],["cluster","Per cluster"]].map(([v,l])=>el("button",{type:"button","data-v":v,onclick:()=>setScope(v)},l));seg.append(...btns);
 const siteSel=el("select",{style:"display:none","aria-label":"Site"}),clWrap=el("div",{class:"clwrap",style:"display:none"});
 const clFind=el("input",{placeholder:"Find a cluster","aria-label":"Find a cluster",oninput:()=>narrow()}),clBox=el("div",{class:"cl"}),clCount=el("span",{class:"clcount"});
 const clHead=el("div",{class:"clhead"},el("div",{class:"sbox"},clFind),clCount);clWrap.append(clHead,clBox);
 function count(){const all=clBox.querySelectorAll("input.c"),on=clBox.querySelectorAll("input.c:checked");clCount.textContent=on.length+" of "+all.length+" selected"}
 function narrow(){const q=clFind.value.toLowerCase();clBox.querySelectorAll("label.cr").forEach(l=>l.style.display=l.textContent.toLowerCase().includes(q)?"":"none")}
 function fill(){const env=S.env||{};siteSel.innerHTML="";(env.siteList||[]).forEach(x=>siteSel.append(el("option",{value:x.id},x.name||x.id)));
  clBox.innerHTML="";const cl=env.clusters||[];clHead.style.display=cl.length>8?"":"none";
  if(!cl.length){clBox.append(el("span",{class:"muted small",style:"padding:6px 8px"},"No clusters found. Press Refresh."));return}
  clBox.append(el("label",{class:"all"},el("input",{type:"checkbox",onchange:e=>{clBox.querySelectorAll("input.c").forEach(i=>{if(i.closest("label").style.display!=="none")i.checked=e.target.checked});count()}}),el("span",{},"Select all")));
  cl.forEach(c=>clBox.append(el("label",{class:"cr"},el("input",{type:"checkbox",class:"c",value:c.id,"data-name":c.name||c.id,onchange:count}),el("span",{title:c.name||c.id},c.name||c.id))));count()}
 function setScope(v){val=v;btns.forEach(b=>b.classList.toggle("on",b.dataset.v===v));fill();siteSel.style.display=v==="site"?"":"none";clWrap.style.display=v==="cluster"?"":"none"}
 const w={fill,set:setScope,node:el("div",{class:"scope"},el("div",{class:"scope-top"},el("span",{class:"slabel"},"Scope"),seg,helpLink("scope","What do these mean?")),siteSel,clWrap),
  get(){const sc={scope:val,site:null,clusters:[]};
   if(val==="site"){const o=siteSel.selectedOptions[0];if(!o)throw new Error("No sites found. Press Refresh to read your environment again.");sc.site={id:o.value,name:o.textContent}}
   if(val==="cluster"){clBox.querySelectorAll("input.c:checked").forEach(i=>sc.clusters.push({id:i.value,name:i.dataset.name}));if(!sc.clusters.length)throw new Error("Select at least one cluster.")}
   return sc}};
 btns[0].classList.add("on");fill();S.scopes.push(w);return w}
// Does a system belong to the chosen site or clusters?
function inScope(s,sc){if(sc.scope==="site")return s.siteId===sc.site.id||s.site===sc.site.id||s.site===sc.site.name;
 if(sc.scope==="cluster")return sc.clusters.some(c=>c.id===s.clusterId||(s.clusterName&&c.name===s.clusterName));return true}
// ---------- per-tool tab
// Friendly one-line descriptions for known tools; unknown tools fall back to the server's first sentence.
const BLURB={summary:"Counts of systems, sites and clusters, with breakdowns.",
 inventory:"Every system (node): hardware, support contract, end-of-support dates and AutoSupport status.",
 ontapclusters:"ONTAP clusters with their versions and upgrade recommendations.",
 volumes:"Volumes with capacity use, efficiency, protection and protocols.",
 risks:"Open risks and recommended actions for your systems.",
 cases:"Support cases, open or closed.",
 capacityforecast:"When capacity is forecast to run out.",
 upgradeadvisor:"ONTAP upgrade plan for a cluster. Needs a cluster and a target version (under Advanced filters).",
 search:"Look up customers, sites, clusters or systems by name or ID.",
 storagelifecycle:"Capacity add-on, renewal, tech refresh and expansion planning."};
function sentences(t){return String(t||"").replace(/\s+/g," ").trim().split(/(?<=[.!?])\s+(?=[A-Z])/).filter(Boolean)}
// One-line summary of a tool: ours for known tools, else the server's first useful sentence.
function blurbOf(tool){const all=sentences(tool.description);let blurb=BLURB[tool.name.toLowerCase()];
 if(!blurb){const f=all.find(x=>!/^use this tool/i.test(x))||all[0]||"";blurb=f.length>150?f.slice(0,147).replace(/\s+\S*$/,"")+"…":f}
 return blurb}
// The server's full description as short bullets under 'About this tool'.
function describeTool(tool){const all=sentences(tool.description);const root=el("div",{class:"about"});
 if(all.length)root.append(el("details",{class:"fold plain"},el("summary",{},"About this tool"),el("ul",{},all.map(x=>el("li",{},x)))));return root}
const SKIP=["autosupport","capacity","execute","introspect","feedback"];
const ORDER=["summary","inventor","cluster","volume","risk","case","forecast","upgrade","search"];
function platformOk(s,f){if(!f)return true;const p=(s.platform||"").toLowerCase().replace(/[^a-z]/g,"");return p.includes(f)}
// Builds one tab from a tool definition. It finds the tool's customer / site / cluster / serial
// properties by name and uses them for the scope picker; all other properties become the
// optional 'Advanced filters' form.
function buildToolTab(tool){const sch=tool.inputSchema||{},props=sch.properties||{},keys=Object.keys(props);
 const custKey=keys.find(k=>/^customer_?ids?$/i.test(k)),siteKey=keys.find(k=>/^site_?ids?$/i.test(k)),clKey=keys.find(k=>/^cluster_?ids?$/i.test(k));
 const sysKey=keys.find(k=>/serial/i.test(k))||keys.find(k=>/^system_?ids?$/i.test(k));
 const sysId2=sysKey&&/serial/i.test(sysKey)?keys.find(k=>/^system_?id$/i.test(k)):null;
 const kind=sysKey?"system":custKey?"customer":"none";
 const skip=[custKey,sysKey,sysId2,siteKey,clKey].filter(Boolean);const form=buildForm(props,sch.required||[],skip);
 const st={targets:[],results:[],running:false,cancel:false,rows:[],cols:[],args:null,shape:null};
 const prog=el("span",{class:"muted small"}),tbl=el("div"),diag=el("pre"),msg=el("div",{class:"err"}),pbar=el("div",{class:"pbar"},el("i"));const scope=scopeWidget();
 const plat=el("select",{},el("option",{value:""},"All platforms"),el("option",{value:"ontap"},"ONTAP"),el("option",{value:"eseries"},"E-Series"),el("option",{value:"storagegrid"},"StorageGRID"));
 const idv=(v,k)=>(props[k]||{}).type==="array"?[v]:v;
 const unit=()=>st.targets.length&&st.targets[0].type==="cluster"?"clusters":st.targets.length&&st.targets[0].type==="site"?"site":kind==="system"?"systems":kind==="customer"?"customer IDs":"call";
// What to poll: per cluster or per site if the tool takes those IDs, otherwise per system
 // (tools with serial numbers) or per customer. 'All' with no ID-style input is a single call.
 function makeTargets(){const env=S.env||{customers:[],systems:[]},sc=scope.get();
  if(sc.scope==="cluster"){if(clKey)return sc.clusters.map(c=>({type:"cluster",label:c.name,clusterId:c.id,sys:{}}));
   if(kind==="system")return env.systems.filter(s=>inScope(s,sc)&&platformOk(s,plat.value)).map(s=>({type:"system",label:s.hostname||s.serial,serial:s.serial,sys:s}));
   throw new Error("This tool can't be limited to a cluster. Use All.")}
  if(sc.scope==="site"){if(siteKey)return [{type:"site",label:sc.site.name,siteId:sc.site.id,sys:{}}];
   if(kind==="system")return env.systems.filter(s=>inScope(s,sc)&&platformOk(s,plat.value)).map(s=>({type:"system",label:s.hostname||s.serial,serial:s.serial,sys:s}));
   throw new Error("This tool can't be limited to a site. Use All.")}
  if(kind==="system")return env.systems.filter(s=>platformOk(s,plat.value)).map(s=>({type:"system",label:s.hostname||s.serial,serial:s.serial,sys:s,cid:s.customerId}));
  if(kind==="customer")return env.customers.map(c=>({type:"customer",label:(c.name||c.id||"(your customer)"),cid:c.id,sys:{}}));
  return [{type:"call",label:"(all)",sys:{}}]}
// Poll one target: add its IDs to the arguments, then follow cursor / offset / page paging
 // until the server says there are no more rows.
 async function one(t,base){const a=Object.assign({},base);const env=S.env||{customers:[]};
  const single=env.customers.length===1&&env.customers[0].id?env.customers[0].id:null;
  if(t.type==="system"){a[sysKey]=idv(t.serial,sysKey);if(sysId2&&t.sys.systemId)a[sysId2]=t.sys.systemId}
  if(t.clusterId&&clKey)a[clKey]=idv(t.clusterId,clKey);if(t.siteId&&siteKey)a[siteKey]=idv(t.siteId,siteKey);
  const cid=t.cid||single;if(custKey&&cid)a[custKey]=idv(cid,custKey);
  if(props.pageSize&&a.pageSize===undefined&&props.pageSize.maximum)a.pageSize=Math.min(props.pageSize.maximum,500);
  const pk=keys,cur=pk.find(k=>/^(cursor|after|next_?cursor|page_?token)$/i.test(k)),off=pk.find(k=>/^offset$/i.test(k)),pg=pk.find(k=>/^page$/i.test(k));
  const all=[];if(!st.args)st.args=a;
  for(let i=0;i<200;i++){const res=(await api("/api/call",{name:tool.name,arguments:a})).result;if(res.isError)throw new Error(resText(res).slice(0,300));
   const d=parseRes(res);if(!st.shape)st.shape=shape(d);const recs=records(d);all.push(...recs);
   const c=cur&&findCursor(d);if(c){a[cur]=c;continue}
   if(recs.length&&moreHint(d)){if(off){a[off]=(a[off]||0)+recs.length;continue}if(pg){a[pg]=(a[pg]||1)+1;continue}}break}
  return all}
// Rebuild the results table, export spec and Diagnostics from everything polled so far.
 function rebuild(){const rows=[],colset=new Set();
  const hosts=hostMap();
  st.results.forEach((r,i)=>{if(!r||r.error)return;const t=st.targets[i];for(const rec of r.recs){const f=flatten(rec,"",{});
   const sers=serialsOf(rec),ids=sers.length?{"Serial number":sers.join("\n"),Hostname:sers.map(n=>hosts.get(n)||"-").join("\n")}:{};
    const row=Object.assign({System:t.label,Platform:t.sys.platform||"",Model:t.sys.model||""},ids,f);
    Object.defineProperty(row,"__rec",{value:Object.assign({System:t.label,Platform:t.sys.platform||"",Model:t.sys.model||""},ids,rec)});rows.push(row);Object.keys(row).forEach(k=>colset.add(k))}});
  const first=["System","Platform","Model","Serial number","Hostname"].filter(k=>colset.has(k));st.cols=first.concat([...colset].filter(k=>!first.includes(k)));st.rows=rows;
  const exp=exporter(tool.name,()=>st.targets.map((t,i)=>{const r=st.results[i];return{label:t.label,type:t.type,status:r?(r.error?"failed":"ok"):"not run",rows:r&&r.recs?r.recs.length:0,msg:r&&r.error||""}}),
   n=>[["Tool",tool.name],["Generated",new Date().toISOString()],["Build",S.status.build],["Targets polled",st.targets.length],["Rows",n]],()=>st.cols);
  table(tbl,st.cols,rows,exp);
  const fails=st.results.map((r,i)=>r&&r.error?st.targets[i].label+": "+r.error:null).filter(Boolean);
  diag.textContent=JSON.stringify({tool:tool.name,argumentsSent:st.args,replyShape:st.shape,errors:fails.slice(0,50),failedCount:fails.length},null,2);
  if(fails.length&&!rows.length)msg.textContent="Every call failed. First error: "+fails[0]}
// Poll / Resume: a small worker pool (3 at a time) works through the targets. The server-side
 // pacer still limits real traffic. A failed target is recorded and the rest carry on.
 async function run(resume){msg.textContent="";let base;try{base=form.args()}catch(e){msg.textContent=e.message;return}
  if(!resume){try{await loadEnv();st.targets=makeTargets()}catch(e){msg.textContent=e.message;return}st.results=new Array(st.targets.length);st.args=null;st.shape=null}
  if(!st.targets.length){msg.textContent="Nothing to poll — nothing matched. Check the scope, or press Refresh.";return}
  st.running=true;st.cancel=false;bset();const queue=st.targets.map((t,i)=>i).filter(i=>!st.results[i]);let done=st.results.filter(Boolean).length;
  const upd=()=>{prog.textContent=done+" of "+st.targets.length+" "+unit();pbar.classList.add("on");pbar.firstChild.style.width=(100*done/st.targets.length)+"%"};upd();
  const worker=async()=>{while(queue.length&&!st.cancel){const i=queue.shift();try{st.results[i]={recs:await one(st.targets[i],base)}}catch(e){st.results[i]={error:e.message}}done++;upd();if(done%5===0)rebuild()}};
  await Promise.all([worker(),worker(),worker()]);st.running=false;rebuild();prog.textContent+=st.cancel?", cancelled":", done";setTimeout(()=>pbar.classList.remove("on"),1200);bset()}
 const bp=el("button",{class:"p",onclick:()=>run(false)},"Poll"),bc=el("button",{onclick:()=>{st.cancel=true}},"Cancel"),br=el("button",{onclick:()=>run(true)},"Resume");
 function bset(){bp.classList.toggle("busy",st.running);bp.disabled=st.running;bc.disabled=!st.running;br.disabled=st.running||!st.targets.length||st.results.filter(Boolean).length>=st.targets.length}
 bset();
tbl.append(emptyState("Nothing polled yet","Choose a scope, then select Poll."));
 return el("div",{class:"stack"},
  el("section",{class:"card pad"},scope.node,el("div",{class:"actions"},bp,bc,br,prog,pbar)),msg,
  el("section",{class:"card tcard"},tbl),describeTool(tool),
  el("details",{class:"fold card"},el("summary",{},"Advanced filters (all optional)"),el("div",{class:"fold-b"},form.grid,kind==="system"?el("div",{class:"scope",style:"margin-top:10px"},el("span",{class:"slabel"},"Platform"),plat):null)),
  el("details",{class:"fold card"},el("summary",{},"Diagnostics"),el("div",{class:"fold-b"},el("div",{class:"actions",style:"margin-top:0"},el("button",{onclick:()=>{navigator.clipboard.writeText(diag.textContent);toast("Diagnostics copied","ok")}},"Copy diagnostics")),diag)))}
// ---------- capacity tab
// Totals raw/usable/used/free (KiB in the reply, shown in TiB) by platform family. ONTAP is split
// into AFF / FAS / ASA from each system's model; any gap against the customer-level total is shown
// as 'ONTAP (not split)'. sumCap adds up fields by name, so adjust KM if the reply names differ.
const KM={raw:/^raw/i,usable:/^usable/i,used:/^used/i,free:/^(free|avail)/i};
function sumCap(o){const t={raw:0,usable:0,used:0,free:0};(function w(x){if(x&&typeof x==="object")for(const[k,v]of Object.entries(x)){
 if(typeof v==="number"){for(const m in KM)if(KM[m].test(k))t[m]+=v}else w(v)}})(o);return t}
function groups(d){const g={ontap:null,eseries:null,storagegrid:null};if(d&&typeof d==="object")for(const[k,v]of Object.entries(d)){const l=k.toLowerCase();
 if(l.includes("ontap"))g.ontap=sumCap(v);else if(l.includes("eseries")||l.includes("e-series"))g.eseries=sumCap(v);else if(l.includes("storagegrid"))g.storagegrid=sumCap(v)}return g}
const TIB=1024**3,tib=v=>Math.round(v/TIB*100)/100;
// Platform family from platform type, then model name (ASA before AFF before FAS).
function family(s){const p=(s.platform||"").toLowerCase().replace(/[^a-z]/g,"");if(p.includes("storagegrid"))return"StorageGRID";if(p.includes("eseries"))return"E-Series";
 const m=s.model||"";if(/ASA/i.test(m))return"ASA";if(/^AFF|^A\d{2,3}\b|^C\d{3}\b/i.test(m))return"AFF";if(/^FAS/i.test(m))return"FAS";return"ONTAP (not split)"}
// Four big totals plus a utilisation bar for the Capacity page.
function renderKpis(host,T){const row=(l,v)=>el("div",{},el("span",{},l),el("b",{},tib(v).toLocaleString(undefined,{maximumFractionDigits:1}),el("em",{},"TiB")));
 const pct=T.usable?Math.min(100,100*T.used/T.usable):0;
 host.replaceChildren(el("section",{class:"card"},el("div",{class:"ledger"},row("Raw",T.raw),row("Usable",T.usable),row("Used",T.used),row("Free",T.free)),
  el("div",{class:"util"},el("div",{class:"ub"},el("i",{style:"width:"+pct.toFixed(1)+"%"})),el("p",{},T.usable?pct.toFixed(1)+"% of usable capacity is used.":"No usable capacity reported."))))}
function capacityTab(){const root=el("div"),prog=el("span",{class:"muted small"}),fam=el("div"),per=el("div"),diag=el("pre"),msg=el("div",{class:"err"}),kpi=el("div",{class:"kpis"});let cancel=false;const scope=scopeWidget();
 const add=(a,b)=>{for(const k in a)a[k]+=(b?b[k]:0)};const zero=()=>({raw:0,usable:0,used:0,free:0});
 const go=el("button",{class:"p",onclick:async()=>{msg.textContent="";cancel=false;const tool=S.tools.find(t=>t.name==="capacity")||S.tools.find(t=>/capacity/i.test(t.name)&&!/forecast/i.test(t.name));
  if(!tool){msg.textContent="No capacity tool on this server.";return}await loadEnv();const env=S.env;if(!env||!env.systems.length){msg.textContent="My environment is empty.";return}
  let sc;try{sc=scope.get()}catch(e){msg.textContent=e.message;return}const systems=env.systems.filter(s=>inScope(s,sc));if(!systems.length){msg.textContent="No systems in that scope.";return}
  const props=(tool.inputSchema||{}).properties||{};const ck=Object.keys(props).find(k=>/^customer_?ids?$/i.test(k)),sk=Object.keys(props).find(k=>/serial/i.test(k)),sk2=Object.keys(props).find(k=>/^system_?id$/i.test(k));
  const iv=(v,k)=>(props[k]||{}).type==="array"?[v]:v;const errs=[];let shapeSeen=null,argsSeen=null;
  const call=async a=>{argsSeen=argsSeen||a;const r=(await api("/api/call",{name:tool.name,arguments:a})).result;if(r.isError)throw new Error(resText(r).slice(0,200));const d=parseRes(r);shapeSeen=shapeSeen||shape(d);return d};
  const tot={ontap:zero(),eseries:zero(),storagegrid:zero()};const jobs=[];
  if(sc.scope==="all")(ck?env.customers:[{id:null}]).forEach(c=>jobs.push({kind:"c",c}));systems.forEach(s=>jobs.push({kind:"s",s}));
  const N=jobs.length;let done=0;const sysRows=[];const fams={};["AFF","FAS","ASA","ONTAP (not split)","StorageGRID","E-Series"].forEach(f=>fams[f]=zero());const ontapSys=zero();
  const q=jobs.slice();const worker=async()=>{while(q.length&&!cancel){const j=q.shift();try{
   if(j.kind==="c"){const a={};if(ck&&j.c.id)a[ck]=iv(j.c.id,ck);const g=groups(await call(a));for(const k in tot)if(g[k])add(tot[k],g[k])}
   else{const a={};if(sk)a[sk]=iv(j.s.serial,sk);if(sk2&&j.s.systemId)a[sk2]=j.s.systemId;if(ck&&j.s.customerId)a[ck]=iv(j.s.customerId,ck);const g=groups(await call(a));
    const sum=zero();for(const k in g)if(g[k])add(sum,g[k]);const f=family(j.s);add(fams[f],sum);if(["AFF","FAS","ASA","ONTAP (not split)"].includes(f))add(ontapSys,sum);
    sysRows.push({System:j.s.hostname||j.s.serial,Platform:j.s.platform||"",Model:j.s.model||"",Family:f,"Raw TiB":tib(sum.raw),"Usable TiB":tib(sum.usable),"Used TiB":tib(sum.used),"Free TiB":tib(sum.free)})}
  }catch(e){errs.push((j.s?j.s.serial:"customer "+(j.c.id||""))+": "+e.message)}done++;prog.textContent=done+" of "+N+" calls"}};
  go.disabled=true;await Promise.all([worker(),worker(),worker()]);go.disabled=false;prog.textContent+=cancel?" — cancelled":" — done";
  const diff=zero();if(sc.scope==="all"){for(const k in diff)diff[k]=tot.ontap[k]-ontapSys[k];add(fams["ONTAP (not split)"],diff);
   if(tot.eseries.raw||tot.eseries.usable)fams["E-Series"]=Object.assign({},tot.eseries);if(tot.storagegrid.raw||tot.storagegrid.usable)fams["StorageGRID"]=Object.assign({},tot.storagegrid)}
  const frows=Object.entries(fams).map(([f,v])=>({Family:f,"Raw TiB":tib(v.raw),"Usable TiB":tib(v.usable),"Used TiB":tib(v.used),"Free TiB":tib(v.free)}));
  const T=zero();Object.values(fams).forEach(v=>add(T,v));frows.push({Family:"Total","Raw TiB":tib(T.raw),"Usable TiB":tib(T.usable),"Used TiB":tib(T.used),"Free TiB":tib(T.free)});renderKpis(kpi,T);
  const fc=["Family","Raw TiB","Usable TiB","Used TiB","Free TiB"],pc=["System","Platform","Model","Family","Raw TiB","Usable TiB","Used TiB","Free TiB"];
  const mk=(n,c,tg)=>exporter(n,()=>tg,rows=>[["Tool",tool.name],["Generated",new Date().toISOString()],["Scope",sc.scope],["Units","TiB (source values are KiB)"],["Rows",rows]],()=>c);
  const tg=systems.map(s=>({label:s.hostname||s.serial,type:"system",status:errs.some(e=>e.startsWith(s.serial))?"failed":"ok",rows:1}));
  table(fam,fc,frows,mk("capacity-by-family",fc,tg));table(per,pc,sysRows,mk("capacity-by-system",pc,tg));
  diag.textContent=JSON.stringify({argumentsSent:argsSeen,replyShape:shapeSeen,ontapNotSplitTiB:{raw:tib(diff.raw),usable:tib(diff.usable),used:tib(diff.used),free:tib(diff.free)},errors:errs.slice(0,50)},null,2)}},"Run capacity");
const cancelB=el("button",{onclick:()=>{cancel=true}},"Cancel");
 fam.append(emptyState("No results yet","Choose a scope, then select Run capacity."));per.append(emptyState("No results yet","Per-system capacity appears here after a run."));
 root.className="stack";
 root.append(el("section",{class:"card pad"},scope.node,el("div",{class:"actions"},go,cancelB,prog)),msg,kpi,
  el("section",{class:"card tcard"},el("h3",{class:"ch"},"By platform family"),fam),
  el("section",{class:"card tcard"},el("h3",{class:"ch"},"Per system"),per),
  el("p",{class:"note"},"ONTAP is split into AFF, FAS and ASA from each system's model. Any gap against the customer-level total appears as \u201cONTAP (not split)\u201d, and only when Scope is All systems.",helpLink("capacity","How capacity is split")),
  el("details",{class:"fold card"},el("summary",{},"Diagnostics"),el("div",{class:"fold-b"},el("div",{class:"actions",style:"margin-top:0"},el("button",{onclick:()=>{navigator.clipboard.writeText(diag.textContent);toast("Diagnostics copied","ok")}},"Copy diagnostics")),diag)));return root}
// ---------- autosupport tab
// Starts the server-side download job and polls its status every 1.5 s.
function asupTab(){const subj=el("input",{value:"WEEKLY_LOG"}),n=el("input",{value:"1"}),conc=el("input",{value:"2"}),msg=el("div",{class:"err"}),st=el("div",{class:"asup-st"}),files=el("div"),lines=el("pre");let timer=null;const scope=scopeWidget();
 const start=el("button",{class:"p",onclick:async()=>{msg.textContent="";try{const sc=scope.get();await loadEnv();
  await api("/api/asup/start",{subject:subj.value,newest:Number(n.value)||1,concurrency:Number(conc.value)||2,scope:sc.scope,siteId:sc.site&&sc.site.id,clusterIds:sc.clusters.map(c=>c.id)});poll()}catch(e){msg.textContent=e.message}}},"Start or resume");
 const cancel=el("button",{onclick:()=>api("/api/asup/cancel",{})},"Cancel");
 const chip=(t,k)=>el("span",{class:"chip "+(k||"")},t);
 async function poll(){clearTimeout(timer);try{const s=await api("/api/asup/status");const c=s.counts;
  st.replaceChildren(el("div",{class:"chips"},chip(s.running?"Running":"Idle",s.running?"ok":""),chip(c.nodes_done+" of "+c.nodes+" nodes"),chip(c.downloaded+" downloaded",c.downloaded?"ok":""),chip(c.skipped+" skipped"),chip(c.failed+" failed",c.failed?"bad":"")),
   el("p",{class:"hint",style:"margin-top:8px"},"Saving to "+s.dir+(s.logfile?". Log: "+s.logfile:""),helpLink("asup","How downloads work")));
  table(files,["node","file","status","bytes"],s.files);lines.textContent=s.lines.join("\n");if(s.running)timer=setTimeout(poll,1500)}catch(e){msg.textContent=e.message}}
 files.append(emptyState("No downloads yet","Choose a scope and select Start. Files already downloaded in full are skipped, so Start also resumes an interrupted run."));
 return Object.assign(el("div",{class:"stack"},
  el("section",{class:"card pad"},scope.node,el("div",{class:"grid",style:"margin-top:18px"},el("label",{},"Subject contains"),subj,el("label",{},"Newest per node"),n,el("label",{},"Downloads at once"),conc),el("div",{class:"actions"},start,cancel,helpLink("asup","How downloads work"))),
  msg,st,el("section",{class:"card tcard"},files),el("details",{class:"fold card"},el("summary",{},"Run log"),el("div",{class:"fold-b"},lines))),{poll})}
// ---------- settings / log
// Pacing and AutoSupport options, plus an optional GraphQL query for discovery.
function settingsTab(){const f={};const defs=[["Pacing","How fast the app calls Digital Advisor. On HTTP 429 or 5xx errors it waits longer, honours Retry-After, and retries up to 5 times.",[["delay","Delay between calls (seconds)","Minimum gap between requests."],["max_inflight","Calls in flight","How many requests may run at once."]]],
  ["AutoSupport downloads","",[["asup_concurrency","Downloads at once","How many files download in parallel."],["asup_delay","Delay between downloads (seconds)","Pause between starting downloads."]]],
  ["Discovery","Leave blank to list your systems automatically. To use your own read-only GraphQL query instead, paste it here.",[["discovery_query","GraphQL query",""]]]];
 const load=async()=>{const s=(await api("/api/settings")).settings;for(const k in f)f[k].value=s[k]};
 const cards=defs.map(([title,desc,fields])=>{const grid=el("div",{class:"grid"});
  for(const[k,l,h]of fields){f[k]=k==="discovery_query"?el("textarea"):el("input");grid.append(el("label",{},l),el("div",{},f[k],h?el("div",{class:"help"},h):null))}
  return el("section",{class:"card pad"},el("h3",{style:"font-size:16px;display:flex;align-items:center;gap:14px"},title,title==="Pacing"?helpLink("pacing","About pacing"):title==="Discovery"?helpLink("discovery","About discovery"):title==="AutoSupport downloads"?helpLink("asup","How downloads work"):null),desc?el("p",{class:"muted",style:"margin:4px 0 12px;max-width:70ch"},desc):null,grid)});
 const save=el("button",{class:"p",onclick:async()=>{const b={};for(const k in f)b[k]=f[k].value;try{await api("/api/settings",b);toast("Settings saved","ok");await load()}catch(e){toast(e.message,"bad")}}},"Save settings");
 return Object.assign(el("div",{class:"stack"},cards,el("div",{class:"actions",style:"margin-top:0"},save)),{load})}
// Live view of the server's call log (tokens already scrubbed). Retries show in amber, failures in red.
function logTab(){const v=el("div",{class:"logv"});let t=null;const load=async()=>{try{const l=(await api("/api/log")).log;v.replaceChildren(...(l.length?l:[{t:"",msg:"No calls yet."}]).map(x=>
  el("div",{},el("span",{class:"t"},x.t),el("span",{class:/retry|gave up/i.test(x.msg)?"w":/error|fail/i.test(x.msg)?"e":""},x.msg))))}catch(e){}
 if(S.tabs.log.panel.classList.contains("on"))t=setTimeout(load,2000)};return Object.assign(el("div",{},v),{load})}
// ---------- dynamic tabs
// One page per data tool the server reports (skipping tools that have their own page or live only
// under Tools), in a fixed order: Summary, Inventory, ONTAP clusters, Volumes, Risks, Cases,
// Capacity forecast, Upgrade advisor, Search, then any others.
let dynIds=[];
function buildDynamicTabs(){for(const id of dynIds){const t=S.tabs[id];if(t){t.panel.remove();delete S.tabs[id]}document.querySelectorAll('#nav button[data-id="'+id+'"]').forEach(b=>b.remove())}dynIds=[];
 if(S.renderTools)S.renderTools();
 const data=S.tools.filter(t=>!SKIP.includes(t.name.toLowerCase()));const rank=t=>{const i=ORDER.findIndex(k=>t.name.toLowerCase().includes(k));return i<0?99:i};
 data.sort((a,b)=>rank(a)-rank(b)||a.name.localeCompare(b.name));
 for(const t of data){const id="t_"+t.name;addTab(id,pretty(t.name),buildToolTab(t),null,{group:"data",icon:toolIcon(t.name),sub:blurbOf(t)});dynIds.push(id)}
 if(S.renderHome)S.renderHome()}
// Startup: build the fixed pages, auto-connect if a token is present, then add the tool pages.
(async function init(){
 addTab("conn","Connection",connectionTab(),null,{group:"conn",icon:"plug",sub:"Connect with a personal access token and check what the app can see."});
 addTab("capacity","Capacity",capacityTab(),null,{group:"ops",icon:"gauge",sub:"Raw, usable, used and free capacity by platform family."});
 const at=asupTab();addTab("asup","AutoSupport",at,at.poll,{group:"ops",icon:"download",sub:"Download recent AutoSupports for each node."});
 addTab("tools","Tools",toolsTab(),null,{group:"dev",icon:"code",sub:"Run any tool directly and see the raw reply."});
 const se=settingsTab();addTab("settings","Settings",se,se.load,{group:"dev",icon:"sliders",sub:"Pacing, AutoSupport and discovery options."});
 const lg=logTab();addTab("log","Log",lg,lg.load,{group:"dev",icon:"list",sub:"Every call the app makes, including retries."});
 // Start in the "Connecting" state and stay there until the automatic connect and the first
 // read of the environment have finished, then show the real result.
 busy("Connecting\u2026");
 try{await refreshStatus();if(S.status.hasToken&&S.status.hasUrl&&!S.status.connected){try{await api("/api/connect",{})}catch(e){}await refreshStatus()}
  if(S.status.connected){busy("Reading your systems\u2026");await loadTools();await loadEnv();S.scopes.forEach(w=>w.fill());buildDynamicTabs();}}
 finally{busy(null)}
 showTab("conn");
 setInterval(refreshStatus,5000)})();
</script></body></html>"""

if __name__ == "__main__":
    main()
