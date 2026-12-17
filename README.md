# NetApp Customer MCP - Digital Advisor Console test interface

A single-file local web app that talks to the NetApp Digital Advisor MCP server
(you enter its address once). Standard-library Python only, nothing to install.

## Run

    python3 ntap_mcp_console_customer.py

It opens in your browser. On the Connection page, enter your MCP server address (saved on
this computer after the first time) and a Digital Advisor personal access token, then select
Connect. Tick "save token" only if you want it kept in a local file
(created with owner-only permissions). The token is never sent to the browser or logged.

Note:  NetApp MCP AIQ is still Beta.

## Options (environment variables)

- `AIQ_TOKEN` - token to use without typing it in
- `AIQ_MCP_URL` - MCP server address, instead of typing it on the Connection page
- `AIQ_PORT` - first port to try (default 8787)
- `AIQ_NO_BROWSER=1` - do not open a browser window

Each page has "?" help links next to explanatory text. They open a pop-up with fuller directions.
