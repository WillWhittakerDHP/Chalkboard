# Cascade companion · CE-597

Step 67 installs the application separately from the web root. The directory is independent.
The default build contains an unavailable row and never requests talk. No other service grants
this website access. No client-side secret, provider key, tool dispatch or conversation archive.

## Pilot conditions

Use only after owner approval and security review of framing, sibling scripts and service workers,
host/network controls and real account terms. Check that DNS for talk.cascadelab.dev points directly
to the Cascade host. Use a separate GitHub OAuth app with homepage https://cascadelab.dev/ and callback
https://talk.cascadelab.dev/callback, no scopes. Pin the numeric GitHub user ID independently.
Use a restricted OpenAI project key, standard US dollar token pricing and standard data controls.
Verify current [pricing](https://developers.openai.com/api/docs/models/gpt-5.4-mini),
[retention](https://developers.openai.com/api/docs/guides/your-data) and account terms before granting.
The app reserves 4 US cents per request at $0.75 per million input and $4.50 per million output
(up to 32,000 UTF-8 bytes plus framing, 2,048 output tokens). It rounds up, counts cache as full input,
and retains the reservation for uncertain outcomes. No extras, automatic replay or streaming.
Use a short authorization window. A configuration change requires a restart.

Provision /etc/cascade-talk/talk.json directly through trusted administration, root:root 0600.
Never place contents in a message, issue, Git, logs or backups. Required values are owner_id
(integer), client_id, client_secret, api_key, approved_model (gpt-5.4-mini), until (UTC epoch
seconds) and limit_cents (integer cumulative cap, including prior ledger usage). Optional atlas
(boolean) permits explicit public lookups only. Preserve /var/lib/cascade-talk/usage.db across
restarts. Reconcile against provider billing before reauthorizing after any loss of the ledger.
Constrain outbound access to github.com, api.github.com, api.openai.com and if enabled
cascadelab.dev. No domain firewall is installed by the application.

Run step 67 with an approved deploy plan. Confirm every previous Caddy fragment remains enabled,
including Scheduler. Verify login cancellation, actual identity, sign-out, cross-tab expiry, phone
keyboard and assistive technology, rate controls and one owner-approved exchange before acceptance.
Review text quality and provider handling with Will. Model prose alone cannot certify an action.
To disable immediately stop cascade-talk, revoke provider access and withdraw the config. Rerun 67
to remove the talk fragment and return to the unavailable row. For full removal revert the scoped
change through landing and 67, then remove the disabled unit and installed application files.
Do not remove other apps or usage receipts.

## Qualification decisions

No general MCP grant is inherited. The Atlas option verifies one exact public name at the
current unmasked, complete published graph revision and view. Changed, missing or stale data
fails closed. No chains or dependency claims. All seven website projections stay off.

| Projection | Missing evidence for enablement |
|---|---|
| get_active_foundation | Dedicated site grant and public version-only result |
| landscape | Verified compact projection excluding nonpublic counts |
| development | Public name resolution with a bounded result |
| search_theorems | Current-only population and filtered response fields |
| search | Enforced public scope independent of gateway credentials |
| fetch | Session-bound selection from a prior permitted result |
| existing | Exact public identity without callers or file exposure |

Run python -m unittest from this directory. With Playwright and Chromium on PATH, run
python check_browser.py. Both use substitutes. Test the binary, Caddy route and mobile behavior
separately when provisioned. The invitation is editable in invitation.txt. Inventory entries
describe possibilities only. Detailed design and held comparative work remain in issues 48 and 43.
