"""Disposable real gateway and registry. No model hosts, remote references or live stores."""
import json
import os
from types import SimpleNamespace
from unittest.mock import patch

from synthetic_lab import A, ME, RS, call, ok, run

CID = "CE-88"
THREAD = "https://chatgpt.com/c/fixture-7"
NEXT = "https://claude.ai/code/session_fixture2"


async def tool(name, **fields):
    accepted, body = await call(name, fields, rest=True)
    assert accepted, body
    return json.loads(body)["result"]


async def refused(fields, label):
    for rest in (True, False):
        accepted, body = await call("work_update", fields, rest=rest)
        ok(not accepted and THREAD not in body and NEXT not in body and fields["assignment"] not in body,
           f"{label} ({'REST' if rest else 'MCP'})", body)


async def main():
    os.environ.update(CASCADE_WORK_REPORTING="1", CASCADE_WORK_REGISTRATION="1")
    ME.connection = "shared"
    meta = {"cascadelab.dev/work": {"provider": "ChatGPT", "thread_url": THREAD}}
    ctx = SimpleNamespace(request_context=SimpleNamespace(meta=meta))
    args = dict(commission=CID, title="Fixture", text="# Fixture", request_id="open-fixture")
    answer = await A.mcp.call_tool("commission_open", args, context=ctx)
    lead = dict(commission=CID, participant_id="lead", **(answer.structured_content or json.loads(answer.content[0].text))["work"])
    ok(lead["expected_revision"] == 1, "opening returns revision after host registration")
    get = dict(lead, event="context")
    snapshot = await tool("work_update", **get)
    sid, = snapshot["sessions"]
    ok(snapshot["sessions"][sid]["url"] == THREAD and snapshot["expected_revision"] == 1,
       "MCP startup consumed only explicit original thread metadata")
    ok("work" not in await tool("commission_open", **args), "replay never returns an assignment handle")
    actor = await tool("participant_issue", commission=CID, role="critic", work_assignment=lead["assignment"])
    who = dict(commission=CID, participant_id=actor["participant_id"], **actor["work"])
    register = dict(who, event="register", request_id="critic-register", provider="Claude",
                    thread_url="https://claude.ai/chat/fixture")
    receipt = await tool("work_update", **register)
    ok(receipt == await tool("work_update", **register), "retry returns the same receipt")
    await refused(dict(register, provider="Codex"), "changed payload")
    await refused(dict(register, participant_id="lead"), "same OAuth family, different assignment")
    await refused(dict(register, opening_id="old"), "wrong opening")
    await refused(dict(register, request_id="critic-second"), "stale revision")
    ME.connection = "other"
    await refused(register, "wrong caller on replay")
    ME.connection = "shared"
    with patch.object(RS, "open_reading", return_value={"id": "lock"}):
        await refused(register, "reading lock on replay")
    transfer = dict(lead, expected_revision=1, request_id="register-next", event="register",
                    provider="Claude Code", thread_url=NEXT, predecessor=sid)
    for bad in ("https://claude.ai.evil.test/code/session_fixture2", "https://name@claude.ai/code/session_u",
                "https://claude.ai/share/session_id", "http://claude.ai/code/session_id", NEXT+"?token=abc",
                NEXT+"#auth", "local-id", "javascript:alert(1)"):
        await refused(dict(transfer, thread_url=bad), "invalid destination")
    changed = await tool("work_update", **transfer)
    await refused(dict(transfer, request_id="retry-late"), "late handoff")
    await refused(dict(transfer, expected_revision=2, request_id="late-handoff", thread_url=NEXT+"3"),
                  "replacing an already historical thread")
    meta["cascadelab.dev/work"].update(lead)
    await A.WK.checkpoint(ME, "commission_status", lead, None, ctx)
    sessions = (await tool("work_update", **get))["sessions"]
    reviewer = await tool("work_update", **who, event="context")
    ok(len(sessions) == 2 and not sessions[sid]["current"] and sessions[changed["session"]]["current"]
       and reviewer["sessions"][receipt["session"]]["current"], "old reconnect cannot displace successor or reviewer")
    await tool("work_update", **dict(lead, event="revoke", expected_revision=2, predecessor=sid,
                                     request_id="revoke-old"))
    ok(THREAD not in (RS.WORK / (CID + ".json")).read_text(), "revocation removes the address")
    check = dict(lead, event="blocked", expected_revision=3, request_id="report-fixture",
                 summary="The collector needs additional tests before independent review can start.",
                 open_issue="See https://example.test/#42")
    await refused(dict(check, summary="A temporary question needs investigation."), "temporary question")
    await tool("work_update", **check)
    export = RS.work_export({})
    ok(sum("assigned-critic" in x["id"] for x in export["events"]) == 1,
       "an observable assignment produces one checkpoint without a host report")
    item, = export["items"]
    ok(item["blocked"] and item["checkpoint"] == check["summary"] and not item["next"]
       and item["id"] == lead["work_id"], "public facts, no citation clutter")
    ok(all(x not in json.dumps(export) + ''.join(p.read_text() for p in A.U.USAGE.glob("*.jsonl"))
           for x in (THREAD, NEXT, lead["assignment"], who["assignment"], register["thread_url"])),
       "no session addresses or handles in public data or usage")
    blind = await tool("participant_issue", commission=CID, role="critic", purpose="blind comparison",
                       work_assignment=lead["assignment"])
    ok("work" not in blind and check["summary"] not in json.dumps(RS.work_export({})),
       "blind dispatch withholds handles and past reports")
    os.environ["CASCADE_WORK_REGISTRATION"] = "0"
    await refused(register, "registration disabled")
    await tool("commission_stop", commission=CID)
    await refused(check, "stopped, even for receipt replay")
    with patch.object(A.R, "COMMISSIONING", {ME.name}):
        again = await tool("commission_close", commission=CID, reopen=True)
    await refused(check, "reopened, previous assignment")
    first = RS.work_export({})
    ok(again["work"]["work_id"] != lead["work_id"] and len(first["items"]) == 2
       and len({e["id"] for e in first["events"]}) == len(first["events"]), "distinct successive openings")
    ok(all(not RS._work_line(line) for line in ("", "a\nb", "See issue #32 and retry.", "many " * 50)),
       "missing, multiline, citation and verbose summaries rejected")


run(main)
