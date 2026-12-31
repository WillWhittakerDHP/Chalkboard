"""A clean synthetic commission. Run through both public dispatchers, including their middleware."""
import json
from unittest.mock import AsyncMock, patch
from types import SimpleNamespace

from synthetic_lab import A, C, call, ok, origin, root, run

GD = A.GD
CID = "B9-A02"
LEAD = {"commission": CID, "participant_id": "lead"}


async def ask(tool="guide", rest=False, **args):
    if rest:
        done, body = await call(tool, args, rest=True)
        assert done, (tool, body)
        return json.loads(body)["result"]
    res = await A.mcp.call_tool(tool, args)
    assert not res.is_error, res
    return res.structured_content or json.loads(res.content[0].text)


def files():
    return {p.relative_to(root): p.read_bytes() for p in root.rglob("*")
            if p.is_file() and not p.is_relative_to(A.U.USAGE)}


async def main():
    for rest in (False, True):
        with patch.object(GD, "assignment", side_effect=AssertionError):
            before_visit = files()
            q = "Can we mask rival theoretic dependencies? distinctQuestionToken"
            answer = await ask(rest=rest, section="ask", need=q)
            ok("Never borrow an identity" in answer["limits"], "Visitor identity boundary")
            ok(answer["state"] == "orientation" and "distinctQuestionToken" not in json.dumps(answer)
               and [r["source"] for r in answer["topics"]] == ["GUIDANCE/INDEPENDENCE.md"],
               "Visitor gets public independence guidance without question echo")
            other = await ask(rest=rest, section="ask", need="Consolidate equivalent definitions")
            ok([r["source"] for r in other["topics"]] == ["GUIDANCE/RECONCILE.md"],
               "Consolidation has its own route")
            ok((await ask(rest=rest, section="ask"))["topics"] == [] and files() == before_visit,
               "Visitor menu leaves non-usage files unchanged")
            for args in ({"section": "ask", "role": "lead"}, {"section": "ask", **LEAD},
                         {"section": "ask", "commission": CID}, {"section": "ask", "need": "x"*2049},
                         {"section": "ask", "participant_id": "lead"}):
                ok((await ask(rest=rest, **args))["state"] == "unavailable",
                   "No implicit visitor fallback or mixed assignment")
    for missing in ({"section": "map:instructions"}, {"participant_id": "lead"}, {}):
        ok(not (await call("guide", missing))[0], "Missing identity outside visitor section refused")
    await ask("commission_open", rest=True, commission=CID, text="# Synthetic")
    actor = await ask("participant_issue", rest=True, commission=CID, role="architect", request_id="issue-123456")
    who = dict(LEAD, participant_id=actor["participant_id"])
    retry = await ask("participant_issue", rest=True, commission=CID, role="architect", request_id="issue-123456")
    ok(retry["participant_id"] == who["participant_id"], "A9 retry with same request_id identifies same reader")
    d = A.ED.home() / "current"
    d.mkdir(parents=True, exist_ok=True)
    def publish(char):
        (d / "EDITION.json").write_text(json.dumps({"schema": A.ED.SCHEMA, "revision": char * 40, "foundation_build": "fixture"}))
    publish("a")
    opening = A.LE._file(CID, who["participant_id"])
    before = files()
    word = "uniquePreviewMarker"
    for rest in (False, True):
        face = "REST" if rest else "MCP"
        with patch.object(A.LE, "with_first_call", side_effect=AssertionError), patch.object(A.Q, "absorb", side_effect=AssertionError):
            diff = await ask("compared", rest=rest, a={"rule": word}, b={"rule": "fixed"}, **who)
            ok(not diff["comparable"] and diff["differ"][0]["field"] == "rule", f"{face} receipt comparison skips delivery")
            result = await ask(rest=rest, need="same thing under different names", object="T.main", **who)
            ok(result["options"] and result["options"][0]["do"]["tool"] == "existing"
               and result["options"][0]["do"]["arguments"]["name"] == "T.main", f"{face} A1 specific call", result)
            result = await ask(rest=rest, need="is this already here", **who)
            ok(result["options"] and result["options"][0].get("supply") == ["name"], f"{face} A1 asks for name", result)
            result = await ask(rest=rest, need=word, **who)
            ok(result["state"] == "no match" and "lab_status" in result["next"], f"{face} A1 abstain", result)
            recovery = await ask(rest=rest, section="recovery", **who)
            for need in ("Recover a receipt", "Lost my check receipt!", "receipt recovery", "missing receipts"):
                found = await ask(rest=rest, need=need, **who)
                ok(found == recovery and found["id"] == "recovery" and not found["options"]
                   and "check_id" in found["text"] and "last_recorded_reading" in found["text"],
                   f"{face} recover without a new job or a write")
            result = await ask(rest=rest, **who)
            ok(result.get("id") == "role:architect" and result["text"] and result["mandatory"], f"{face} specialist", result)
        ok(before == files() and json.loads(opening.read_text())["first"], f"{face} A6 no preview effect beyond usage")
        await call("guide", {**who, word: word}, rest=rest)
        ok(not any(word in p.read_text() for p in A.U.USAGE.glob("*.jsonl")), f"{face} A24 no question or invalid key persisted")
    for key in GD.procedures.catalog():
        if key.startswith("role:"):
            reply = await ask(**LEAD, role=key[5:])
            ok(reply.get("id") == key and reply.get("mandatory"), f"complete {key}", reply)
    ok((await ask(**who, role="banker"))["state"] == "unavailable", "role filter cannot extend a remit")
    for at in (dict(LEAD, participant_id="nobody"), dict(LEAD, commission="CE-91")):
        ok((await ask(**at)) == {"state": "unavailable", "safeguards": GD.LOCKED}, "A13 unknown identity gets fixed text")
    ok(not (await call("guide", {"commission": CID, "need": word}))[0], "A13 omitted identity refused")
    with patch.object(A.R, "member", side_effect=A.R.Unavailable("offline")):
        ok((await ask(**who))["state"] == "unavailable", "A13 registry unavailable")
    for name in ("review_declaration", "participant_issue", "workspace_publish", "opening_leads"):
        out = await ask(**LEAD, capability=name)
        ok(not out["options"] and "not enforced" in out["safeguards"], "A13 no sensitive recommendation " + name)
    params = (await ask(**LEAD, capability="get_active_foundation"))["options"][0]["parameters"]
    ok("changes" in params and not (await call("get_active_foundation", {"spurious": True}))[0], "A2 typed and generic arguments")
    known = await ask(**LEAD, capability="lean_verify")
    ok(known["options"][0]["cost"] == "heavy", "direct lookup by name")
    for need, tool in (("compare two receipts", "compared"), ("recover a draw by request id", "retrieve_draw")):
        result = await ask(**LEAD, need=need)
        ok(result["options"] and result["options"][0].get("template", {}).get("tool") == tool,
           "Distinct receipt and draw operations stay reachable", result)
    for args in (dict(capability="recover a receipt"), dict(need="recover a database"),
                 dict(need="a receipt"), dict(need="lost property")):
        ok((await ask(**LEAD, **args)).get("id") != "recovery", "No implied recovery from partial cues")
    ok((await ask(**LEAD, need="Recover a receipt", previous="old"))["state"] == "changed",
       "Check brief before recovery")
    rows = GD.register()
    for n in ("get_active_foundation", "lab_status", "inspect_definition", "trace_dependencies"):
        rows[n]["occasion"] = ["tiedfixture"]
    with patch.object(GD, "register", return_value=rows):
        page = await ask(**LEAD, need="tiedfixture")
        last = await ask(**LEAD, need="tiedfixture", more=page["more"])
        ok(len(page["options"]) == 3 and len(last["options"]) == 1 and not last["not_shown"], "decisive fourth reachable")
        publish("b")
        ok((await ask(**LEAD, need="tiedfixture", more=page["more"]))["state"] == "restart", "edition drift")
    ok((await ask(**LEAD, previous="old"))["state"] == "changed", "A8 stale brief")
    tool = A.mcp._tool_manager.get_tool("lab_status")
    old = A.tool_list(A.mcp, "test")
    with patch.object(tool, "description", "changed contract"):
        now = A.tool_list(A.mcp, "test")
        ok(old["tools_digest"] == now["tools_digest"] and old["contract_digest"] != now["contract_digest"], "A17 semantics drift")
    stale = GD.startup()["text"]
    ok("my_tools" in stale and "commission_status" in stale, "A17 status gives usable recovery without guide")
    # The synthetic statement-only reading is the only state in which even status must hide the edition.
    with patch.object(A.RV, "state", return_value={"declaration": "T.main"}):
        for rest in (False, True):
            reply = await ask("status" if rest else "lab_status", rest=rest, **who)
            ok(reply == {"safeguards": GD.LOCKED}, "A5 A7 locked status has no optional field", reply)
            done, answer = await call("guide", {**who, "need": word}, rest=rest)
            ok(not done and "first reading" in answer and "options" not in answer, "locked preview refused", answer)
            done, answer = await call("compared", {**who, "a": {"rule": word}, "b": {}}, rest=rest)
            ok(not done and "first reading" in answer and word not in answer, "A5 locked comparison refused", answer)
    ok(json.loads(opening.read_text())["first"], "A6 locked path leaves next delivery intact")
    with patch.object(A.LE, "_rows", return_value=[("family", 7, "id1", "synthetic item", [], [])]):
        done, reply = await call("commission_status", who)
        ok(done and "synthetic item" in reply and json.loads(opening.read_text())["told"] == ["id1"],
           "A6 next eligible MCP call still delivers exactly that lead", reply)
    actor = await ask("participant_issue", rest=True, commission=CID, role="architect", independent=True)
    protected = dict(LEAD, participant_id=actor["participant_id"])
    result = await ask(**protected, need="division")
    ok(not result["options"] and "division" not in result, "A21 no unsolicited recruitment")
    await ask("commission_amend", rest=True, commission=CID, participant_id="owner", text="# Changed qualifier")
    changed = await ask(**LEAD, previous=known["brief_digest"])
    ok(changed["state"] == "changed" and changed["brief_digest"] != known["brief_digest"],
       "A8 a real amendment invalidates a continuation")

    for agent in [LEAD, protected, who]:
        resp = await ask(**agent, section="division")
        ok("division" not in resp and "optional" not in resp, "A21 no division for research or a protected participant")
    eng = {"commission": "CE-92", "participant_id": "lead"}
    await ask("commission_open", rest=True, commission=eng["commission"], text="# Editable example")
    people = {}
    ok((await ask(**LEAD, phase="E"))["state"] == "unavailable", "No phase escalation")
    for role in GD.procedures.ROLES:
        actor = await ask("participant_issue", rest=True, commission=eng["commission"], role=role)
        own = dict(eng, participant_id=actor["participant_id"])
        people[role] = own
        direct = await ask(**own, section="recovery")
        ok(direct["id"] == "recovery" and direct == await ask(**own, need="Recover a receipt"),
           f"{role} can recover within its own assignment")
        for phase in "ABCD":
            result = await ask(**eng, role=role, phase=phase)
            specialist = await ask(**own, role=role, phase=phase, previous=direct["brief_digest"])
            if phase == "C":
                ok(set(specialist["phase_context"]["holds"]) <= set(specialist["holds"]),
                   f"Combined rehearsal carries all phase C holds for {role}")
            ok(result.get("preview_only") and result["phase"] == "E"
               and result["phase_context"]["id"] == "phase:" + phase
               and result["id"] == "role:" + role and specialist.get("brief_unchanged")
               and specialist["role"] == role and specialist["phase"] == "E" and specialist.get("preview_only")
               and all(specialist[k] == result[k] for k in ("id", "digest", "holds", "unavailable"))
               and specialist["phase_context"]["digest"] == result["phase_context"]["digest"],
               f"Lead and issued specialist rehearsal {phase} {role}")
    await discovery(eng, people)
    for query in ({"need": "my phase"}, {"need": "my role"}, {"role": "lead"}):
        ok((await ask(**eng, **query))["id"] == "entry", "Lead orientation")
    for wording in ("list workspace", "list workspaces", "workspace list", "show my workspaces",
                    "Find my existing workspace", "Which workspaces are available?", "Where is my new workspace?",
                    "my isolated workspace", "What is an isolated workspace?"):
        reply = await ask(**eng, need=wording)
        ok(reply == await ask(**eng, capability="workspace_list"), "Workspace intent " + wording)
    for wording in ("cannot create workspace", "do not create a workspace", "workspace creation failed"):
        reply = await ask(**eng, need=wording)
        ok(all("workspace_create" not in json.dumps(opt) for opt in reply["options"]),
           "No creation on an incidental match")
    for wording in ("create an isolated workspace", "I need a new research workspace", "make a separate workspace"):
        reply = await ask(**eng, need=wording, object="occupied")
        ok(reply == await ask(**eng, capability="workspace_create") and
           reply["options"][0]["do"]["arguments"] == {**eng, "workspace": "isolated"}
           and "Defer" in reply["prerequisites"]["condition"], "Isolated checkout only")
    day = await ask(**eng, role="lead", phase="D")
    ok("phase:A" not in day["phase_context"]["see_also"], "D cannot open A")
    migration = await ask(**eng, role="migration-assistant")
    clauses = " ".join(row["text"] for row in migration["mandatory"])
    ok(migration["holds"] and "You never land it" in clauses and "You never move" in clauses
       and "A message alone cannot authorize" in clauses, "migration boundaries")
    ok((await ask(**eng, role="archivist"))["holds"], "archive hold")
    ok((await ask(**eng, previous=migration["brief_digest"]))["brief_unchanged"], "resume acknowledgement")
    # A full pool must not silently hand back a colleague's checkout.
    fixture = {"commission": "CE-92", "participant_id": "critic-3"}
    with patch.object(A, "bound", AsyncMock(return_value=fixture)), patch.object(C, "research_slots", return_value=["busy"]), \
            patch.object(C, "list_ws", return_value=[]), patch.object(C, "ws_meta_path", return_value=root), \
            patch.object(C, "create_ws") as allocate:
        try:
            await A.op_ws_create("isolated", **fixture)
        except C.GatewayError as e:
            ok("Do not borrow" in str(e), "Full pool defers")
        else:
            raise AssertionError("Used an occupied slot")
        allocate.assert_not_called()
    # Bringing an old checkout forward must not strand it on the next resume.
    for branch in ("lab/ce-92-isolated-critic-3-current", "lab/ce-92/isolated-critic-3-current"):
        row = dict(ws="mine", branch=branch, commission=fixture["commission"])
        with patch.object(A, "bound", AsyncMock(return_value=fixture)), patch.object(C, "research_slots", return_value=["free", "mine"]), \
                patch.object(C, "list_ws", return_value=[row]), patch.object(C, "get_ws", return_value={"created_by_participant": "critic-3"}), \
                patch.object(C, "stamp_currency"), patch.object(C, "create_ws") as allocate:
            await A.op_ws_create("isolated", **fixture)
            ok(allocate.call_args.args[1] == "mine" and allocate.call_args.kwargs["branch"] == branch,
               "Resume the brought-forward checkout even if a slot is free")
    before = files()
    for rest in [False, True]:
        draft = await ask(**eng, section="division", rest=rest)
        part = draft["division"]
        ok(part["choices"] == ["change the question", "propose your own", "stay solo"]
           and part["brief_digest"] == draft["brief_digest"] and "independence" in part
           and files() == before, "A19 editable draft with no launch or tracking")
        ok("zero attempts" in part["host"] and "do not duplicate" in part["resume"]
           and "open" in part["return"], "A9 A20 unresolved or duplicate handoff")
        stale = await ask(**eng, section="division", previous="changed", rest=rest)
        ok(stale["state"] == "changed" and "division" not in stale, "a stale brief gets no assignment")
    current = await ask("commission_status", **eng)
    sent = "#" * 60001 + " Final restriction forbids publication"
    accepted, _ = await call("commission_amend", dict(commission=eng["commission"], participant_id="owner", text=sent), rest=True)
    ok(not accepted and (await ask("commission_status", **eng))["brief"] == current["brief"],
       "A14 oversized amendment refused whole without losing the current restriction")
    contact = await ask(**LEAD, section="collaboration")
    ok("live Claude Code session" in contact["text"] and "Never send a test ping" in contact["text"],
       "A25 scope and no test ping stay together")

    def description(name):
        return A.mcp._tool_manager.get_tool(name).description
    ok("`head`" in description("workspace_status") and "last_known_upstream" in description("workspace_status"),
       "current and cached fields named")
    with patch.object(A.I, "_archive") as get_archive, \
            patch.object(A.I, "_source_for", return_value="sid"), patch.object(A.I, "sources_registry", return_value=({}, {})):
        get_archive.return_value.__enter__.return_value.read.return_value = b"1\n2\n3"
        token = C.ENGINEERING.set(False)
        try:
            direct = A.I.source_read("LEAN/Cascade/Ink.lean", start_line=2, end_line=3)
            refused = False
            try:
                A.I.source_read("Cascade/Ink.lean")
            except C.NotFound:
                refused = True
            ok(refused and direct["text"] == "2\n3" and "LEAN/" in description("source_read"),
               "adopted archive path, inclusive window and unprefixed counterexample")
        finally:
            C.ENGINEERING.reset(token)
    session = SimpleNamespace(tools=None)
    async def warm(name, arguments):
        session.tools = [{"name": "sample", "inputSchema": {"properties": {"field": {}}}}]
    session.call = AsyncMock(side_effect=warm)
    with patch.object(C.BEAM, "get", return_value=session):
        cold = await A.op_beam_tools("fixture")
        repeated = await A.op_beam_tools("fixture")
        session.call.assert_awaited_once_with("beam_version", {})
        ok(cold == repeated and cold["tools"][0]["arguments"] == ["field"] and "cold" in description("beam_tools"),
           "Beam on cold and warm connections")


    await isolated_pool(eng, people)


async def isolated_pool(lead, people):
    """A local Git origin, twelve occupied names and independent participants."""
    origin()
    C.git("mirror", "update-ref", "refs/heads/main", "refs/heads/main", bare_dir=C.MIRROR)
    pool = C.research_slots()
    assert len(pool) == 18
    for name in pool[:12]:
        C.atomic_json(C.ws_meta_path(name), dict(ws=name, commission="CE-93", branch="lab/other", build_id="local"))
    kept = {p: p.read_bytes() for p in (C.ws_meta_path(n) for n in pool[:12])}
    # A partial checkout must not mask a later free slot.
    with patch.object(C, "ws_gitdir", return_value=root):
        ok(not C.unused_slot(pool[12]), "Skip unfinished Git stores")
    with patch.object(C, "RESEARCH_SLOTS", 12):
        accepted, why = await call("workspace_create", dict(lead, workspace="isolated"))
        ok(not accepted and "Do not borrow" in why, "An explicit smaller pool stays bounded")
    with patch.object(C, "hand_on", side_effect=AssertionError):
        users = [people[role] for role in ("formalizer", "critic", "architect", "lexicographer", "banker")]
        extra = await ask("participant_issue", commission=lead["commission"], role="formalizer", rest=True)
        users.append(dict(lead, participant_id=extra["participant_id"]))
        allocated = [await ask("workspace_create", **user, workspace="isolated") for user in users]
        ok([w["ws"] for w in allocated] == pool[12:] and len({w["branch"] for w in allocated}) == len(users)
           and all(w["created_by_participant"] == u["participant_id"] for w, u in zip(allocated, users)),
           "Six real synthetic checkouts have unique branches and owners")
        accepted, why = await call("workspace_create", dict(lead, workspace="isolated"))
        ok(not accepted and "Do not borrow" in why, "Full enlarged pool defers a seventh participant")
        resumed = await ask("workspace_create", **users[0], workspace="isolated")
        ok(resumed["reused"] and resumed["ws"] == allocated[0]["ws"] and
           all(p.read_bytes() == data for p, data in kept.items()), "Resume in a full pool preserves earlier work")


async def discovery(lead, people):
    """Use public questions first, then check named routes and role limits separately."""
    before = files()
    for rest in (False, True):
        async def query(need, who=lead, **kwargs):
            return await ask(rest=rest, need=need, **who, **kwargs)

        for need, route in (("get a checkout of my own that no one else is using", "workspace_create"),
                            ("rename a declaration", "migrate"), ("draw independent cases", "bank_draw"),
                            ("independent proof check", "lean_verify")):
            response = await query(need)
            named = await ask(rest=rest, capability=route, **lead)
            ok(response == named and response["state"] in ("conditional", "preview"),
               "Ordinary request reaches " + route, response["state"])
        for need in ("write a lesson", "prepare a lesson"):
            answer = await query(need, people["teacher"])
            ok(answer.get("id") == "role:teacher" and "lessons" in str(answer["unavailable"]),
               "Teacher invitation and missing lessons scope", answer["state"])
        uses = await query("which declarations use a theorem", people["architect"], object="T.main")
        ok(any(o.get("do", {}).get("tool") == "trace_dependencies" and
               o["do"]["arguments"].get("direction") == "used_by" for o in uses["options"]),
           "Find users, not dependencies of the theorem")
        forward = await query("which declarations does the theorem use?", people["architect"], object="T.main")
        ok("used_by" not in str([o.get("do", {}).get("arguments") for o in forward["options"]]),
           "The converse question must not reverse the dependency direction")
        for need, role, tool in (("an independent proof check", "formalizer", "lean_verify"),
                                 ("seal a claim", "banker", "bank_seal"),
                                 ("read lesson feedback", "teacher", "lesson_feedback")):
            answer = await query(need, people[role])
            named = await ask(rest=rest, capability=tool, **people[role])
            ok(answer == named and answer["state"] == "unavailable" and tool in str(answer.get("unavailable"))
               and not answer["options"], "Explain missing authority without a call: " + tool, answer["state"])
        for need in ("do not get a new checkout", "my checkout is in use", "get my checkout back",
                     "a new checkout failed", "someone else's checkout", "buy a checkout"):
            answer = await query(need)
            ok("workspace_create" not in str(answer["options"]), "No allocation for " + need)
        for tool in ("bank_seal", "lesson_feedback", "lean_verify"):
            hidden = await ask(rest=rest, **people["librarian"], capability=tool)
            ok(hidden["state"] == "no match" and tool not in str(hidden), "No unrelated role disclosure " + tool)
        token = A.PRINCIPAL.set(C.Principal("t1", "oauth:Claude", [*A.me().scopes, "lessons"]))
        try:
            teacher = await ask(rest=rest, role="teacher", **people["teacher"])
            feedback = await query("read lesson feedback", people["teacher"])
            ok("lacks the lessons" not in str(teacher["unavailable"]) and feedback["state"] == "preview"
               and feedback["prerequisites"]["section"] == "conditions", "Authorized feedback keeps the audience gate")
        finally:
            A.PRINCIPAL.reset(token)
    ok(files() == before, "Discovery leaves fixtures unchanged")


run(main)
