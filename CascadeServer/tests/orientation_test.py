"""Mathematical orientation and the review of declarations through the gateway.
    python3 CascadeServer/tests/orientation_test.py
Without a server: views and facts are built from a few rows by CascadeMemory/consolidation/views.py, the commissions
are a throwaway instance of the real service, and calls go through the gateway's own dispatch, so what a reader with
an open first reading is refused is what the server refuses.
"""
import asyncio
import hashlib
import importlib.util
import json
import os
import shutil
import sys
import tempfile
import threading
import time
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
T = Path(tempfile.mkdtemp(prefix="orientation-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "state/gateway"), CASCADE_REPO_SNAPSHOT=str(REPO),
                  CASCADE_CORPUS_DIR=str(T / "corpus"), CASCADE_RESEARCH_ROOT=str(T / "r"), CASCADE_COMMISSIONS_ROOT=str(T / "c"),
                  CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_VERSIONS_JSON=str(vj))
(T / "r").mkdir()
(T / "state/gateway").mkdir(parents=True)
sys.path[:0] = [str(HERE.parent / "gateway"), str(REPO / "CascadeMemory/consolidation")]
from cascade_gateway import (app as A, consolidation as CO, core as C, edition as ED, facts as F, inspect as I, open_premises as OP,  # noqa: E402
                             orientation as OR, research as R, reviews as RV, words as W)
import graph as G  # noqa: E402
import refresh  # noqa: E402
import views  # noqa: E402

passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:600]}]" if not cond and extra != "" else ""))


def row(name, kind="theorem", refs=(), proof=(), closure="a", gloss="b", **kw):
    area = name.split(".")[1]
    return {"name": name, "kind": kind, "module": f"CascadeMemory.{area}.Basic", "file": f"CascadeMemory/{area}/Basic.lean",
            "line": 1, "tier": "research", "refs": {"statement": list(refs), "proof": list(proof)}, "size": [3, 9],
            "established": "proved" if kind == "theorem" else "-", "sig": f"{name} : Stated", "binders": [], "outside": [],
            "digests": {"statement": hashlib.md5(name.encode()).hexdigest(), "closure": closure * 32, "gloss": gloss * 32}, **kw}


def lead(kind, text, names, key, score=1.0, area="Pan"):
    return {"kind": kind, "names": names, "files": [f"CascadeMemory/{area}/Basic.lean"], "text": text, "score": score, "key": key}


LEADS = [lead("import", "Pan imports Stove", [], "i1"), lead("family", "pot = kettle", ["Cascade.Pan.Pot"], "f1"),
         lead("names", "pot, kettle", ["Cascade.Pan.Pot"], "n1"), lead("family", "heats = warms", ["Cascade.Stove.heats"], "f2", area="Stove")]


def publish_graph(d, rows, more=(), whole=True, facts=True):
    """The edition's `graph/` as graph.py writes one from a dump: these rows' written references, and `more`, the compiled
    ones the rows do not carry, as (who refers, to what, bits)."""
    uses = {r["name"]: {**{x: 4 for x in r["refs"]["proof"]}, **{x: 2 if r["kind"] == "definition" else 1 for x in r["refs"]["statement"]}} for r in rows}
    for a, b, bits in more:
        uses[a][b] = uses[a].get(b, 0) | bits
    about = {"population": {"units_read": 2, "units_left_out": {} if whole else {"CascadeMemory/Lid/Basic.lean": "not compiled"}},
             "layers": {"exact": True, "read_from": "dump", "limits": []}, "complete": whole,
             "why_incomplete": [] if whole else ["1 units were not read, and their references are unknown"],
             "inputs": {"facts.jsonl": hashlib.sha256((d / "facts/facts.jsonl").read_bytes()).hexdigest() if facts else "0" * 64}}
    G.write(d / "graph", G.compose([{"name": r["name"], "kind": r["kind"], "module": r["module"], "file": r["file"], "standing": None,
                                     "uses": uses[r["name"]], "outside": {"count": len(r["outside"])}}
                                    for r in sorted(rows, key=lambda r: r["module"])], "view-" + d.name, about))


def record(d, named=True):
    """The edition's record names the graph it wrote, as the refresh does (the refresh's own digest of it); or not."""
    doc = json.loads((d / "EDITION.json").read_text())
    doc["stages"] = {"graph": {"output": refresh.output_digest("graph", [d / "graph"])}} if named else {}
    (d / "EDITION.json").write_text(json.dumps(doc))


def serve(key, rows, wanted=None, leads=LEADS, since=None, headers=None, graph=(), stages=None, index=True):
    """Publish an edition of these rows and point `current` at it, as the refresh does. `graph`: the compiled references
    its rows do not carry, or None for an edition that publishes no graph. `index`: the consolidation index it holds, which
    this fixture takes from the commit; False for an edition published without one."""
    d = T / "corpus/editions" / key
    (d / "facts").mkdir(parents=True)
    raw = {"facts.jsonl": "".join(json.dumps(r) + "\n" for r in rows), "wanted.json": json.dumps(wanted or {}),
           **({"headers.json": json.dumps(headers)} if headers else {})}
    for n, t in raw.items():
        (d / "facts" / n).write_text(t)
    (d / "facts/FACTS.json").write_text(json.dumps(
        {"schema": F.SCHEMA, "files": {n: hashlib.sha256(t.encode()).hexdigest() for n, t in raw.items()}}))
    views.build(d / "facts", d / "views", log=lambda *_: None)
    (d / "leads").mkdir()
    (d / "leads/leads.json").write_text(json.dumps({"leads": leads}))
    if since:
        (d / "comparison").mkdir()
        (d / "comparison/since.json").write_text(json.dumps(since))
        (d / "comparison/edition.json").write_text(json.dumps(dict(since, key=since["key"] + "e", questions=[], edition="1.0.0", revision=f"rev-{key}")))
    if graph is not None:
        publish_graph(d, rows, graph)
    if index:
        (d / "index").symlink_to(REPO / CO.DIR)
    (d / "EDITION.json").write_text(json.dumps({"schema": ED.SCHEMA, "revision": f"rev-{key}", "foundation_build": "B",
                                                "built_at": "2026-12-22T00:00:00Z", **({"stages": stages} if stages else {})}))
    if graph is not None and not stages:
        record(d)
    (T / "corpus/wanted.json").write_text(json.dumps({"key": key}))
    tmp = T / "corpus/next"
    tmp.symlink_to(d)
    os.replace(tmp, T / "corpus/current")


def base(**heats):
    return [row("Cascade.Pan.Pot", "structure", doc="SECRETGLOSS the pot.", parts=["w : Nat"], closure="1"),
            row("Cascade.Pan.full", "definition", ["Cascade.Pan.Pot"], value="3 < p.w", closure="2"),
            row("Cascade.Pan.holds", refs=["Cascade.Pan.full"], doc="SECRETDOC", closure="3"),
            row("Cascade.Pan.not_all_full", refs=["Cascade.Pan.full"], roles=["limit"], closure="4"),
            row("Cascade.Stove.heats", refs=["Cascade.Pan.Pot"], proof=["Cascade.Pan.holds"], closure="5", **heats)]


async def call(tool, **args):
    """Through the gateway's own dispatch; returns the answer or the refusal's text."""
    try:
        res = await A.mcp.call_tool(tool, args)
    except Exception as e:  # noqa: BLE001
        return f"REFUSED {e}"
    out = getattr(res, "structured_content", None)
    if out is None:                     # a tool without an output schema answers with its JSON as text
        texts = [getattr(c, "text", "") for c in res.content]
        try:
            out = json.loads(texts[0])
            for t in texts[1:]:             # opening leads come as a block of their own
                out.update(json.loads(t))
        except ValueError:
            out = "".join(texts)
    return f"REFUSED {out}" if getattr(res, "is_error", False) else out


async def absent(name, build=None, release=None):
    raise C.NotFound(f"{name} is not a declaration of the active build")


async def absent_trace(name, *a, **k):
    raise C.NotFound(f"{name} is not a declaration of the active build")


async def reading_checks(m):
    """Use a disposable commission on the test registry. Only interrupt the replies."""
    cid, decl = "B1-A94", "Cascade.Pan.holds"
    await call("commission_open", commission=cid, text="# Reading recovery")
    lead = dict(commission=cid, participant_id="lead")
    async def issued():
        return (await call("participant_issue", commission=cid, role="critic", purpose="read"))["participant_id"]

    async def open_for(who):
        return await call("first_reading", **lead, reader=who, declaration=decl, claim="HIDDEN", claim_source=decl)

    async def read(who):
        return await call("landscape", commission=cid, participant_id=who)

    async def locked(who):
        return "first reading of" in str(await read(who))

    ask = R._request
    state = "/decl/reading/state"
    sent = {}
    async def intercept(*a, **kw):
        nonlocal once
        answer = await ask(*a, **kw)
        if a[1] == once:
            sent[a[1]] = a[2].get("request_id")
            once = None
            return await damage(answer)
        return answer

    async def lost(answer):
        raise R.Unavailable("lost reply")

    async def cut(answer):
        return 200, {}

    with patch.object(R, "_request", intercept):
        for damage in (lost, cut):
            once = None
            who = await issued()
            await read(who)
            once = "/decl/reading/open"
            notice = await open_for(who)
            ok(sent["/decl/reading/open"] in str(notice), f"{damage.__name__} opening identifies its request", notice)
            ok(m.open_reading(cid, who) and await locked(who), f"{damage.__name__} opening reply cannot unlock a reader")
            RV._OPEN.clear()
            once = state
            ok(await locked(who) and await locked(who), f"{damage.__name__} state reply recovers before dispatch")

            for supplied in (True, False):
                if not supplied:
                    await open_for(who)
                args = dict(commission=cid, participant_id=who, declaration=decl, account="A pot.")
                if supplied:
                    args["request_id"] = "recover-" + who
                once = "/decl/reading/record"
                notice = await call("first_reading", **args)
                rid = sent["/decl/reading/record"]
                ok(rid in str(notice) and "HIDDEN" not in str(notice),
                   f"{damage.__name__} recording identifies its request, id supplied={supplied}", notice)
                ok(not m.open_reading(cid, who) and "landscape" in await read(who),
                   f"{damage.__name__} recording unlocks on next call, id supplied={supplied}")
                retry = await call("first_reading", **dict(args, request_id=rid))
                count = sum(r["commission"] == cid and r["participant_id"] == who for r in m._store(m.READINGS))
                ok(retry.get("intended_claim") == "HIDDEN" and retry["replayed"] and count == (1 if supplied else 2),
                   "identical retry recovers the claim without a second recording")

        async def damage(answer):
            reached.set()
            await release.wait()
            return answer

        for opening in (False, True):
            who, reached, release = await issued(), asyncio.Event(), asyncio.Event()
            once = "/decl/reading/open" if opening else state
            task = asyncio.create_task(open_for(who) if opening else read(who))
            await asyncio.wait_for(reached.wait(), 5)
            if opening:
                task.cancel()
                try:
                    await task
                except asyncio.CancelledError:
                    pass
                ok(m.open_reading(cid, who) and await locked(who), "cancelled opening leaves participant protected")
            else:
                await open_for(who)
                release.set()
                late = await task
                ok("first reading of" in str(late) and await locked(who), "old clear reply cannot overtake an opening")

    # A write can also succeed before its final disclosure check loses the registry.
    who = await issued()
    await open_for(who)
    args = dict(commission=cid, participant_id=who, declaration=decl, account="Another pot.")
    recorded = None
    async def lose_closing_check(method, path, body, **kw):
        nonlocal recorded
        if recorded and path == state:
            return 500, {"error": "down"}
        result = await ask(method, path, body, **kw)
        if path == "/decl/reading/record":
            recorded = body["request_id"]
        return result

    with patch.object(R, "_request", lose_closing_check), patch.object(RV, "READING_WAIT", .5):
        notice = await call("first_reading", **args)
    ok(recorded and recorded in str(notice) and "was recorded" in str(notice) and "HIDDEN" not in str(notice),
       "a failed closing check reports the generated recording ID without the claim", notice)
    if recorded and recorded in str(notice):
        retry = await call("first_reading", **args, request_id=recorded)
        count = sum(r["commission"] == cid and r["participant_id"] == who for r in m._store(m.READINGS))
        ok(retry["request_id"] == recorded and retry["replayed"] and retry["intended_claim"] == "HIDDEN" and count == 1,
           "reusing the ID after the failed closing check restores the claim exactly once")

    # A healthy four-second answer is within the shared 30-second deadline.
    attempts = []
    async def slow(*a, **kw):
        attempts.append(a[2]["participant_id"])
        await asyncio.sleep(4)
        return await ask(*a, **kw)

    other = await issued()
    await open_for(other)
    with patch.object(R, "_request", slow), patch.object(RV, "READING_WAIT", 7):
        clear, blocked = await asyncio.gather(read(who), locked(other))
    ok("landscape" in clear and blocked and sorted(attempts) == sorted([who, other]),
       "healthy slow replies resolve both states in one inquiry each", attempts)

    # Whichever socket recovers, the other state check is cancelled before dispatch.
    for first_responds in (False, True):
        started = asyncio.Event()
        attempts.clear()
        async def delayed(*a, **kw):
            attempts.append(a[2]["participant_id"])
            first = len(attempts) == 1
            if not first:
                started.set()
            if first == first_responds:
                await started.wait()
                return await ask(*a, **kw)
            await asyncio.Event().wait()

        with patch.object(R, "_request", delayed), patch.object(RV, "READING_FALLBACK", .05):
            answer = await asyncio.wait_for(read(who), 2)
        ok("landscape" in answer and attempts == [who, who] and not RV._OPEN,
           f"the first or second inquiry may recover, first responds={first_responds}", attempts)

    # A real HTTP status with an incomplete body must not stand in for an authoritative answer.
    wire = str(T / "partial.sock")
    replies = [b"", b'{"open":', b'{"open":null}', b'{"open":null}']
    async def incomplete(reader, writer):
        data = await reader.readuntil(b"\r\n\r\n")
        size = int(data.split(b"Content-Length: ")[1].split(b"\r\n")[0])
        await reader.readexactly(size)
        body = replies.pop(0)
        length = len(body) + bool(replies)
        writer.write(f"HTTP/1.1 200 OK\r\nContent-Length: {length}\r\n\r\n".encode() + body)
        await writer.drain()
        writer.close()

    async with await asyncio.start_unix_server(incomplete, wire):
        with patch.object(R, "SOCK", wire), patch.object(RV, "READING_RETRY", .01):
            ok(await RV.state(cid, "lead") is None and not replies, "only the last, complete response clears the wait")
    await outage_checks(lead)


async def outage_checks(lead):
    """A short test budget, never a live outage."""
    attempts = 0
    reached = asyncio.Event()
    async def fault(*a, **kw):
        nonlocal attempts
        if a[1] != "/decl/reading/state":
            return await ask(*a, **kw)
        attempts += 1
        reached.set()
        if working:
            return 200, {"open": None}
        if isinstance(bad, Exception):
            raise bad
        if bad == "stall":
            await asyncio.sleep(10)
        return bad

    ask, working = R._request, False
    with patch.object(R, "_request", fault), patch.object(RV, "READING_WAIT", .2), \
            patch.object(RV, "READING_RETRY", .01):
        for bad in ((500, {"error": "down"}), (200, {}), (200, {"open": {}}), (200, {"open": False}),
                    R.Unavailable("absent"), ValueError("cut"), "stall"):
            attempts = 0
            start = time.monotonic()
            out = await call("landscape", **lead)
            elapsed = time.monotonic() - start
            ok("nothing was done" in str(out).lower() and "try again" in str(out).lower() and .1 <= elapsed < 1
               and (attempts > 1 or bad == "stall"), f"bounded wait then refusal on {bad}", (out, attempts, elapsed))
        for tool, more in (("lab_status", {}), ("first_reading", {"declaration": "Cascade.Pan.holds"})):
            bad = 500, {"error": "outage"}
            out = await call(tool, **lead, **more)
            ok("nothing was done" in str(out).lower() and "try again" in str(out).lower(),
               f"{tool} also needs an authoritative reading state", out)
        for bad in ((404, {"error": "no such commission"}), (400, {"error": "participant_id: not issued"})):
            attempts = 0
            out = await call("landscape", **lead)
            ok("REFUSED" in str(out) and attempts == 1, "a definite registry refusal is immediate")
        bad = 500, {"error": "down"}
        reached.clear()
        writes = []
        async def would_write(*a, **kw):
            writes.append(True)
            return {}

        with patch.object(A, "op_ws_create", would_write):
            async def write():
                return await call("workspace_create", workspace="isolated", **lead)
            refused = await write()
            ok("nothing was done" in str(refused).lower() and not writes, "unknown state blocks a write before dispatch")
            reached.clear()
            task = asyncio.create_task(write())
            await asyncio.wait_for(reached.wait(), 1)
            task.cancel()
            try:
                await task
            except asyncio.CancelledError:
                pass
            working = True
            await asyncio.sleep(.03)
            ok(task.cancelled() and not writes, "a cancelled wait never runs a write")
            working = False
            for rest in (False, True):
                # Even if ASGI keeps running a request after the caller leaves, the
                # waiting tool must never be dispatched. The body has already arrived.
                reached.clear()
                async def receive():
                    await reached.wait()
                    return {"type": "http.disconnect"}
                async def invoke(scope, receive, send):
                    if rest:
                        req = A.Request(dict(scope, method="POST", path_params={"op": "ws_create"}))
                        req._body = json.dumps(dict(lead, workspace="isolated")).encode()
                        return (await A.rest(req)).body
                    return await write()
                with patch.object(C, "authenticate", return_value=A.PRINCIPAL.get()):
                    out = await asyncio.wait_for(A.Auth(invoke)({"type": "http", "path": "/api/v1/ws_create" if rest
                                                                 else "/mcp", "headers": []}, receive, None), 1)
                ok("disconnected" in str(out) and not writes and not RV._OPEN,
                   f"HTTP disconnect ends a pending write, REST={rest}", out)
            reached.clear()
            tasks = [asyncio.create_task(write()) for _ in range(12)]
            await asyncio.wait_for(reached.wait(), 1)
            await asyncio.sleep(.018)
            ok(not writes, "concurrent calls wait without dispatch")
            working = True
            await asyncio.gather(*tasks)
            ok(len(writes) == len(tasks) and not RV._OPEN, "after recovery each waiting call dispatches once", writes)
        attempts = 0
        working = False
        ok("landscape" in await call("landscape") and attempts == 0, "unattributed calls never wait on reading state")


async def main():
    spec = importlib.util.spec_from_file_location("svc", REPO / "CascadeServer/research/cascade_research_service.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    m.Handler.log_message = lambda *a, **k: None
    m.init_commissions()
    threading.Thread(target=m.Server(m.SOCK, m.Handler).serve_forever, daemon=True).start()
    A.PRINCIPAL.set(C.Principal("t1", "oauth:Claude", ["inspect", "memory", "lean"]))
    I.inspect_definition = absent

    ok("no generated views" in str(await call("landscape")), "without an edition the landscape says none is served")
    serve("one", base(), headers={"CascadeMemory/Pan/Basic.lean": "Kitchenware, after SRC-0001."})
    r = await call("landscape")
    ok("**Pan**" in r["landscape"] and r["from"]["revision"] == "rev-one" and r["from"]["current"], "the landscape and its stamp", r)
    ok(len((await call("landscape", detail="extended"))["landscape"]) > len(r["landscape"]), "the extended level")
    r = await call("development", name="pan")
    ok("Cascade.Pan.full" in r["view"] and r["development"] == "Pan", "a development, whatever the case of its name", r)
    ok((await call("development", name="Pan/Handles"))["development"] == "Pan", "a part, as the word search names it, opens its development")
    r = await call("development", name="Pan", group="full")
    ok("Cascade.Pan.holds" in r["view"] and "Cascade.Pan.Pot :" not in r["view"], "the statements about one construction", r)
    ok("there are: Pan, Stove" in str(await call("development", name="../facts")), "an unknown name lists the developments")

    # ranked words: the words of names, docstrings and constants, whatever their form
    r = await call("search_theorems", query="is every pot holding heat", match="words")
    ok([x["name"] for x in r["results"]][0] in ("Cascade.Pan.holds", "Cascade.Stove.heats") and r["population"]["current"],
       "word search finds declarations by the words of a question", r)
    names, A.I.search_theorems = A.I.search_theorems, lambda *a, **k: {"results": []}      # the fixture has no build to read
    r = await call("search_theorems", query="two zeppelins")
    A.I.search_theorems = names
    ok(r["results"] == [] and 'match="words"' in r.get("next", ""), "a phrase asked of names only is sent to the word search", r)
    r = await call("search_theorems", query="zeppelins", match="words")
    ok(r["results"] == [] and r["words_nothing_has"] == ["zeppelins"], "and names the words nothing has", r)
    ok("REFUSED" in str(await call("search_theorems", query="pot", match="words", population="adopted")), "it reads one population")
    # many who ask at once of an edition nobody has read yet: it is read once and indexed once
    F._CACHE.clear()
    read, made, real, index = [], [], F._read, A.W.Index
    F._read = lambda d: (read.append(d), time.sleep(.05), real(d))[-1]
    A.W.Index = lambda f: (made.append(f), time.sleep(.05), index(f))[-1]
    got = await asyncio.gather(*(asyncio.to_thread(A.W.search, "pot") for _ in range(8)))
    F._read, A.W.Index = real, index
    ok((len(read), len(made)) == (1, 1) and all(g == got[0] and g["results"] for g in got), "eight who ask at once wait for one index", (len(read), len(made)))
    # a file's opening comment finds the file's declarations and the part they are in, behind a word of their own
    f, _ = F.load()
    with_header = F.Facts(f.path, f.meta, f.rows, f.wanted, {"CascadeMemory/Stove/Basic.lean": "# A griddle and a pot (B072)"})
    ix = A.W.Index(with_header)
    hits, unknown, _ = ix.search("griddle")
    ok([n for _, n, _ in hits] == ["Cascade.Stove.heats"] and not unknown, "word search reads the opening comment of a file", hits)
    ok(A.W.by_part(hits, dict(zip(ix.names, ix.parts))) == ["Stove/Basic"], "and names the part it is about")
    ok(ix.search("pot")[0][0][1] == "Cascade.Pan.Pot", "a declaration's own words weigh more")
    ok(ix.search("B072")[1] != [], "a commission's number is not a word of the mathematics")
    r = await call("search_theorems", query="holding heat", match="words")
    ok(r["parts"][:1] in (["Pan/Basic"], ["Stove/Basic"]), "the answer names the parts too, headers or none", r)

    # existing: the script's own answer (the fixture's edition holds the commit's index)
    r = await call("existing", residuals=True, limit=2)
    ok(len(r["families"]) == 2 and r["next_offset"] == 2, "existing: what is unsettled, a page at a time", r)
    ok("not in the index" in (await call("existing", name="--help"))["note"], "a name is never read as an option")
    ok("REFUSED" in str(await call("existing", name="x", coverage=True)), "one question at a time")

    # the lead starts with the landscape, whoever opened the commission and however many led it before
    ok("orientation" not in await call("commission_open", commission="B1-A93", text="# Pots"), "whoever opens a commission is not given it")
    ok("orientation" not in await call("commission_status", commission="B1-A93"), "nor a call that is not the lead's")
    want = await call("landscape")
    r = [await call("commission_status", commission="B1-A93", participant_id="lead") for _ in range(2)]
    ok("**Stove**" in want["landscape"] and [x["orientation"] for x in r] == [want, want], "the lead is, each time", r)

    # a declaration outside the adopted build
    v = (await call("inspect_definition", name="Cascade.Pan.full"))["corpus"]
    ok(v["value"] == "3 < p.w" and v["stated_with"] == ["Cascade.Pan.Pot"] and v["limits_involving_it"] == ["Cascade.Pan.not_all_full"]
       and v["home"] == "CascadeMemory/Pan/Basic.lean:1", "a research declaration has its view", v)
    ok("SRC-0001" in v["file_opens"], "with the opening of its file, where a publication is cited", v)
    c = A.OR.citing(["SRC-0001", "SRC-0002"])
    ok(list(c) == ["SRC-0001"] and any("SRC-0001" in x["passage"] and x["file"] == "CascadeMemory/Pan/Basic.lean" for x in c["SRC-0001"]),
       "and a publication's record can say where it is cited", c)
    asked, A.L.call = A.L.call, lambda p, path, body: asyncio.sleep(0, {"view": "full", "records": [{"id": "SRC-0001"}, {"id": "SRC-0002"}]})
    r = await A.L.op_query(None, ids=["SRC-0001", "SRC-0002"])
    ok([bool(x["cited_in"]) for x in r["records"]] == [True, False], "which library_query does for the sources it is asked for", r)
    A.L.call = asked
    ok("REFUSED" in str(await call("inspect_definition", name="Cascade.Pan.nothing")), "an unknown one is still refused")
    r = str(await call("inspect_definition", name="Pan.full"))
    ok("REFUSED" in r and "Did you mean: Cascade.Pan.full" in r, "with the name it may have meant", r)

    # tracing: a research declaration in the corpus, and an adopted one's research users beside the release's answer
    real_trace, I.trace_dependencies = I.trace_dependencies, absent_trace
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok(r["answered_from"] == "corpus" and [x["name"] for x in r["used_by"]] == ["Cascade.Pan.full", "Cascade.Stove.heats"]
       and r["from"]["current"], "who uses a research declaration", r)
    r = await call("trace_dependencies", name="Cascade.Stove.heats", transitive=True)
    ok({x["name"]: x["distance"] for x in r["uses"]} == {"Cascade.Pan.Pot": 1, "Cascade.Pan.holds": 1, "Cascade.Pan.full": 2}, "what it rests on, all the way", r)
    ok((await A.REST["trace_dependencies"][0](name="Cascade.Pan.Pot", direction="used_by"))["answered_from"] == "corpus", "the same over REST")
    ok("Did you mean" in str(await call("trace_dependencies", name="Pan.holds")), "an unknown name is refused with its likely meaning")

    async def release_only(name, direction="uses", *a):
        return {"name": name, "direction": direction, "complete": True, "used_by": [], "count": 0}
    I.trace_dependencies = release_only
    r = await call("trace_dependencies", name="Cascade.Pan.full", direction="used_by")
    ok(r["count"] == 0 and r["corpus"]["count"] == 2, "nothing in the release is not nothing in the corpus", r)
    ok("corpus" not in await call("trace_dependencies", name="Cascade.Pan.full", direction="used_by", build="b"), "a named build answers for itself")

    # who refers to whom is the edition's published graph: every compiled reference, by layer, and it says it is whole
    I.trace_dependencies = absent_trace
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok(r["complete"] is True and "why_not" not in r, "an answer from the edition's graph says that it is complete", r)
    ok({x["name"]: x["in"] for x in r["used_by"]} == {"Cascade.Pan.full": ["definition"], "Cascade.Stove.heats": ["statement"]},
       "and in which layer each one refers: a definition's body is not its statement", r)
    r = await call("trace_dependencies", name="Cascade.Stove.heats")
    ok(r["outside_the_population"] == 0, "with how many constants outside the corpus it names", r)
    compiled = [("Cascade.Pan.holds", "Cascade.Pan.Pot", 32), ("Cascade.Stove.heats", "Cascade.Pan.Pot", 4), ("Cascade.Pan.not_all_full", "Cascade.Pan.holds", 8 | 4)]
    serve("graphed", base(), graph=compiled)
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    got = {x["name"]: (x["in"], x.get("through_generated_parts")) for x in r["used_by"]}
    ok(got.get("Cascade.Pan.holds") == (["proof"], ["proof"]), "a use made only inside a generated part is a use, and is said to be one", r)
    ok(got.get("Cascade.Stove.heats") == (["statement", "proof"], None), "a proof's use of what the statement also names is not dropped", r)
    r = await call("trace_dependencies", name="Cascade.Pan.not_all_full")
    ok({x["name"]: (x["in"], x.get("through_generated_parts")) for x in r["uses"]}
       == {"Cascade.Pan.full": (["statement"], None), "Cascade.Pan.holds": (["statement", "proof"], ["statement"])}, "layers of both kinds stand together", r)
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by", transitive=True)
    ok({x["name"]: (x["distance"], x["through"]) for x in r["used_by"]}
       == {"Cascade.Pan.full": (1, "Cascade.Pan.Pot"), "Cascade.Pan.holds": (1, "Cascade.Pan.Pot"), "Cascade.Stove.heats": (1, "Cascade.Pan.Pot"),
           "Cascade.Pan.not_all_full": (2, "Cascade.Pan.full")} and r["complete"], "all the way, through the same references", r)
    v = (await call("inspect_definition", name="Cascade.Pan.Pot"))["corpus"]
    ok(v["used_in_statements_of"] == ["Cascade.Pan.full", "Cascade.Stove.heats"] and v["used_only_in_generated_parts_of"] == ["Cascade.Pan.holds"]
       and "users_not_complete" not in v, "a declaration's view names its users from the same graph", v)
    v = (await call("inspect_definition", name="Cascade.Pan.holds"))["corpus"]
    ok(v["limits_involving_it"] == ["Cascade.Pan.not_all_full"], "a limit that names it only in the graph is a limit involving it", v)

    # an edition whose graph is not whole, is not the one it wrote, or is not there, answers and says what it cannot
    d = T / "corpus/editions/partial"
    serve("partial", base())
    publish_graph(d, base(), whole=False)
    record(d)
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok(r["complete"] is False and "1 units were not read" in r["why_not"][0] and r["count"] == 2, "a graph that left units out is not complete", r)
    serve("touched", base(), graph=compiled)
    uses = T / "corpus/editions/touched/graph/uses.json"
    uses.write_text(uses.read_text().replace("32", "4", 1))
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok(r["complete"] is False and "graph/uses.json is not the file this edition wrote" in r["why_not"][0]
       and [x["name"] for x in r["used_by"]] == ["Cascade.Pan.full", "Cascade.Stove.heats"], "a changed graph is not read: the written references answer, incomplete", r)
    serve("bare", base(), graph=None, stages={"graph": {"failed": "the dump was unreadable"}})
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok(r["complete"] is False and "publishes no graph of references (making it failed: the dump was unreadable)" in r["why_not"][0]
       and "generated" in r["why_not"][0], "an edition without a graph says so, why, and what its answer leaves out", r)
    v = (await call("inspect_definition", name="Cascade.Pan.Pot"))["corpus"]
    ok("publishes no graph" in v["users_not_complete"][0] and v["used_in_statements_of"] == ["Cascade.Pan.full", "Cascade.Stove.heats"],
       "and so does a declaration's view", v)
    d = T / "corpus/editions/other-facts"
    serve("other-facts", base(), graph=None)
    publish_graph(d, base(), compiled, facts=False)
    record(d)
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok(r["complete"] is False and "was not written beside the facts it serves" in r["why_not"][0]
       and [x["name"] for x in r["used_by"]] == ["Cascade.Pan.full", "Cascade.Stove.heats"], "a graph written beside other facts is not read", r)
    # a whole graph of another edition, written beside the same facts and consistent with its own list, is not this
    # edition's: the record of what this edition wrote says so (34-V8, 34-V41)
    serve("crossed-from", base(), graph=compiled)
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok(r["complete"] is True and r["count"] == 3, "the edition the graph is of reads it", r)
    serve("crossed", base())
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok(r["complete"] is True and r["count"] == 2, "an edition whose own graph has two users", r)
    shutil.rmtree(T / "corpus/editions/crossed/graph")
    shutil.copytree(T / "corpus/editions/crossed-from/graph", T / "corpus/editions/crossed/graph")
    F._CACHE.clear()
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok(r["complete"] is False and "is not the graph its record says it wrote" in r["why_not"][0]
       and [x["name"] for x in r["used_by"]] == ["Cascade.Pan.full", "Cascade.Stove.heats"],
       "another edition's graph under this edition's name is not read", r)
    serve("unnamed", base(), graph=compiled)
    record(T / "corpus/editions/unnamed", named=False)
    F._CACHE.clear()
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok(r["complete"] is False and "does not name the graph it wrote" in r["why_not"][0] and r["count"] == 3,
       "a record that does not name its graph leaves the answer read and not complete", r)

    # an adopted declaration: the release answers for its foundation users, and where it cannot, the corpus gives them all
    adopted = [dict(r, tier="foundation") if r["name"] in ("Cascade.Pan.Pot", "Cascade.Pan.holds", "Cascade.Pan.full") else r for r in base()]
    serve("adopted", adopted, graph=compiled)
    I.trace_dependencies = release_only
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok([x["name"] for x in r["corpus"]["used_by"]] == ["Cascade.Stove.heats"] and r["corpus"]["count"] == 1 and "research users" in r["corpus"]["scope"],
       "beside the release's answer, the corpus gives an adopted declaration's research users and says that is all it gives", r)
    I.trace_dependencies = absent_trace
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok(r["answered_from"] == "corpus" and [x["name"] for x in r["used_by"]] == ["Cascade.Pan.full", "Cascade.Pan.holds", "Cascade.Stove.heats"]
       and r["count"] == 3 and r["complete"] is True and "scope" not in r,
       "where the release does not answer, its foundation users are not left out: one of them uses it only in a generated part", r)
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by", limit=1)
    ok(r["count"] == 3 and r["truncated"] is True and len(r["used_by"]) == 1, "and the count and the truncation are of that answer", r)
    # another edition is served while the release is asked: the answer is of one edition, and says which
    def others():                                         # the lid uses the pot, and the stove no longer does
        rows = [r for r in base() if r["name"] != "Cascade.Stove.heats"]
        return rows + [row("Cascade.Lid.covers", refs=["Cascade.Pan.Pot"], closure="6")]
    for n, graph in enumerate(((), None)):
        serve(f"before-{n}", base(), graph=compiled)

        async def switching(name, *a, **k):
            serve(f"after-{n}", others(), graph=graph)
            raise C.NotFound(f"{name} is not a declaration of the active build")
        I.trace_dependencies = switching
        r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
        ok(r["from"]["edition"] == f"before-{n}" and r["from"]["revision"] == f"rev-before-{n}" and r["from"]["current"] is True
           and [x["name"] for x in r["used_by"]] == ["Cascade.Pan.full", "Cascade.Pan.holds", "Cascade.Stove.heats"] and r["complete"] is True,
           "an edition served meanwhile " + ("with" if graph is not None else "without") + " a graph does not sign the answer read before it", r)
        I.trace_dependencies = absent_trace
        r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
        ok(r["from"]["edition"] == f"after-{n}" and [x["name"] for x in r["used_by"]] == ["Cascade.Lid.covers", "Cascade.Pan.full"]
           and r["complete"] is (graph is not None), "and the next call is the new edition's, with what it can say", r)
        v = (await call("inspect_definition", name="Cascade.Pan.Pot"))["corpus"]
        ok(v["used_in_statements_of"] == ["Cascade.Lid.covers", "Cascade.Pan.full"], "as is the declaration's view", v)
    # another edition is served while the facts of this one are read for the first time (34-V13): every answer read from
    # them is this edition's, and says so; the next is the new one's
    I.trace_dependencies = absent_trace
    read = F._read
    for n, graph in enumerate(((), None)):
        serve(f"cold-{n}", base(), graph=compiled)

        def switching(d):
            got = read(d)
            if d.parent.name.startswith("cold-"):
                serve(d.parent.name.replace("cold", "warm"), others(), graph=graph)
            return got
        F._read = switching
        v = (await call("inspect_definition", name="Cascade.Pan.Pot"))["corpus"]
        ok(v["from"]["edition"] == f"cold-{n}" and v["used_in_statements_of"] == ["Cascade.Pan.full", "Cascade.Stove.heats"]
           and "users_not_complete" not in v, "a declaration's view read while another edition was published is the first one's", v)
        v = (await call("inspect_definition", name="Cascade.Pan.Pot"))["corpus"]
        ok(v["from"]["edition"] == f"warm-{n}" and v["used_in_statements_of"] == ["Cascade.Lid.covers", "Cascade.Pan.full"]
           and ("users_not_complete" in v) is (graph is None), "and the next view is the new edition's, with what it cannot say", v)
        serve(f"cold-words-{n}", base(), graph=compiled)
        r = await call("search_theorems", query="pot stove heats", match="words")
        ok(r["population"]["edition"] == f"cold-words-{n}" and "Cascade.Stove.heats" in [x["name"] for x in r["results"]],
           "so is a search by words", r)
        r = await call("search_theorems", query="pot stove heats", match="words")
        ok(r["population"]["edition"] == f"warm-words-{n}" and "Cascade.Stove.heats" not in [x["name"] for x in r["results"]], "and the next", r)
    F._read = read
    # one call reads one edition throughout (34-V21): what annotates an answer, looked up after the rows were found and
    # in another thread, is of the edition the call began with, though another is served by then
    serve("whole-a", base(), graph=compiled)
    inside, search = [], W.search

    def then_published(query, limit):
        res = search(query, limit)
        serve("whole-b", others(), index=False)
        inside.append((ED.served()[0].name, ED.stamp()["edition"], F.load()[0].path.parent.name, CO.root_dir().parent.name))
        return res
    W.search = then_published
    r = await call("search_theorems", query="pot stove heats", match="words")
    W.search = search
    ok(inside == [("whole-a", "whole-a", "whole-a", "whole-a")] and r["population"]["edition"] == "whole-a"
       and ED.served()[0].name == "whole-b", "every look inside one call is at the edition it began with", (inside, r["population"]))
    # an edition without an index has none (34-V32): the commit's index is of another corpus and is read only while no edition is served
    ok(CO.root_dir() == ED.served()[0] / "index" and CO.root_dir() != REPO / CO.DIR and not (CO.root_dir() / "META.json").exists()
       and CO._load()["meta"] is None, "an edition without an index is not answered from the commit's", (CO.root_dir(), CO._load()["meta"]))
    r = await call("search_theorems", query="pot stove heats", match="words")
    ok(r["population"]["edition"] == "whole-b", "and the next call is at the next", r["population"])
    # the index one reader was given is not changed under it by another reader, in another thread, of another edition (34-V37)
    serve("index-a", base(), graph=compiled)
    held = CO._load()
    before = (held["key"], held["meta"] is not None, len(held["names"]))
    serve("index-b", others(), index=False)
    t = threading.Thread(target=lambda: CO._load()); t.start(); t.join()
    ok(before[1] and (held["key"], held["meta"] is not None, len(held["names"])) == before and CO._load()["meta"] is None,
       "an index that was read stays as it was read while another edition's is read", (before, held["key"]))
    (T / "corpus/wanted.json").write_text(json.dumps({"key": "whole-b"}))         # and the fixture goes on from where it was
    (T / "corpus/next").symlink_to(T / "corpus/editions/whole-b")
    os.replace(T / "corpus/next", T / "corpus/current")
    # the same edition under a new revision (34-V22: the refresh names the revision again, same key, same contents): an
    # answer already warm says the new revision at the next call
    for tool, args, at in (("inspect_definition", {"name": "Cascade.Pan.Pot"}, lambda v: v["corpus"]["from"]),
                           ("search_theorems", {"query": "pot lid", "match": "words"}, lambda v: v["population"]),
                           ("landscape", {}, lambda v: v["from"])):
        before = at(await call(tool, **args))
        doc = json.loads((T / "corpus/editions/whole-b/EDITION.json").read_text())
        (T / "corpus/editions/whole-b/EDITION.json").write_text(json.dumps({**doc, "revision": f"renamed-for-{tool}"}))
        after = at(await call(tool, **args))
        ok(before["edition"] == after["edition"] == "whole-b" and after["revision"] == f"renamed-for-{tool}" != before["revision"],
           f"{tool} says the revision the edition has now", (before, after))
    # open premises are kept for the edition they were read on, not for whichever is asked next (34-V21)
    asked, named = C.bank_request, OP._named

    async def no_cases(*a, **k):
        return 200, {"open": []}
    C.bank_request, OP._named = no_cases, lambda rows, f: [{"declaration": "X", "premise": f.path.parent.name}]
    OP._LAST.clear()
    serve("premise-a", base())
    first = await OP.current()
    serve("premise-b", others())
    second = await OP.current()
    C.bank_request, OP._named = asked, named
    OP._LAST.clear()
    ok((first[0]["premise"], second[0]["premise"]) == ("premise-a", "premise-b"), "open premises read on one edition are not given for another", (first, second))
    serve("again", base(), headers={"CascadeMemory/Pan/Basic.lean": "Kitchenware, after SRC-0001."})
    I.trace_dependencies = real_trace

    # first reading
    who = dict(commission="B1-A93")
    critic = (await call("participant_issue", role="critic", purpose="reads it", **who))["participant_id"]
    r = await call("first_reading", declaration="Cascade.Pan.holds", participant_id="lead", reader=critic,
                   claim="SECRETCLAIM", claim_source="Cascade.Pan.holds", **who)
    ok(r["reader"] == critic and "SECRET" not in str(r), "the lead opens it for the reader", r)
    r = await call("inspect_definition", name="Cascade.Pan.Pot", participant_id=critic, **who)
    ok("first reading of Cascade.Pan.holds open" in str(r) and "SECRET" not in str(r), "other tools are refused to the reader", r)
    for tool, a in (("search_theorems", {"query": "pot", "match": "words"}),
                    ("existing", {"name": "Cascade.Pan.Pot"}), ("commission_status", {}), ("landscape", {})):
        ok("REFUSED" in str(await call(tool, participant_id=critic, **{**who, **a})), f"{tool} too")
    ok("corpus" in await call("inspect_definition", name="Cascade.Pan.Pot", participant_id="lead", **who), "not to anyone else")
    r = await call("first_reading", declaration="Cascade.Pan.holds", participant_id=critic, **who)
    ok("Cascade.Pan.holds : Stated" in r["statement"] and any("3 < p.w" in x for x in r["stated_with"]) and len(r["stated_with"]) == 2
       and "SECRET" not in str(r), "the reader sees the statement and its definitions, without a word about them", r)
    RV._OPEN.clear()                                        # a gateway restart forgets nothing the registry holds
    ok("REFUSED" in str(await call("landscape", participant_id=critic, **who)), "still refused after a restart")
    recording = dict(declaration="Cascade.Pan.holds", participant_id=critic, account="Every pot is full.",
                     request_id="record-pot-1", **who)
    token = A.PRINCIPAL.set(C.Principal("t1", "oauth:Claude", ["inspect", "memory", "lean"], connection="one"))
    r = await call("first_reading", **recording)
    ok(r["intended_claim"] == "SECRETCLAIM" and "SECRETDOC" in str(r["glosses"]) and "SECRETGLOSS" in str(r["glosses"]),
       "recording it discloses the claim and the glosses", r)
    dig = r["declaration"]
    ok("corpus" in await call("inspect_definition", name="Cascade.Pan.Pot", participant_id=critic, **who), "and opens the rest")
    RV._OPEN.clear()
    A.PRINCIPAL.set(C.Principal("t2", "oauth:Claude", ["inspect", "memory", "lean"], connection="two"))
    wrong = await call("first_reading", **recording)
    ok("REFUSED" in str(wrong) and "SECRET" not in str(wrong), "a connection with the same name cannot replay the claim", wrong)
    A.PRINCIPAL.set(C.Principal("t3", "oauth:Claude", ["inspect", "memory", "lean"], connection="one"))
    retry = await call("first_reading", **recording)
    ok(retry.get("intended_claim") == "SECRETCLAIM" and retry["recorded"] == r["recorded"] and retry["declaration"] == dig
       and retry.get("replayed") and retry.get("request_id") == recording["request_id"],
       "after token renewal a retry restores the intended claim and identifies the replay", retry)
    wrong = await call("first_reading", **dict(recording, declaration="Cascade.Pan.full"))
    ok("REFUSED" in str(wrong) and "SECRET" not in str(wrong), "a replay cannot change the declaration", wrong)
    with patch.dict(m._CLAIM_REPLIES, clear=True):
        expired = await call("first_reading", **recording)
        ok(expired["recorded"] == r["recorded"] and expired["replayed"] and expired["intended_claim"] is None
           and expired.get("claim_unavailable") and "lead" in expired["next"] and "SECRETCLAIM" not in str(expired),
           "after loss of the transient reply, confirm the recording and direct the reader to the lead", expired)
    # The registry has answered, but another reading opens while the gateway fetches reviews.
    async def open_during_reply(principal, names):
        nonlocal later
        later = await RV.first_reading(principal, recording["declaration"], who["commission"], "lead", reader=critic)
        return []

    later = None
    with patch.object(RV, "of", open_during_reply):
        retry = await call("first_reading", **recording)
        ok("REFUSED" in str(retry) and "SECRET" not in str(retry), "a late reply respects a newly opened reading", retry)
    retry = await call("first_reading", **recording)
    ok("REFUSED" in str(retry) and "SECRET" not in str(retry)
       and "REFUSED" in str(await call("landscape", participant_id=critic, **who)),
       "an earlier recording reveals nothing and leaves a newer reading locked", retry)
    no_claim = dict(recording, request_id="record-pot-2")
    await call("first_reading", **no_claim)
    retry = await call("first_reading", **no_claim)
    ok(retry["recorded"] == later["reading"] and retry["intended_claim"] is None and "claim_unavailable" not in retry,
       "a reading opened without a claim still has none on retry", retry)
    A.PRINCIPAL.reset(token)

    # reviews
    rev = dict(verdict="fails", grounds=[{"kind": "declaration", "name": "Cascade.Pan.Pot"}], participant_id=critic, **who)
    ok("changed since: gloss" in str(await call("review_declaration", declarations=[dict(dig, gloss="f" * 32)], **rev)),
       "a judgment of another version is refused")
    ok("REFUSED" in str(await call("review_declaration", declarations=[dig], **dict(rev, grounds=None))), "a verdict against names its ground")
    r = await call("review_declaration", declarations=[dig], **rev)
    ok("review_id" in r, "a review is filed", r)
    v = (await call("inspect_definition", name="Cascade.Pan.holds"))["corpus"]["reviews"]
    ok(len(v) == 1 and v[0]["state"] == "current" and v[0]["unanswered_objection"], "shown with the declaration, unanswered", v)
    moved = base()
    moved[2] = dict(moved[2], name="Cascade.Pan.holds_always")
    serve("three", moved)
    v = (await call("inspect_definition", name="Cascade.Pan.holds_always"))["corpus"]["reviews"]
    ok(v[0]["state"] == "current" and v[0]["declarations"][0]["read_as"] == "Cascade.Pan.holds", "it follows a rename", v)
    changed = base()
    changed[2]["digests"]["closure"] = "9" * 32
    serve("four", changed)
    v = (await call("inspect_definition", name="Cascade.Pan.holds"))["corpus"]["reviews"]
    ok(v[0]["state"] == "outrun" and "unanswered_objection" not in v[0], "a changed statement outruns it", v)
    ok("REFUSED" in str(await call("review_declaration", declarations=[dig], **rev)), "the older version is not judged unawares")
    r = await call("review_declaration", declarations=[dig], older_scope=True, **rev)
    ok("review_id" in r, "but can be, when the reviewer says so", r)

    # opening leads: beside a specialist's first answer, whatever it calls, and afterwards only what is new
    async def issue(role, **kw):
        return (await call("participant_issue", role=role, **{**who, **kw}))["participant_id"]
    arch = await issue("architect", purpose="how Cascade.Pan.Basic is built")
    r = await call("lab_status", participant_id=arch, **who)
    g = r.get("opening_leads") or {}
    ok(g.get("leads") == ["pot = kettle", "Pan imports Stove"] and g["from"]["revision"] == "rev-four" and g["scope"] == ["Cascade.Pan.Basic"],
       "an architect starts with its leads, in the scope its purpose names, stamped", r)
    ok("opening_leads" not in await call("landscape", participant_id=arch, **who), "once")
    ok("unchanged" in await call("opening_leads", participant_id=arch, **who), "asked again, the same scope has nothing new")
    r = await call("opening_leads", participant_id=arch, scope=["Pan", "Stove", "Cascade.Nowhere"], **who)
    ok(r["leads"] == ["heats = warms"] and r["not_in_the_corpus"] == ["Cascade.Nowhere"], "a wider scope gives what it adds", r)
    serve("five", changed, leads=LEADS + [lead("not_compiled", "Pan does not compile", [], "c1")])
    r = await call("opening_leads", participant_id=arch, **who)
    ok(r["leads"] == ["Pan does not compile"], "a new revision, what changed", r)
    r = await call("opening_leads", participant_id=arch, kind="family", scope=[], **who)
    ok(r["family"] == ["heats = warms", "pot = kettle"], "one kind in full, told or not", r)
    lex = await issue("lexicographer")
    r = await call("search_theorems", query="pot", match="words", participant_id=lex, **who)
    ok(r["opening_leads"]["leads"] == ["pot, kettle"] and r["opening_leads"]["scope"] == "the whole corpus" and r["results"],
       "a lexicographer gets its own kinds, with any call", r)
    for kw in ({"purpose": "JUDGE the proposed replacement"}, {"purpose": "look at Pan", "independent": True}):
        j = await issue("architect", **kw)
        r = [await call("landscape", participant_id=j, **who), await call("opening_leads", participant_id=j, **who)]
        ok("opening_leads" not in r[0] and list(r[1]) == ["withheld"], "a juror gets none, nor how many there are", r)
    ok("opening_leads" not in await call("landscape", participant_id=critic, **who), "other specialists get none")
    j = await issue("architect", purpose="reads a statement")
    await call("first_reading", declaration="Cascade.Pan.holds", participant_id=j, **who)
    ok("opening_leads" not in await call("lab_status", participant_id=j, **who), "nor does anyone during a first reading")
    ok("REFUSED" in str(await call("opening_leads", participant_id="architect-99", **who)), "an id nobody issued is refused")

    # residual questions: raised by the served edition's comparison, kept until settled, sent once
    eng = {"commission": "CE-90"}
    r = await call("commission_open", commission="CE-90", title="engineering", text="Repairs.")
    ok(not isinstance(r, str), "an engineering commission", r)

    def question(key, asks, kind, *names, evidence=None):
        return {"key": key * 16, "asks": asks, "kind": kind, "what": f"{kind} here.", "declarations": list(names), "count": len(names),
                "modules": ["M"], "evidence": evidence or {}, "successors": [], "evidence_digest": key * 16}

    def compared(key, *questions):
        return {"key": key, "execution": {"status": "completed"}, "inputs": {"a": {"revision": "r1"}, "b": {"revision": "r2"}},
                "classes": {"M0": 10, "M1": 2, "M2": 0, "M3": 1}, "additions": 3, "coverage": {"unresolved": len(questions)},
                "refused": [], "questions": list(questions)}
    pot, kettle, stove = (question("a", "Lexicographer", "migration_evidence_missing", "Cascade.Pan.holds"),
                          question("b", "Formalizer", "recovery_chain_broken", "Cascade.Pan.full"),
                          question("c", "Migration Assistant", "build_failed", "Cascade.Stove.heats", "Cascade.Stove.warms"))
    serve("six", changed, since=compared("cmp1", pot, kettle, stove))
    ka, kb, kc = ("Q-" + c * 16 for c in "abc")
    for tool in ("commission_status", "lab_status"):
        q = (await call(tool, participant_id="lead", **eng)).get("questions") or {}
        ok(q.get("unsettled") == 3 and any("lexicographer" in x and "Cascade.Pan.holds" in x for x in q["questions"]), f"{tool} shows what is unsettled", q)
        ok("questions" not in await call(tool, participant_id="lead", **who), f"{tool}: main's questions are not a mathematical commission's")
    ok("questions" not in await call("lab_status", participant_id=critic, **eng), "nor a specialist's")
    b = await A.session_brief("CE-90")
    ok(b["packet"]["key"] == ka and b["packet"]["dispatch"]["issue"]["purpose"] == ka, "what the session hook injects", b)
    r = await call("commission_open", commission="CE-91", title="engineering", text="More.", continues="CE-90")
    b = await A.session_brief("CE-91")
    ok("CE-90" not in str(b) and "quiet" not in b, "and nothing of the commission it continues", b)
    heard, A.U.last_calls = A.U.last_calls, lambda: {}
    b = await A.session_brief("CE-91")
    A.U.last_calls = heard
    ok(b["quiet"]["commissions"] == [R.canonical(who["commission"]), "CE-90"], "the open commissions nobody has worked in for a day", b)
    ok("questions" not in await A.session_brief(who["commission"]), "and nothing of it to a mathematical commission")
    p = await call("residual_questions", key=ka, **eng)
    ok(p["dispatch"]["issue"]["role"] == "lexicographer" and "Stated" in p["declarations"][0]["now"] and ka in p["dispatch"]["tell_it"], "one with its evidence and its brief", p)
    ok("REFUSED" in str(await call("residual_questions", key=ka, **who)), "outside the view there is no such question")
    issue_q = lambda role, key, **kw: call("participant_issue", role=role, purpose=f"Question {key}", **{**eng, **kw})  # noqa: E731
    ok("asks for the lexicographer" in str(await issue_q("critic", ka)), "the wrong specialist is refused")
    one = (await issue_q("lexicographer", ka))["participant_id"]
    ok("already sent" in str(await issue_q("lexicographer", ka)), "and a second one")
    q = (await call("lab_status", **eng))["questions"]
    ok(q["awaiting_a_specialist"] == 2 and q["unsettled"] == 3, "sent, it stays visible and is not offered again", q)
    back = lambda who_, key, response, disposition="open", **kw: call("question_answer", participant_id=who_, key=key,  # noqa: E731
                                                                      response=response, disposition=disposition, **{**eng, **kw})
    r = await back(one, ka, "deterministic remedy", "settled")
    ok(r["disposition"] == "settled" and r["recorded"] == {"response": "deterministic remedy", "disposition": "settled"}, "an answer is two labels", r)
    ok((await back(one, ka, "deterministic remedy", "settled")).get("replayed"), "and is taken once")
    ok("REFUSED" in str(await back(one, ka, "It is a renaming.", "settled")) and "REFUSED" in str(await back(one, ka, "premise disputed", "done")), "a sentence is not one of them")
    ok("REFUSED" in str(await back(one, ka, "premise disputed", text="why")), "nor is there anywhere to put it")
    form = (await issue_q("formalizer", kb))["participant_id"]
    ok("REFUSED" in str(await back(form, ka, "premise disputed")), "only the participant sent for a question answers it")
    r = await back(form, kb, "judgment-dependent", refer="critic")
    ok(r["asks"] == "critic", "a referral hands it on", r)
    crit = (await issue_q("critic", kb))["participant_id"]
    r = await back(crit, kb, "judgment-dependent", refer="formalizer")
    ok(r == {"question": kb, "state": "answered", "recorded": {"response": "judgment-dependent", "disposition": "open"}, "disposition": "open"},
       "but never back, and a judgment settles nothing by itself", r)
    mig = (await issue_q("migration-assistant", kc))["participant_id"]
    r = await back(mig, kc, "premise disputed")
    ok(r["disposition"] == "open", "a disputed premise leaves it open", r)
    again = [question("d", "Lexicographer", "migration_evidence_missing", "Cascade.Pan.Pot"), question("e", "Migration Assistant", "build_failed", "Cascade.Stove.heats")]
    serve("seven", changed, since=compared("cmp2", pot, *again))
    q = await call("residual_questions", **eng)
    ok([ka in str(q), kb in str(q), kc in str(q), "Q-" + "e" * 16 in str(q)] == [False, True, False, True],
       "a settled one is not raised again on the same evidence; other evidence supersedes", q)
    here = {"detail": {"candidates": [{"name": "Cascade.Pan.holds"}, {"name": "Cascade.Pan.full"}]}}
    gone = {"detail": {"proposed": {"name": "Cascade.Pan.vanished"}}}
    kept = [{"kind": "migration_evidence_missing", "count": 1, "declarations": [n], "evidence": x}
            for n, x in (("Cascade.Pan.holds", here), ("Cascade.Pan.vanished", gone), ("Cascade.Pan.holds", gone))]
    corpus = A.Q.F.load()[0]
    ok([A.Q._stands(x, corpus) for x in kept] == [True, False, False], "a declaration that is still there is no question; one that is not, or has another successor, is", kept)
    lex2 = (await issue_q("lexicographer", "Q-" + "d" * 16))["participant_id"]
    await back(lex2, "Q-" + "d" * 16, "deterministic remedy", "settled")
    r = await call("residual_questions", report=True, **eng)
    e = r["since_the_last_edition"]
    ok(e["edition"] == "1.0.0" and e["revision"] == "rev-seven" and e["classes"]["M3"] == 1, "the corpus against the last edition, stamped with both", e)
    ok(r["questions"]["all"] == 5 and r["questions"]["disposition"] == {"open": 2, "settled": 2, "superseded": 1} and len(r["judgments"]) == 2
       and r["by_application"]["integration"]["settled_mechanically"] == 26, "every question is counted once", r["questions"])

    await reading_checks(m)


asyncio.run(main())
says = []
for held in ({}, {"corpus_commit": "c" * 40}):
    with patch.object(C, "versions", lambda: {"cascade": {"active_release": "1", "releases": {"1": {"source": "E"}}}, "foundations": {"E": held}}):
        says += [OR._since(t) for t in ("foundation", "research")]
ok(says == ["in the adopted release 1", "added since the adopted release 1", "in the adopted release 1", "developing; the adopted release 1 holds the corpus of " + "c" * 40],
   "nothing is called new since a release that holds a corpus", says)
print(f"\n{passed} passed, {failed} failed")
sys.exit(bool(failed))
