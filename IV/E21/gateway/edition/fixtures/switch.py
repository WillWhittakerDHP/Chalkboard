"""Local, synthetic edition switch tests. Gateway bodies stay unchanged. Do not dispatch tools."""
import asyncio, hashlib, json, os, sys, tempfile
from pathlib import Path
from collections import Counter

HERE = Path(__file__).resolve().parent
variant = sys.argv[1]
assert variant in {"parent", "candidate", "eager", "snapshot", "gw15/parent", "gw15/candidate"}
sys.path.insert(0, str(HERE / variant))
from repro import A, C, ED, F, I, fixture, x, y
z = "Cascade.Pan.Z"
C.foundation_identity = lambda name: dict(status="verified-build",build_id="B",release="r")
is_old = variant == "parent"
arm = None

def publish(root, key):
    (root/"next").symlink_to(root/"editions"/key)
    (root/"wanted-next").write_text(json.dumps({"key":key}))
    os.replace(root/"wanted-next", root/"wanted.json")
    os.replace(root/"next", root/"current")

def audit(event, args):
    global arm
    if arm and event=="open" and args[0]==arm[0]:
        root = arm[1]
        arm = None
        publish(root, "new")
    if event in ("socket.connect","socket.bind","subprocess.Popen","os.system"):
        raise AssertionError(event)
sys.addaudithook(audit)

def setup(root, key, name, graph):
    d=root/"editions"/key
    f=d/"facts"
    f.mkdir(parents=True)
    (d/"EDITION.json").write_text(json.dumps(dict(schema=ED.SCHEMA,foundation_build="B",
          revision="rev-"+key, built_at=key, stages={"graph":{"code":key, **({} if graph else {"failed":"no dump"})}})))
    # X is adopted, the two researchers that use X and are used by Q change between editions.
    callers = [name+"1", name+"2"]
    rows=[fixture.row(x,"definition",tier="foundation",module="Cascade.Pan.Basic",file="Cascade/Pan/Basic.lean"),
          *[fixture.row(n,proof=[x]) for n in callers],fixture.row("Cascade.Pan.Q",proof=callers)]
    raw={"facts.jsonl":"".join(json.dumps(r)+"\n" for r in rows),"wanted.json":"{}"}
    for k,v in raw.items(): (f/k).write_text(v)
    (f/"FACTS.json").write_text(json.dumps(dict(schema=F.SCHEMA,files={
        k:hashlib.sha256(v.encode()).hexdigest() for k,v in raw.items()})))
    if graph: fixture.publish_graph(d,rows)

def release(root,mode):
    C.DIRECTORY=root/"index"
    C.FOUNDATIONS=root/"foundations"
    idx=C.DIRECTORY/"B"/"declarations.jsonl"
    idx.parent.mkdir(parents=True)
    decl=dict(name=x if mode!="miss" else "Cascade.Other",module="Cascade.Pan.Basic",kind="def",package="cascade-local")
    raw=json.dumps(decl)+"\n"
    idx.write_text(raw)
    if mode=="index":
        refs=idx.parent/"refs"
        refs.mkdir()
        (refs/"references.jsonl").write_text(raw)
        (refs/"modules.json").write_text(json.dumps([decl["module"]]))
        (refs/"META.json").write_text(json.dumps(dict(schema=I.REF_SCHEMA,build_id="B",release="r",
                               references_sha256=hashlib.sha256(raw.encode()).hexdigest())))
    return idx

async def case(window, route, graph, transitive=False, warm=False):
    global arm
    mode = route if route in ("index","probe") else "miss"
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        root=Path(tmp)
        os.environ['CASCADE_CORPUS_DIR']=str(root)
        setup(root,"old",y,True)
        setup(root,"new",z,graph)
        idx=release(root,mode)
        async def probe(ident,code,timeout=900):
            global arm
            assert mode=="probe" and timeout==1800
            if arm and arm[0]=="probe":
                arm=None
                publish(root,"new")
            return dict(used_by=[],own_constants=1),0,{}
        I._probe=probe
        async def read():
            if route=="inspect":
                return (await A.inspect_definition(x))["corpus"]
            direction = "uses" if route=="uses" else "used_by"
            name = "Cascade.Pan.Q" if route=="uses" else x
            r=await A.trace_dependencies(name,direction,transitive=transitive,limit=1)
            if mode=="miss":
                assert r["answered_from"]=="corpus" and "scope" not in r
                return r
            assert r["answered_from"]==mode and r["used_by"]==[] and r["count"]==0
            return r["corpus"]
        publish(root,"old")
        if warm:
            first=await read()
            assert first["from"]["edition"]=="old"
        target = root/"editions"/"old"/"facts"/"facts.jsonl" if window=="load" else ("probe" if mode=="probe" else idx)
        arm=(str(target),root)
        during=await read()
        assert arm is None and ED.key()=="new"
        after=await read()
        publish(root,"old")
        before=await read()
        assert before["from"]["edition"]=="old" and after["from"]["edition"]=="new"
        if warm: assert before==first
        def data(t): return {k:v for k,v in t.items() if k!="from"}
        def stamp(t):
            return {k:v for k,v in t["from"].items() if k not in ("current","why")}
        def names(t):
            if route=="inspect": return t["used_in_proofs_of"]
            return [r["name"] for r in t["uses" if route=="uses" else "used_by"]]
        for t,n in [(before,y),(after,z)]:
            expected = [n+"1", n+"2"] if route=="inspect" else [n+"1"]
            assert names(t)==expected
            if route!="inspect":
                assert t["count"]==2+int(transitive) and t["truncated"]
                if not is_old: assert t["complete"]==(n==y or graph)
            elif not is_old: assert ("users_not_complete" in t)==(n==z and not graph)
        matches = [k for k,t in [("old",before),("new",after)] if data(t)==data(during)]
        assert len(matches)==1
        coherent = any(stamp(during)==stamp(t) and data(during)==data(t) for t in (before,after))
        return dict(window=window,route=route,graph=graph,transitive=transitive,warm=warm,
            coherent=coherent,body=matches[0],label=during["from"]["edition"],current=during["from"]["current"],
            before=before,during=during,after=after)

async def main():
    out=[]
    for window in ("release","load"):
        for route in ("miss","index","probe","uses","inspect"):
            for graph in (True,False):
                for transitive in ([False] if route=="inspect" else [False,True]):
                    for warm in ([False,True] if window=="release" else [False]):
                        out.append(await case(window,route,graph,transitive,warm))
    (HERE/"logs"/(variant.replace("/","-")+"-switch.json")).write_text(json.dumps(out,indent=1)+"\n")
    print(variant, (HERE/variant/"SHA").read_text().strip())
    for key,count in Counter((r["window"],r["route"],r["body"],r["label"],r["current"],r["coherent"]) for r in out).items():
        w,r,b,l,c,ok=key
        print(w,r,count,"body",b,"stamp",l,"current",c,"coherent" if ok else "MIXED")
    print(sum(not r["coherent"] for r in out),"mixed of",len(out))
asyncio.run(main())
