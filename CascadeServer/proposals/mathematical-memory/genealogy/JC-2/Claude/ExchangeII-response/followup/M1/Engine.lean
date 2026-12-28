import Mathlib
/-! Need/supply matcher.  Index, rank, and try links; Lean decides.  Nothing here names a particular result. -/
open Lean Meta Elab Tactic
namespace M1

abbrev Feat := Std.HashMap Name Float

/-- Modules counted as "ours" (their definitions are unfolded when features are taken; their theorems are supplies). -/
def ownModule (m : Name) : Bool :=
  !(#[`Mathlib, `Lean, `Init, `Std, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph, `LeanSearchClient, `Lake,
     `Engine, `Cli].contains m.getRoot)

def ownIdx (env : Environment) : Array Bool := env.header.moduleNames.map ownModule
def isOwn (env : Environment) (own : Array Bool) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with | some i => own[i.toNat]! | none => true

/-- Constants met in the definition of `c`, unfolding our own definitions to depth `d`, each step weighing 0.6. -/
partial def closure (env : Environment) (own : Array Bool) (memo : IO.Ref (Std.HashMap (Name × Nat) Feat)) (c : Name) (d : Nat) :
    IO Feat := do
  if let some r := (← memo.get)[(c, d)]? then return r
  let mut r : Feat := {(c, 1.0)}
  if d > 0 && isOwn env own c then
    if let some (.defnInfo i) := env.find? c then
      for c' in i.value.getUsedConstants do
        if c' != c then
          for (k, w) in ← closure env own memo c' (d-1) do
            if (r[k]?.getD 0) < 0.6*w then r := r.insert k (0.6*w)
  memo.modify (·.insert (c, d) r)
  return r

structure Ctx where
  env : Environment
  own : Array Bool
  memo : IO.Ref (Std.HashMap (Name × Nat) Feat)

def feats (cx : Ctx) (es : Array Expr) : IO Feat := do
  let mut r : Feat := {}
  for e in es do for c in e.getUsedConstants do
    for (k, w) in ← closure cx.env cx.own cx.memo c 3 do
      if (r[k]?.getD 0) < w then r := r.insert k w
  return r

/-- Binder types and conclusion; passes a leading `∃ c, ∀ …`. -/
partial def split : Expr → Array Expr → Array Expr × Expr
  | .forallE _ t b _, a => split b (a.push t)
  | .mdata _ e, a => split e a
  | e, a => match e with
    | .app (.app (.const ``Exists _) t) (.lam _ _ b _) => if b.isForall then split b (a.push t) else (a, e)
    | _ => (a, e)

structure Sup where
  name : Name
  mod : Name
  concl : Feat
  hyps : Feat
deriving Inhabited

/-- Postings of feature weights, times rarity, with norms. -/
structure Post where
  idf : Std.HashMap Name Float
  post : Std.HashMap Name (Array (Nat × Float))
  norm : Array Float

def Post.mk' (fs : Array Feat) : Post := Id.run do
  let mut post : Std.HashMap Name (Array (Nat × Float)) := {}
  for h : i in [0:fs.size] do for (k, w) in fs[i] do post := post.alter k fun o => some ((o.getD #[]).push (i, w))
  let mut idf : Std.HashMap Name Float := {}
  for (k, l) in post do idf := idf.insert k (Float.log ((fs.size.toFloat + 1) / (l.size.toFloat + 1)))
  let norm := fs.map fun f => (f.fold (fun s k w => s + (w * idf[k]!)^2) 0.0).sqrt
  return ⟨idf, post, norm⟩

def Post.score (p : Post) (n : Nat) (f : Feat) : Array Float := Id.run do
  let mut r := Array.replicate n 0.0
  let mut nf := 0.0
  for (k, w) in f do
    if let some i := p.idf[k]? then
      nf := nf + (w * i)^2
      if i > 1.5 then for (j, w') in p.post[k]! do r := r.modify j (· + w * w' * i * i)
    else nf := nf + (w * 9)^2
  let nn := nf.sqrt
  return r.mapIdx fun j s => if s == 0 then 0 else s / (nn * p.norm[j]!)

structure Index where
  cx : Ctx
  sups : Array Sup
  concl : Post
  hyps : Post

def badName (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || isPrivateName n || n.hasMacroScopes || isNoConfusion env n ||
  (match n with | .str _ s => s ∈ ["injEq", "inj", "sizeOf_spec", "ext_iff", "congr_simp", "noConfusion", "eta"] || s.startsWith "eq_" && ((s.drop 3).all Char.isDigit) || s == "eq_def" | _ => false)

/-- Theorem names of the modules selected by `sel`. -/
def supplyNames (env : Environment) (sel : Name → Bool) : Array Name := Id.run do
  let mut r := #[]
  for h : i in [0:env.header.moduleNames.size] do
    if ownModule env.header.moduleNames[i] && sel env.header.moduleNames[i] then
      for c in env.header.moduleData[i]!.constNames do
        if !badName env c then if let some (.thmInfo _) := env.find? c then r := r.push c
  return r

def mkIndex (sel : Name → Bool) (drop : Name → Bool := fun _ => false) : MetaM Index := do
  let env ← getEnv
  let cx : Ctx := ⟨env, ownIdx env, ← IO.mkRef {}⟩
  let mut sups := #[]
  for n in supplyNames env sel do
    if drop n then continue
    let some i := env.find? n | continue
    let (hs, c) := split i.type #[]
    let f ← feats cx #[c]
    let m := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
    sups := sups.push ⟨n, m, f, ← feats cx hs⟩
  return ⟨cx, sups, .mk' (sups.map (·.concl)), .mk' (sups.map (·.hyps))⟩

def rankSplit (ix : Index) (hs : Array Expr) (c : Expr) : IO (Array (Float × Name)) := do
  let n := ix.sups.size
  let a := ix.concl.score n (← feats ix.cx #[c])
  let b := ix.hyps.score n (← feats ix.cx hs)
  let mut r := #[]
  for h : i in [0:n] do
    let s := 0.75 * a[i]! + 0.25 * b[i]!
    if a[i]! > 0 then r := r.push (s, ix.sups[i]!.name)
  return r.qsort fun a b => a.1 > b.1

def rank (ix : Index) (need : Expr) : IO (Array (Float × Name)) := do
  let (hs, c) := split need #[]
  rankSplit ix hs c

/-! ## Trying a link -/

def limited {α} (hb : Nat) (x : TermElabM α) : TermElabM (Option α) := do
  let s ← saveState
  try
    let r ← tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000, maxRecDepth := 1000 }) <|
      withCurrHeartbeats do some <$> x) (fun _ => pure none)
    if r.isNone then s.restore
    return r
  catch _ => s.restore; return none

def runTac (g : MVarId) (t : TSyntax `tactic) : TermElabM (List MVarId) :=
  Term.withDeclName `_M1 <| Term.withoutErrToSorry do
    let l ← Tactic.run g (Tactic.withoutRecover (evalTactic t))
    if (← instantiateMVars (mkMVar g)).hasSorry then throwError "sorry"
    return l

/-- Close `g` completely by routine means, or leave it. -/
def close (g : MVarId) (hb : Nat) : TermElabM Bool := do
  if ← g.isAssigned then return true
  let ts ← g.withContext do return #[← `(tactic| assumption), ← `(tactic| trivial), ← `(tactic| solve_by_elim), ← `(tactic| omega),
    ← `(tactic| (simp_all; done)), ← `(tactic| (intros; positivity)), ← `(tactic| (intros; nlinarith))]
  for t in ts do
    if let some true ← limited hb (do let l ← runTac g t; if l.isEmpty then return true else throwError "left") then return true
  return false

/-- Introduce everything; open `∃`/`∧` in hypotheses; supply `Fintype` from `Finite`; leading `∃ n : ℕ` before a `∀` gets 1. -/
partial def prepare (g : MVarId) : TermElabM MVarId := do
  let (_, g) ← g.intros
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    match t.getAppFnArgs with
    | (``Exists, #[α, .lam _ _ b _]) =>
      if b.isForall && α.isConstOf ``Nat then
        let r ← mkFreshExprMVar (b.instantiate1 (mkNatLit 1))
        g.assign (mkApp4 (mkConst ``Exists.intro [1]) α t.appArg! (mkNatLit 1) r)
        return ← prepare r.mvarId!
    | _ => pure ()
    let mut g := g
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``Finite 1 then
        g ← (g.withContext do
          try
            let v ← mkAppOptM ``Fintype.ofFinite #[ty.appArg!, some d.toExpr]
            let g' ← g.assert `inst (← inferType v) v
            return (← g'.intro1).2
          catch _ => return g)
    openHyps g
where
  openHyps (g : MVarId) : TermElabM MVarId := g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars d.type)
      if ty.isAppOf ``Exists || ty.isAppOf ``And then
        let r ← try some <$> g.cases d.fvarId catch _ => pure none
        if let some #[s] := r then return ← openHyps s.mvarId
    return g

/-- Data arguments left open: a local of that type, or `univ`. -/
def fillData (ms : Array Expr) : TermElabM Unit := do
  let sorts ← ms.filterM fun m => return (← whnfR (← inferType m)).isSort
  let rest ← ms.filterM fun m => return !(← whnfR (← inferType m)).isSort
  let mut used : Array Expr := #[]
  for m in ms do used := used.push (← instantiateMVars m)
  for m in rest ++ sorts do
    let m' ← instantiateMVars m
    unless m'.isMVar do continue
    let ty ← instantiateMVars (← inferType m')
    if ← isProp ty then continue
    let mut done := false
    if (← isClass? ty).isSome then
      if let some v ← (try synthInstance? ty catch _ => pure none) then
        if ← isDefEq m' v then done := true
    if done then continue
    let ls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
    let ls := ls.filter (!used.contains ·.toExpr) ++ ls.filter (used.contains ·.toExpr)
    used := used
    for d in ls do
      if ← (withNewMCtxDepth (allowLevelAssignments := false) (isDefEq d.type ty) <||> pure false) then
        if ← isDefEq m' d.toExpr then done := true; used := used.push d.toExpr; break
    if done then continue
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if ← isProp d.type then continue
      if ← isDefEq (← inferType m') d.type then
        if ← isDefEq m' d.toExpr then done := true; used := used.push d.toExpr; break
    if done then continue
    let u := match ty.getAppFnArgs with
      | (``Finset, #[β]) => some (``Finset.univ, #[some β, none]) | (``Set, #[β]) => some (``Set.univ, #[some β]) | _ => none
    if let some (u, as) := u then
      try discard <| isDefEq m' (← mkAppOptM u as) catch _ => pure ()

inductive Way | exact | apply | witness | iffRw deriving Repr, BEq

def Way.str : Way → String | .exact => "exact" | .apply => "apply" | .witness => "witness" | .iffRw => "iff"

structure Try where
  way : Way
  premises : Nat := 0
  closed : Nat := 0
  left : Array MVarId := #[]
  sub : Array String := #[]

def propGoals (ms : Array Expr) : MetaM (Array MVarId × Bool) := do
  let mut r := #[]; let mut dataLeft := false
  for m in ms do
    let m' ← instantiateMVars m
    if m'.isMVar then
      if ← isProp (← inferType m') then r := r.push m'.mvarId! else dataLeft := true
  return (r, dataLeft)

def closeAll (gs : Array MVarId) (hb : Nat) : TermElabM (Array MVarId) := do
  let mut left := #[]
  for g in gs do
    unless ← g.isAssigned do
      unless ← close g hb do left := left.push g
  return left

partial def conjuncts (e : Expr) : Array Expr := match e.getAppFnArgs with
  | (``And, #[a, b]) => conjuncts a ++ conjuncts b | _ => #[e]

/-- The data the supply was used at. -/
def showSub (ms : Array Expr) : MetaM (Array String) := do
  let mut r := #[]
  for m in ms do
    let ty ← inferType m
    if (← isProp ty) || (← isClass? ty).isSome then continue
    r := r.push ((toString (← ppExpr (← instantiateMVars m))).replace "\n" " ")
  return r

/-- One supply against one prepared goal. -/
def tryLinkE (g : MVarId) (c : Expr) (hb : Nat) : TermElabM (Option Try) := g.withContext do
  let ty ← inferType c
  let goal ← instantiateMVars (← g.getType)
  -- 1. the conclusion is the goal
  let r ← limited (hb*4) do
    let (ms, _, con) ← forallMetaTelescope ty
    let mut ok ← isDefEq con goal
    let mut ms := ms; let mut con := con
    if !ok then
      let (ms', _, con') ← forallMetaTelescopeReducing ty
      ms := ms'; con := con'
      ok ← isDefEq con goal
    unless ok do throwError "no"
    fillData ms
    let (ps, d) ← propGoals ms
    if d then throwError "data"
    let left ← closeAll ps hb
    g.assign (← instantiateMVars (mkAppN c ms))
    return { way := .apply, premises := ps.size, closed := ps.size - left.size, left, sub := ← showSub ms }
  if r.isSome then return r
  -- 1'. the conclusion is an equivalence with the goal on one side
  let r ← limited (hb*4) do
    let (ms, _, con) ← forallMetaTelescope ty
    let (``Iff, #[a, b]) := con.getAppFnArgs | throwError "no"
    if a.getAppFn.isMVar || b.getAppFn.isMVar then throwError "no"
    let fwd ← if ← isDefEq a goal then pure false else if ← isDefEq b goal then pure true else throwError "no"
    fillData ms
    let other ← mkFreshExprMVar (if fwd then a else b)
    g.assign (← mkAppM (if fwd then ``Iff.mp else ``Iff.mpr) #[mkAppN c ms, other])
    let (ps, d) ← propGoals ms
    if d then throwError "data"
    let left ← closeAll (ps.push other.mvarId!) hb
    return { way := .iffRw, premises := ps.size + 1, closed := ps.size + 1 - left.size, left, sub := ← showSub ms }
  if r.isSome then return r
  -- 2. both are existence statements with witnesses of one type
  let some (α, _) := (match goal.getAppFnArgs with | (``Exists, #[a, p]) => some (a, p) | _ => none) | return none
  limited (hb*6) do
    let (ms, _, con) ← forallMetaTelescope ty
    let con ← instantiateMVars con
    let (``Exists, #[β, q]) := con.getAppFnArgs | throwError "no"
    unless ← isDefEq α β do throwError "no"
    -- substitution from a shared clause, if there is one
    let q0 := (← instantiateMVars q)
    withLocalDeclD `w α fun w => do
      let cs := conjuncts (q0.beta #[w]); let gs := conjuncts (goal.appArg!.beta #[w])
      for a in cs do for b in gs do
        if a.getAppFn.isConst && a.getAppFn.constName? == b.getAppFn.constName? && !(a.isAppOf ``LE.le) then
          discard <| (isDefEq a b <||> pure false)
    fillData ms
    let (ps, d) ← propGoals ms
    if d then throwError "data"
    let q ← instantiateMVars q
    let imp ← withLocalDeclD `w α fun w => do mkForallFVars #[w] (← mkArrow (q.beta #[w]) (goal.appArg!.beta #[w]))
    let k ← mkFreshExprMVar imp
    let pf ← mkAppM ``Exists.imp #[k, mkAppN c ms]
    unless ← isDefEq (← inferType pf) goal do throwError "no"
    g.assign pf
    let mut (_, k') ← k.mvarId!.intros
    k' ← prepare.openHyps k'
    let ks ← runTac k' (← `(tactic| (repeat' (with_reducible apply And.intro))))
    let left ← closeAll (ps ++ ks.toArray) hb
    return { way := .witness, premises := ps.size + ks.length, closed := ps.size + ks.length - left.size, left, sub := ← showSub ms }

def tryLink (g : MVarId) (T : Name) (hb : Nat) : TermElabM (Option Try) := do
  tryLinkE g (← mkConstWithFreshMVarLevels T) hb

/-- Rank supplies against an open goal in its context. -/
def rankGoal (ix : Index) (g : MVarId) : TermElabM (Array (Float × Name)) := g.withContext do
  let mut hs := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then if ← isProp d.type then hs := hs.push (← instantiateMVars d.type)
  rankSplit ix hs (← instantiateMVars (← g.getType))

/-- Try to finish each open goal with one further supply (all premises routine), or two: `depth`. -/
partial def chain (ix : Index) (k hb depth : Nat) (g : MVarId) : TermElabM (Option (Array Name)) := do
  let g₀ := g
  let st₀ ← saveState
  let (_, g) ← g₀.intros
  let g ← prepare.openHyps g
  let r ← rankGoal ix g
  let intro := g != g₀
  st₀.restore
  for (_, n) in r[:k] do for early in (if intro then [true, false] else [true]) do
    let st ← saveState
    let g ← if early then pure g₀ else do prepare.openHyps (← g₀.intros).2
    match ← tryLink g n hb with
    | none => st.restore
    | some t =>
      if t.left.isEmpty then return some #[n]
      if depth > 1 && t.left.size ≤ 2 then
        let mut names := #[n]; let mut ok := true
        for h in t.left do
          match ← chain ix k hb (depth-1) h with
          | some l => names := names ++ l
          | none => ok := false; break
        if ok then return some names
      st.restore
  return none

/-- The kernel's verdict on a finished link: no sorry, no open part, accepted as a declaration; and its axioms. -/
def kernelOk (N pf : Expr) : TermElabM Bool := do
  let pf ← instantiateMVars pf
  if pf.hasSorry || pf.hasExprMVar then return false
  let e ← getEnv
  try
    let nm := `_M1.link
    let pf ← instantiateMVars (← Term.levelMVarToParam pf)
    let N ← instantiateMVars N
    let ps := (collectLevelParams (collectLevelParams {} pf) N).params.toList
    addDecl (.thmDecl { name := nm, levelParams := ps, type := N, value := pf })
    let ax ← collectAxioms nm
    setEnv e
    return ax.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound])
  catch _ => setEnv e; return false

/-- Is `a → b` closed by feeding `a`?  Used in both directions to tell an implication from an equivalence. -/
def implies (a b : Expr) (hb : Nat) : TermElabM Bool := do
  let r ← limited (hb*6) do
    withLocalDeclD `h a fun _ => do
      let g ← mkFreshExprMVar b
      let (_, g') ← g.mvarId!.intros
      let l ← runTac g' (← `(tactic| first | assumption | solve_by_elim | (simp_all; done)))
      return l.isEmpty
  return r.getD false

def ppGoal1 (g : MVarId) : MetaM String := do
  g.withContext do return ((toString (← ppExpr (← instantiateMVars (← g.getType)))).replace "\n" " ")

/-- Statement text of a `Wanted`-like structure constant or of a `Prop` definition. -/
def needStatement (n : Name) : MetaM Expr := do
  let i ← getConstInfo n
  let v := i.value!
  if (← inferType v).isProp then return v
  whnfR (← mkAppM (i.type.getAppFn.constName! ++ `statement) #[v]) >>= fun e => do
    if e.isAppOf (i.type.getAppFn.constName! ++ `statement) then return v.getAppArgs.back! else return e

/-- `link T₁ T₂ …`: replay of a proposal: the first supply against the goal, the others against what is left. -/
elab "link" "[" ns:ident,* "]" : tactic => do
  let ns ← ns.getElems.mapM fun n => realizeGlobalConstNoOverload n
  let g ← getMainGoal
  let g ← (prepare g : TermElabM _)
  let mut left := #[g]
  for n in ns do
    let mut next := #[]
    for h in left do
      match ← (tryLink h n 20000 : TermElabM _) with
      | some t => next := next ++ t.left
      | none =>
        let st ← (saveState : TermElabM _)
        let h' ← (do prepare.openHyps (← h.intros).2 : TermElabM _)
        match ← (tryLink h' n 20000 : TermElabM _) with
        | some t => next := next ++ t.left
        | none => (st.restore : TermElabM _); next := next.push h
    left := next
  replaceMainGoal left.toList
end M1
