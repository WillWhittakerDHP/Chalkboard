import CascadeMemory.Inquiry.Schema.Residual
import CascadeMemory.Inquiry.Schema.Silence
import CascadeMemory.Choice.Transversal.SufficiencyQueries
import CascadeMemory.Choice.Transversal.Covers
import CascadeMemory.State.Observation.ForgettingWords
open Lean
run_cmd do
  let env ← getEnv
  for m in [`CascadeMemory.Inquiry.Issues.MentionSome,`CascadeMemory.Inquiry.Schema.Resolves,`CascadeMemory.Inquiry.Schema.Silence,`CascadeMemory.Inquiry.Schema.Residual,`CascadeMemory.Choice.Transversal.SufficiencyQueries,`CascadeMemory.Choice.Transversal.Covers,`CascadeMemory.State.Observation.ForgettingWords] do
    let some i := env.getModuleIdx? m | continue
    for n in env.header.moduleData[i.toNat]!.constNames do
      if n.isInternalDetail || (n.toString.splitOn "_private").length > 1 then continue
      let some c := env.find? n | continue
      let ax ← Elab.Command.liftCoreM (collectAxioms n)
      IO.println s!"{n} {c.type.hash} {if c.isTheorem then 0 else ((c.value?).map (·.hash)).getD 0} {ax.contains ``sorryAx}"
