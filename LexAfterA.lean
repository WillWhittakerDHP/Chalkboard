import CascadeMemory.Agreement.Rejoining.CutFamilies
import CascadeMemory.Agreement.Rejoining.ListedReconstruction
import CascadeMemory.Agreement.Rejoining.RealizablePart

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let under (p : Name) := env.constants.fold (fun a n _ => if p.isPrefixOf n && !n.isInternalDetail then n :: a else a) []
  logInfo m!"old: {under `Cascade.Assembly.Reconstruction}"
  logInfo m!"new: {under `Cascade.Agreement.Rejoining.Reconstruction.Fibre}"
  logInfo m!"old aliases: {(getAliases env `Cascade.Assembly.Reconstruction.Side false)}"

open Cascade.Agreement.Rejoining.Reconstruction in
#check Fibre.amalg_iff_closed
namespace Cascade.Agreement.Rejoining
#check Reconstruction.Fibre.Side.ins
#synth DecidableEq Reconstruction.Fibre.Side
end Cascade.Agreement.Rejoining
