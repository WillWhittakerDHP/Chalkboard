import CompareB
/-! Each restatement is the original proposition: every original type is proved by the restatement alone. -/
open Lean Elab Command Meta Tactic
def table : List (Name × Name) :=
 let A := `Cascade.Inquiry.DisturbingTests.AdaptivePlans; let T := `Cascade.Choice.Transversal
 let D := `Cascade.Choice.Describability; let O := `Cascade.Support.Resolution.ObstructionCatalogue
 let S := `Cascade.Settling; let R := `Cascade.Inquiry.Schema.Bridge; let M := `Cascade.Inquiry.Issues.MentionSome
 let same (p : Name) (l : List Name) := l.map fun n => (p ++ n, `B4.Compare ++ n.componentsRev.head!)
 same A [`lasting_partIssue, `mem_lasting_partIssue_iff, `Model.exists_lasting_partIssue_iff_pairs, `Model.exists_lasting_partIssue_length_le, `Covered.not_preserved] ++
 same M [`mentionSome_graph, `resolves_iff_cells_partIssue, `mentionSome_down] ++
 same (R ++ `Rel) [`allResolve_iff_partIssue, `allResolve_iff_resolves_of_exact, `allResolve_withSilence_iff] ++
 same (R ++ `Residual) [`allResolve_iff_resolves_pair, `resolves_pair_iff_allResolve_cells, `needed_iff_cells, `rneeded_graph_iff] ++
 same T [`sufficient_partIssue_iff, `isUpperSet_iff_exists_sufficient, `isUpperSet_iff_exists_sufficient_tests, `sufficient_iff_confusedPairs, `sufficient_isNone_iff_cover, `sufficient_records_iff, `exists_report_zero_iff_cover, `Allowance.settleable_iff_exists_splitOnRoute] ++
 [(T ++ `Greedy.exists_sufficient_append, `B4.Compare.greedy_exists_sufficient_append), (T ++ `Greedy.length_le_of_sufficient, `B4.Compare.greedy_length_le_of_sufficient)] ++
 same D [`maximal_insufficient_eq_agree, `onlyTogether_not_describable, `not_settleable_indicators, `Examples.DuplicatedCase.settleable_one_iff] ++
 same O [`graph_obsBase_iff, `graph_obsExcludes_iff, `graph_obs_eq_pair, `resolves_iff_hits, `perResponse_eq_obstruction] ++
 same S [`Remedies.settleableOn_of_recurs, `residue_le_iff, `settleable_iff_no_obstruction, `residue_eq_zero_iff, `Obstructions.forall_not_settleableFrom_iff, `Remedies.Examples.SharedVersusSeparateTests.shared_polarity] ++
 [`Cascade.Inquiry.Issues.PartitionDecomposition.resolves_iff_inqImp, `Cascade.Inquiry.Issues.ResidualPairs.no_confused_iff_cells,
  `Cascade.Organization.Occupancy.LosingLinks.imposes_of_lasting, `Cascade.Organization.Occupancy.LosingLinks.lasting_of_all, `Cascade.State.Observation.ResetWords.exists_forgetting_class_iff,
  `Cascade.Support.Resolution.Examples.PairObstructions.pExcludes_iff_forall_obs, `Cascade.Inquiry.Issues.ObstructionBreaking.allBut_kWitnessed_iff,
  `Cascade.Inquiry.RestrictionFutures.Limits.AddedSituation.insert_criterion_needs_new, `Cascade.Family.Hull.ResponseSets.restrictions_decided_iff,
  `Cascade.Family.Hull.Limits.Restriction.hull_does_not_update].map fun n => (n, `B4.Compare ++ n.componentsRev.head!)
run_cmd liftTermElabM do
  let mut ok := 0
  for (o, m) in table do
    let i ← getConstInfo o; let j ← getConstInfo m
    if i.type == j.type then ok := ok + 1; continue
    -- otherwise: same up to the order of the arguments
    let good ← forallTelescope i.type fun xs b => do
      let (ys, _, c) ← forallMetaTelescope j.type
      if !(← withReducible (isDefEq c b)) then return false
      for y in ys do
        let y ← instantiateMVars y
        if y.isMVar then
          let t ← instantiateMVars (← inferType y)
          let mut f := false
          for x in xs do
            if !f && (← withReducible (isDefEq (← inferType x) t)) then y.mvarId!.assign x; f := true
          if !f then
            if (← isClass? t).isNone then return false
            match ← trySynthInstance t with
            | .some v => y.mvarId!.assign v
            | _ => return false
      return true
    if good then ok := ok + 1 else logInfo m!"DIFFERENT {o}\n{i.type}\n{j.type}"
  logInfo m!"{ok} of {table.length} restatements agree with the originals"
  let ax ← table.foldlM (init := #[]) fun s (_, m) => return (← collectAxioms m).foldl (fun s a => if s.contains a then s else s.push a) s
  logInfo m!"axioms used: {ax}"

-- the one that the matcher above does not see (its bound type variables come in another order)
example : ∀ {X A ι O : Type} [Nonempty A] {q : X → A} {t : ι → X → O} {Γ : Finset X} {l : List ι},
    type_of% (@Cascade.Choice.Transversal.Greedy.length_le_of_sufficient X A ι O _ q t Γ l) :=
  @fun X A ι O _ q t Γ l => @B4.Compare.greedy_length_le_of_sufficient X ι O A _ q t Γ l
