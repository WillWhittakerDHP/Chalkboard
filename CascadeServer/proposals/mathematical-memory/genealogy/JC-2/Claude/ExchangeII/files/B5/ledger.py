from src import *
m=dict(json.load(open('map.json')))
Q='Q'
# suffix: (theory lemma, today, reason, disposition)
R={
'lasting_partIssue':('shared_pi_iff','no','an instance of "a common value of a product is a common value of each coordinate"','subsume'),
'mentionSome_graph':('rfl','no','holds by unfolding; one of the two definitions is spare','retire'),
'resolves_iff_cells_partIssue':('forall_shared_cells_iff','no','function case of the cells lemma','subsume'),
'allResolve_iff_partIssue':('allResolve_iff + forall_shared_cells_iff','no','the cells lemma itself, for a relation; it should be the general statement','generalize'),
'allResolve_iff_resolves_of_exact':('allResolve_iff','yes','says when a relation may be replaced by a function; proof no longer needs selections','retain'),
'sufficient_partIssue_iff':('forall_shared_joint_iff','yes','the pairs criterion, used by nine others here; no lower-set lemma needed','retain'),
'mem_lasting_partIssue_iff':('shared_eq_iff_of','no','pairs lemma for the function "all later answers"','subsume'),
'resolves_iff_inqImp':('resolves_iff_cells + Shared.mono','uncertain','of interest only if implication of issues is wanted','relocate'),
'no_confused_iff_cells':('resolves_iff_cells','no','negated restatement of the cells lemma','subsume'),
'allResolve_iff_resolves_pair':('allResolve_iff','no','one line from the pairs form of the two definitions','subsume'),
'resolves_pair_iff_allResolve_cells':('allResolve_iff','no','reading a second test inside the cells of the first; general cells lemma covers it','subsume'),
'needed_iff_cells':('resolves_pair_iff_allResolve_cells','uncertain','conjunction of two cell statements','subsume'),
'rneeded_graph_iff':('allResolve_iff','no','relational definition agrees with the functional one on graphs; one definition would do','subsume'),
'LosingLinks.imposes_of_lasting':('course_map, commutes_cut, settlesPresent_iff','yes','an outside use; the induction on strategies is now a general lemma','decompose'),
'LosingLinks.lasting_of_all':('settles_lasting_preset_iff, run_losing','yes','an outside use','retain'),
'exists_forgetting_class_iff':('exists_list_cubic via exists_forgetting_cubic','no','fourth power replaced by (n-1)n^2, the same bound as for exact merging, which becomes its case f = id','replace'),
'graph_obsBase_iff':('minimal_not_shared_eq_iff, isObstruction_iff','yes','smallest failures are pairs with different answers; stated with Mathlib Minimal','re-express'),
'maximal_insufficient_eq_agree':('forall_shared_joint_iff','uncertain','short corollary of the pairs criterion','retain'),
'onlyTogether_not_describable':('forall_shared_joint_iff','uncertain','an example; needs no lemma on Describable','retain'),
'isUpperSet_iff_exists_sufficient':('from the version without a constant test','no','the version without a fixed first test implies it','subsume'),
'isUpperSet_iff_exists_sufficient_tests':('exists_separates_of_isUpperSet','yes','shows that nothing but upward closure can be said in general','retain'),
'sufficient_iff_confusedPairs':('forall_shared_joint_iff','uncertain','change of notation to unordered pairs, needed for counting','retain'),
'sufficient_isNone_iff_cover':('forall_shared_joint_iff','yes','set cover as a case','retain'),
'sufficient_records_iff':('marginals_fix_iff','no','now a case of a statement for every rational function and every family of marginals','generalize'),
'Model.exists_lasting_partIssue_iff_pairs':('same_course + exists_lasting_cubic','yes','criterion by pairs; no detour through downward-closed issues','rederive'),
'Model.exists_lasting_partIssue_length_le':('exists_list_cubic','no','n^4 replaced by (n-1)n^2','replace'),
'graph_obsExcludes_iff':('graph_obsBase_iff, excludes_iff','no','translation between two catalogues','subsume'),
'Greedy.exists_sufficient_append':('Greedy.exists_append','uncertain','fact on covers, applied','relocate'),
'Greedy.length_le_of_sufficient':('Greedy.length_le','yes','logarithmic bound; shorter proof without harmonic numbers','rederive'),
'pExcludes_iff_forall_obs':('graph_obsExcludes_iff, excludes_iff','no','translation between two catalogues','subsume'),
'graph_obs_eq_pair':('graph_obsExcludes_iff, shared_eq_iff','no','three names for: all pairs agree','subsume'),
'allBut_kWitnessed_iff':('shared_ne_iff','yes','no bound on the number of witnesses works for all questions','retain'),
'settleableOn_of_recurs':('Settled.dated','yes','bound for tests offered now and then','retain'),
'exists_report_zero_iff_cover':('settleable_iff only','uncertain','a set-cover fact without tests; test and access arguments are idle','specialize'),
'insert_criterion_needs_new':('shared_eq_iff','uncertain','two-point counterexample','retain'),
'residue_le_iff':('shared_orAmong, Settled.mono','uncertain','defining property of the residue','retain'),
'settleable_iff_no_obstruction':('settled_card_iff, Settled.shared_of_agree','yes','the main theorem on undisturbed tests; proof by induction on the set of tests','rederive'),
'residue_eq_zero_iff':('residue_le_iff, Settled.mono','uncertain','sanity check of the residue','retain'),
'resolves_iff_hits':('mem_iff_hits','yes','holds for every downward-closed issue','generalize'),
'forall_not_settleableFrom_iff':('not_wins_iff + wins_iff_exists_win','yes','greatest fixed point against winning in finitely many rounds','generalize'),
'allResolve_withSilence_iff':('allResolve_iff','yes','no outcome is itself an outcome','retain'),
'shared_polarity':('Settled.shared_of_agree','uncertain','example; the original proof kept except for the impossibility part','retain'),
'restrictions_decided_iff':('Shared.mono, shared_singleton','no','narrow equivalence','unresolved'),
'perResponse_eq_obstruction':('mem_iff_hits','uncertain','corollary of the hitting statement','subsume'),
'hull_does_not_update':('direct computation','uncertain','counterexample; proof essentially as in the original','retain'),
'mentionSome_down':('Shared.mono','yes','basic','rename'),
'Covered.not_preserved':('shared_eq_iff at two states','yes','a witness of two states replaces a detour through an adaptivity theorem','rederive'),
'settleable_iff_exists_splitOnRoute':('settleable_iff, direct induction','uncertain','which skeletons of strategies can be filled in','retain'),
'not_settleable_indicators':('Settled.mono','yes','lower bound on the number of tests','retain'),
'settleable_one_iff':('settleable_iff','uncertain','small example','retain'),
}
Dd={
'after':('recovered','B5.run; after_eq (rfl)','yes','a left fold','re-express'),
'lasting':('partial','only for single-valued questions: settles_lasting_preset_iff states it by quantifying over later lists','uncertain','no definition of its own in the theory; for general issues the original is kept','unresolved'),
'AllResolve':('recovered','allResolve_iff (cells of a relation)','uncertain','the quantifiers over answers add nothing to "any two situations that can give one outcome agree"','replace'),
'Dom':('original kept','not used by any proof here','no','Mathlib has domains of relations; needed only through selections','retire'),
'Fld':('original kept','unfolded in allResolve_iff only','no','an auxiliary of AllResolve','retire'),
'Selection':('original kept','not used by any proof here','no','sample theorems do not mention it','unresolved'),
'Resolves':('recovered','resolves_iff_factorsThrough (Mathlib FactorsThrough on a restriction)','no','Mathlib has it','re-express'),
'Issue':('original kept','theory uses predicates and Set (Set X)','no','an abbreviation','retire'),
'mentionSome':('recovered','B5.Shared; mem_mentionSome (rfl)','yes','the one basic notion; nonemptiness of Mathlib upperPolar','rename'),
'partIssue':('recovered','Shared (fun x a => q x = a); mem_partIssue (rfl)','no','case of the previous definition','subsume'),
}
out=['\t'.join('name status how added_hypotheses would_introduce_today reason proposed_disposition'.split())]
from collections import Counter
C=Counter(); used=set()
for n in names:
    if D[n]['kind']=='theorem':
        k=[k for k in R if n.endswith('.'+k)]; k=max(k,key=len); used.add(k); a=R[k]
        row=[n,'recovered','B5.Compare.'+m[n]+' from '+a[0],'none',a[1],a[2],a[3]]
    else:
        a=Dd[n.split('.')[-1]]; row=[n,a[0],a[1],'none',a[2],a[3],a[4]]
    C[row[1]]+=1; out.append('\t'.join(row))
open('LEDGER.tsv','w').write('\n'.join(out)+'\n'); print(C,len(out)-1,set(R)-used,Counter(r.split('\t')[4] for r in out[1:]),Counter(r.split('\t')[6] for r in out[1:]))
