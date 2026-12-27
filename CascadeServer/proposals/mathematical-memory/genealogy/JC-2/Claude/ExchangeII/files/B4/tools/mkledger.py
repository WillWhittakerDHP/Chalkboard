S='/tmp/claude-0/s/285422884652/scratchpad/'
N=[l.split()[1:] for l in open(S+'build/SAMPLE.txt') if l.startswith('### ')]
Y,NO,U='yes','no','uncertain'
c='B4.Compare.'
L={ # last name(s): (how, introduce, reason, disposition)
'lasting_partIssue':('',Y,'keeps "lasting" inside single-answer questions; proof as before','retain'),
'mentionSome_graph':('(rfl, as the original)',NO,'holds by definition; needed only because partIssue is a second definition','subsume'),
'resolves_iff_cells_partIssue':('from cells_const_iff',NO,'the functional case of one relational lemma','specialize'),
'allResolve_iff_partIssue':('one line: allResolve_iff, cells_const_iff',NO,'the lemma itself once AllResolve is stated on pairs','specialize'),
'allResolve_iff_resolves_of_exact':('from allResolve_iff, without selections',Y,'says when relational readings reduce to functional ones','rederive'),
'sufficient_partIssue_iff':('from const_iff, without obstructions',Y,'most used fact of its development','rederive'),
'mem_lasting_partIssue_iff':('from mem_lasting_iff, which drops S.Nonempty for Nonempty A',U,'better stated with an answer available than with a nonempty state','generalize'),
'resolves_iff_inqImp':('from const_iff on {x,y}',Y,'dependence as an implication between questions','retain'),
'no_confused_iff_cells':('from cells_const_iff',NO,'unfolds Confused; the definition abbreviates a negated implication','subsume'),
'allResolve_iff_resolves_pair':('from allResolve_iff',U,'a side condition removes the first reading','specialize'),
'resolves_pair_iff_allResolve_cells':('from allResolve_iff',NO,'currying of a pair of readings','subsume'),
'imposes_of_lasting':('perform_congr with the invariant in the relation; rests on step_cut, cut_mem, reaches_none',Y,'outside use of tests that remove links; organization lemmas are its own subject','retain'),
'lasting_of_all':('read_last, list_settles_lasting_iff; rests on final_losing, Model.final_cons',Y,'companion upper bound','retain'),
'exists_forgetting_class_iff':('exists_reset_class (stronger: (n-1)*choose n 2)',Y,'the fourth power is not needed; pass to classes','replace'),
'graph_obsBase_iff':('from minimal_nonconst_iff',Y,'smallest unresolved parts are pairs','rederive'),
'maximal_insufficient_eq_agree':('from sufficient_partIssue_iff',Y,'names the largest insufficient choices; proof as before','retain'),
'onlyTogether_not_describable':('Describable unfolded, mem_of_breaks not used',Y,'separating example','retain'),
'isUpperSet_iff_exists_sufficient':('corollary of the version without the common test',NO,'the common test is not needed','subsume'),
'isUpperSet_iff_exists_sufficient_tests':('upper_of_sufficient; construction as before',Y,'stronger of the two representations','retain'),
'sufficient_iff_confusedPairs':('from sufficient_partIssue_iff by Sym2.forall',U,'adapter to unordered pairs for the greedy bound','adapt'),
'sufficient_isNone_iff_cover':('from sufficient_partIssue_iff',Y,'set cover as a choice of tests','retain'),
'sufficient_records_iff':('from sufficient_partIssue_iff; rests on Records.Determination.recordsDetermine_iff and 20 theorems below it',Y,'client; the inclusion-exclusion mathematics is not about inquiry','relocate'),
'exists_lasting_partIssue_iff_pairs':('pairs_of_strategy (needs neither finiteness nor closure) and exists_lasting_list',Y,'decision by pairs','decompose'),
'exists_lasting_partIssue_length_le':('exists_lasting_list (stronger: (choose n 2)^2)',U,'constant improves by about 4; whether the power can fall is open here','replace'),
'needed_iff_cells':('from resolves_pair_iff_allResolve_cells',U,'restates a definition by cells','subsume'),
'rneeded_graph_iff':('from allResolve_iff',NO,'only needed because Needed and RNeeded are two definitions','subsume'),
'graph_obsExcludes_iff':('from excludes_obs_iff and const_iff',U,'single-answer case of the general exclusion theorem','specialize'),
'exists_sufficient_append':('greedy_exists_sufficient_append from greedy_extend',U,'substitution of a covering fact','specialize'),
'length_le_of_sufficient':('greedy_length_le_of_sufficient from greedy_length_le (stronger: b(1+log(n/b)))',Y,'sharper bound, no harmonic numbers','generalize'),
'pExcludes_iff_forall_obs':('from graph_obsExcludes_iff',NO,'relates two catalogues with different premises; one would do','retire'),
'graph_obs_eq_pair':('from graph_obsExcludes_iff, pairs_excludes_iff',U,'two equivalences bundled','decompose'),
'allBut_kWitnessed_iff':('direct, without the avoiding family',Y,'no bound on witness size serves all questions','retain'),
'settleableOn_of_recurs':('from from_of_wait with delay = next visit; needs a closure adapter, longer than the original',U,'a timetable is one case of access that changes','specialize'),
'exists_report_zero_iff_cover':('from fixed_zero',Y,'reports and covers; proof as before','retain'),
'insert_criterion_needs_new':('from const_iff',Y,'separating example','retain'),
'residue_le_iff':('from fixed_mono, mem_orAmong',Y,'characterizes the residue','retain'),
'settleable_iff_no_obstruction':('not_fixed_of_inseparable, fixed_card_of_inseparable (induction on the tests)',Y,'main criterion','rederive'),
'residue_eq_zero_iff':('from fixed_mono twice',Y,'sanity condition','retain'),
'resolves_iff_hits':('from mem_iff_forall_minimal, excludes_obs_iff',Y,'failure through smallest failures','generalize'),
'forall_not_settleableFrom_iff':('from_of_forall_cell, not_from_of_trap; no detour through unbounded strategies',Y,'one adversary for all allowances','rederive'),
'allResolve_withSilence_iff':('from allResolve_iff',Y,'silent situations stay visible','retain'),
'shared_polarity':('from not_fixed_of_inseparable; construction as before',Y,'example','retain'),
'restrictions_decided_iff':('direct, without up_antitone and singleton lemmas',U,'rarely met equivalence','retain'),
'perResponse_eq_obstruction':('from resolves_iff_hits',U,'restates resolves_iff_hits as an equality of families','subsume'),
'hull_does_not_update':('self-contained, essentially the original proof',Y,'example','retain'),
'mentionSome_down':('(as the original)',Y,'should be stated as IsLowerSet','re-express'),
'not_preserved':('two covered states, one test; no use of the equivalence theorem or of adaptive_not_fixed',Y,'boundary example, now with its witness','rederive'),
'settleable_iff_exists_splitOnRoute':('exists_tree_iff, two inductions, without shape or fillable',U,'question trees without answers','rederive'),
'not_settleable_indicators':('from not_from_of_trap',Y,'lower bound that grows with the family','specialize'),
'settleable_one_iff':('from fixed_succ and one decided table',U,'example','retain')}
D={'after':(Y,'Mathlib has only List.foldl','retain'),'lasting':(Y,'now and after any further tests','retain'),
'AllResolve':(U,'clearer as a condition on pairs of situations (allResolve_iff)','re-express'),'Dom':(U,'needed only for selections','specialize'),
'Fld':(U,'names the answers that AllResolve then quantifies away','re-express'),'Selection':(NO,'not used by the new proof of the exact case','unresolved'),
'Resolves':(Y,'Function.FactorsThrough on the family; the name is worth keeping','retain'),'Issue':(Y,'abbreviation','retain'),
'mentionSome':(Y,'main definition','retain'),'partIssue':(NO,'mentionSome of a graph, by rfl','specialize')}
P={'imposes_of_lasting','lasting_of_all','sufficient_records_iff'}
out=['name\tstatus\thow\tadded_hypotheses\twould_introduce_today\treason\tproposed_disposition']; cnt={}
for n,k in N:
  s=n.split('.')[-1]
  if k=='(def)': i,r,d=D.pop(s); st,h='original kept','used unchanged'
  else:
    h,i,r,d=L.pop(s); st='partial' if s in P else 'recovered'
    nm={'exists_sufficient_append':'greedy_exists_sufficient_append','length_le_of_sufficient':'greedy_length_le_of_sufficient'}.get(s,s); h=(c+nm+' '+h).strip()
  cnt[st]=cnt.get(st,0)+1
  out.append('\t'.join([n,st,h,'none',i,r,d]))
assert not L and not D,(L,D)
open(S+'lines/B4/LEDGER.tsv','w').write('\n'.join(out)+'\n'); print(cnt,len(out)-1)
