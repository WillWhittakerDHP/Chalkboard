S='/tmp/claude-0/s/285422884652/scratchpad/build/SAMPLE.txt'
items=[(l.split()[1],l.rstrip().endswith('(def)')) for l in open(S) if l.startswith('### ')]
# short: how, would introduce, reason, disposition
T={
'lasting_partIssue':('lasting_iff_joint (any acceptance relation) then funext','no','a case of the joint demand; the general law should be stated instead','generalize'),
'mentionSome_graph':('rfl','no','holds by definition; one-answer questions are a case of the relation','subsume'),
'resolves_iff_cells_partIssue':('resolved_iff_alike on each cell','uncertain','useful translation while both notions exist','re-express'),
'allResolve_iff_partIssue':('report_iff: a report is the premise "the situation can give it"','yes','this is the reading of relational tests; would be the definition','re-express'),
'allResolve_iff_resolves_of_exact':('allResolve_iff, resolves_iff_reports; the selections of the original are not used','yes','says when a relational test is a function; proof shorter and choice-free','rederive'),
'sufficient_partIssue_iff':('battery_iff; the hypothesis Nonempty A is not used','yes','main tool for one-answer questions; drop the hypothesis','generalize'),
'mem_lasting_partIssue_iff':('lasting_part, resolved_iff_alike','no','two general lemmas composed','subsume'),
'resolves_iff_inqImp':('resolves_iff_cells, resolved_iff_alike','uncertain','bridge to implication of issues, not explained by premises','retain'),
'no_confused_iff_cells':('resolves_iff_cells','no','negated restatement of Resolves','subsume'),
'allResolve_iff_resolves_pair':('allResolve_iff, resolves_iff_reports','no','a constant extra reading adds nothing','subsume'),
'resolves_pair_iff_allResolve_cells':('allResolve_iff','uncertain','two premises at once are one after the other','re-express'),
'imposes_of_lasting':('course_of_shadow, lasting_present_iff; cut_shadow repeats step_cut of the original','yes','outside client; proof now shows the general step (a shadow no performed test sees)','rederive'),
'lasting_of_all':('lasting_present_iff, links_left; same argument as the original','yes','outside client; not improved','retain'),
'exists_forgetting_class_iff':('exists_list_parted at a silent reading','yes','fourth power replaced underneath by (n-1)*C(n,2); keep with the better bound','generalize'),
'graph_obsBase_iff':('blocks_iff_pair','yes','names the smallest unresolved groups of a one-answer question; state without Obs','re-express'),
'maximal_insufficient_eq_agree':('battery_iff; same argument as the original','yes','shape of the largest insufficient batteries','retain'),
'onlyTogether_not_describable':('battery_iff; the last clause argued directly from Describable','yes','a separating example for tests that work only jointly','retain'),
'isUpperSet_iff_exists_sufficient':('battery_iff, sufficient_more; construction of the original reused','no','weaker in interest than the next item, which needs no extra test','subsume'),
'isUpperSet_iff_exists_sufficient_tests':('battery_iff, sufficient_more; construction of the original reused','yes','monotonicity is the only law of sufficiency','retain'),
'sufficient_iff_confusedPairs':('sufficient_iff_pairs_met; Nonempty A not used','uncertain','needed to count pairs; blocks do this for every question','generalize'),
'sufficient_isNone_iff_cover':('battery_iff','yes','set cover is a choice of tests','retain'),
'sufficient_records_iff':('battery_iff plus recordsDetermine_iff (21 Cascade theorems on inclusion-exclusion, listed in tools/reach.out)','yes','the content is arithmetic of laws, outside this account; only the reduction to pairs is rerouted','relocate'),
'exists_lasting_partIssue_iff_pairs':('same_course (forward), exists_list_parted (backward)','yes','no longer uses the equivalence of strategies and lists; decides by pairs','rederive'),
'exists_lasting_partIssue_length_le':('exists_list_parted, parted_settles','no','replace by the bound (n-1)*C(n,2), New.list_settles_what_lasts','replace'),
'needed_iff_cells':('resolves_pair_iff_allResolve_cells, not_forall','no','unfolds a definition cell by cell','subsume'),
'rneeded_graph_iff':('allResolve_iff, resolves_iff_reports','no','needed only because two notions of Needed exist','subsume'),
'graph_obsExcludes_iff':('excludes_blocks_iff, pair_complete','no','case of the law for any question with enough blocks','subsume'),
'exists_sufficient_append':('greedy_extend, sufficient_iff_pairs_met; Nonempty A not used','yes','holds for coverings; tests are one use','relocate'),
'length_le_of_sufficient':('greedy_length (new proof by log x <= x - 1, no harmonic sums); Nonempty A not used','yes','true for every question with blocks for pairs, New.greedy_for_any_question','generalize'),
'pExcludes_iff_forall_obs':('everywhere_iff with coordinates as tests, excludes_blocks_iff','uncertain','instance of "actual premises" ; its statement is hard to read','re-express'),
'graph_obs_eq_pair':('excludes_blocks_iff, no_pair_left','no','says two catalogues of pairs agree with the family','subsume'),
'allBut_kWitnessed_iff':('direct, by the size of the family; longer than the original one-line use of a general lemma','yes','groups of every size can be the smallest unresolved ones','retain'),
'settleableOn_of_recurs':('Can.mono, Go.anti, induction on the wait; longer than the original (35 lines against 20 and a lemma)','uncertain','a statement about schedules, not about premises; rerouting made it worse','specialize'),
'exists_report_zero_iff_cover':('settleable_iff_get; otherwise the original argument','yes','the fewest outcomes of a sufficient report','retain'),
'insert_criterion_needs_new':('resolved_iff_alike','uncertain','small counterexample','retain'),
'residue_le_iff':('get_orAmong, Go.anti','yes','defines residue by a changed goal; the goal is now just a different resolved position','re-express'),
'settleable_iff_no_obstruction':('get_of_finite, not_get_of_inseparable','yes','what finitely many tests cannot do; bound |A| kept in get_of_finite','retain'),
'residue_eq_zero_iff':('get_orAmong, Go.anti','no','immediate','subsume'),
'resolves_iff_hits':('resolved_iff_excludes','yes','premises resolve iff they exclude part of every block; true for any downward-closed issue','generalize'),
'forall_not_settleableFrom_iff':('forall_not_can_iff, go_bound, settleableFrom_iff_go','yes','one trap for all allowances; now a fact about positions, no trees','rederive'),
'allResolve_withSilence_iff':('allResolve_iff','yes','silence is one more report','retain'),
'shared_polarity':('settleable_iff_get, not_get_of_inseparable; same witnesses','uncertain','worked example','retain'),
'restrictions_decided_iff':('resolved_mono; a single situation as test part','uncertain','polarity fact stated through mentionSome','re-express'),
'perResponse_eq_obstruction':('resolved_iff_excludes used in both directions; longer because Warrants lemmas were not reused','uncertain','two ways to hit every block','re-express'),
'hull_does_not_update':('same example, shorter check','yes','a summary that restriction does not respect','retain'),
'mentionSome_down':('resolved_mono','yes','persistence under exclusion','rename'),
'not_preserved':('one move and two situations; the original goes through adaptive_not_fixed','yes','a direct witness is clearer','rederive'),
'settleable_iff_exists_splitOnRoute':('leaves_resolved_iff, exists_tree_iff','yes','tree of tests separated from its responses','rederive'),
'not_settleable_indicators':('settleable_iff_get; same induction','yes','lower bound for point tests','retain'),
'settleable_one_iff':('settleable_iff_get; same case check','uncertain','worked example','retain'),
}
DD={
'after':('no','a fold; keep the name only if used by clients','rename'),
'lasting':('no','lasting_iff_joint makes it a demand on the present','re-express'),
'AllResolve':('no','each report as a premise resolves the question','re-express'),
'Dom':('no','not needed by any rerouted proof','retire'),
'Fld':('no','needed only by AllResolve','subsume'),
'Selection':('no','not needed by any rerouted proof; used elsewhere for selections of readings','relocate'),
'Resolves':('yes','the one-test case, used everywhere','retain'),
'Issue':('uncertain','needed when a downward-closed family has no acceptance relation','retain'),
'mentionSome':('yes','warrant itself; a better name would say that one response serves the family','rename'),
'partIssue':('uncertain','one-answer case; convenient, and by definition a case of mentionSome','specialize'),
}
out=['name\tstatus\thow\tadded hypotheses\twould_introduce_today\treason\tproposed disposition']
names={l.split('.')[-1]:l for l in open('/tmp/claude-0/s/285422884652/scratchpad/lines/B3/tools/names.txt').read().split()}
for n,isd in items:
    k=n.split('.')[-1]
    if isd: w,r,d=DD[k]; out.append('\t'.join([n,'original kept','definition unchanged','none',w,r,d]))
    else:
        h,w,r,d=T[k]; st='partial' if k=='sufficient_records_iff' else 'recovered'
        out.append('\t'.join([n,st,names[k]+' via '+h,'none',w,r,d]))
assert len(out)==61
open('/tmp/claude-0/s/285422884652/scratchpad/lines/B3/LEDGER.tsv','w').write('\n'.join(out)+'\n')
from collections import Counter
print(Counter(l.split('\t')[1] for l in out[1:]),Counter(l.split('\t')[4] for l in out[1:]))
