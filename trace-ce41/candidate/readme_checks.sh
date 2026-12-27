# NATIVE/README's checks on a built candidate, in a scratch log directory; each line is what ran and whether it did what it should.
P=${1:-/root/cand/NATIVE/LEAN}; O=${2:-/root/cand/checks}; rm -rf $O; mkdir -p $O; cd $P; export PATH=/root/ch/runtime-home/toolchains/lean-4.36.0-linux/bin:$PATH PYTHONDONTWRITEBYTECODE=1
r(){ n=$1 want=$2; shift 2; "$@" > $O/$n.log 2>&1; c=$?; g=fail; [ $c = 0 ] && g=ok; [ $want = $g ] && echo "as expected  $n ($c)" || echo "UNEXPECTED   $n ($c)"; }
export -f r; export O
lake env lean --run scripts/ModGraph.lean > .lake/graph.tsv; echo "graph $? $(wc -l < .lake/graph.tsv)"
r imports ok python3 -I -B scripts/check_imports.py .lake/graph.tsv
r books ok python3 -I -B scripts/check_books.py .lake/graph.tsv
for c in NegBookI NegBookIRoute; do r books-$c fail python3 -I -B scripts/check_books.py .lake/graph.tsv --source controls/$c.lean; done
r books-NegUntaggedRoute fail python3 -I -B scripts/check_books.py .lake/graph.tsv --source controls/NegUntaggedRoute.lean --layer technical
( for f in CaseBank ParitySetting ImplicationRoute ReplyScope CellScope CtorIdxGenuine DocExamples ExtensionProbe; do echo "tests/$f ok"; done; for c in ConflictingIdentifier InvalidEligibility FalseCertificate FalsePossibleAnswers NeverAnswers FalseScopeWarranted FalseScopeEssential FalseEmptyDetermined FalseCellListed FalseUnclassifiedListed ListingHypothesisNeeded CtorIdxLyingImpl CtorIdxLyingKernelValue CtorIdxPermuted CtorIdxTamperedImpl CtorIdxSingleCtor CtorIdxBorrowedImpl; do echo "controls/$c fail"; done ) | xargs -P 3 -L 1 bash -c 'r $(basename $0) $1 lake env lean $0.lean'
cd ..; r docs ok python3 -I -B tools/check_docs.py --examples; r order ok python3 -I -B tools/check_order.py --no-lean
r order-book fail python3 -I -B tools/check_order.py --no-lean --plant-book-i LEAN/controls/OrderPlantedBookI.md
r order-doc fail python3 -I -B tools/check_order.py --no-lean --plant-doc Cascade.Answer.Setting=LEAN/controls/OrderPlantedDoc.lean
