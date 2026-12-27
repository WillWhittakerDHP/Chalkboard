cd /root/cand/NATIVE/LEAN; export PATH=/root/ch/runtime-home/toolchains/lean-4.36.0-linux/bin:$PATH; T=$(mktemp -d); mkdir -p $T/lib $T/src/CascadeMemory
for d in .lake/build/lib/lean/*; do [ $(basename $d) = CascadeMemory ] || ln -s $PWD/$d $T/lib/; done; mkdir $T/lib/CascadeMemory; for d in .lake/build/lib/lean/CascadeMemory/*; do ln -s $PWD/$d $T/lib/CascadeMemory/; done
P=$(ls -d .lake/packages/*/.lake/build/lib/lean | sed "s#^#$PWD/#" | tr '\n' ':')
i=0; for body in 'axiom Planted.bad : 1 = 2
theorem Planted.use : 1 = 2 := Planted.bad' 'theorem Planted.s : 1 = 2 := sorry' 'def Planted.g (n : Nat) : Nat := n + 1
@[implemented_by Planted.g] def Planted.f (n : Nat) : Nat := n'; do i=$((i+1))
printf 'import Lean\n%s\n' "$body" > $T/src/CascadeMemory/Planted.lean; LEAN_PATH=$T/lib:$P lean --root=$T/src -o $T/lib/CascadeMemory/Planted.olean $T/src/CascadeMemory/Planted.lean > /dev/null
sed 's/^import CascadeMemory.Abstraction.Bridges.AdmittedIntermediates$/&\nimport CascadeMemory.Planted/' CorpusAudit.lean > $T/src/A.lean; LEAN_PATH=$T/lib:$P lean $T/src/A.lean 2>&1 | head -3 | cut -c1-300; echo "control $i exit ${PIPESTATUS[0]}"; done; rm -rf $T
