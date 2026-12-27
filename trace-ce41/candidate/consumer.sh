# What an isolated consumer sees, and what a research workspace that had the candidate on its path would see.
L=/root/ch/runtime-home/toolchains/lean-4.36.0-linux/bin; export PATH=$L:$PATH
P=${1:-/root/cand/NATIVE/LEAN}; pk=$(ls -d /root/ch/lab-work/foundations/1.0.1-385de38018e0bcf0/NATIVE/LEAN/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':')
T=$(mktemp -d); cd $T; cat > Use.lean <<'X'
import Cascade.Cases
import CascadeMemory.Inquiry.WarrantedDates.Warranted
open Cascade
#check @Cascade.Inquiry.WarrantedDates.warranted_anti
#eval ask (.polar ⟨Cascade.Examples.Inference.Idisj, Cascade.Examples.Inference.qGE⟩)
#print axioms Cascade.Inquiry.WarrantedDates.warranted_anti
X
echo "== candidate alone"; LEAN_PATH=$P/.lake/build/lib/lean:$pk lean Use.lean; echo "exit $?"
mkdir -p dev/CascadeMemory/Inquiry/WarrantedDates own; sed 's/^theorem warranted_anti/theorem warranted_anti_dev/;s/warranted_anti (hsub/warranted_anti_dev (hsub/g' $P/CascadeMemory/Inquiry/WarrantedDates/Warranted.lean > dev/CascadeMemory/Inquiry/WarrantedDates/Warranted.lean
mkdir -p own/CascadeMemory/Inquiry/WarrantedDates; LEAN_PATH=$pk lean --root=dev -o own/CascadeMemory/Inquiry/WarrantedDates/Warranted.olean dev/CascadeMemory/Inquiry/WarrantedDates/Warranted.lean > /dev/null; echo "developing copy compiled $?"
echo "== developing copy first, candidate second"; LEAN_PATH=own:$P/.lake/build/lib/lean:$pk lean Use.lean 2>&1 | head -6
echo "== a module only the candidate has"; echo 'import CascadeMemory.Inquiry.WarrantedDates.Limits' > O.lean; LEAN_PATH=own:$P/.lake/build/lib/lean:$pk lean O.lean 2>&1 | head -4
echo "== candidate first"; LEAN_PATH=$P/.lake/build/lib/lean:own:$pk lean Use.lean 2>&1 | head -3
rm -rf $T
