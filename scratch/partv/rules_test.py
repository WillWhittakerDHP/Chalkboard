"""python3 rules_test.py [quick]     what the rules for reading a result do when the truth is known.  Synthetic worlds only."""
import math, random, sys, partv as P
runs = 150 if "quick" in sys.argv else 600
print("1. Leaving out pairs whose separation failed.  The guidance does nothing here.")
hi, ok_hi, ok_lo, find_hi, find_lo = .5, .95, .50, .80, .10     # half the investigators are able; the able also rediscover the guidance oftener
full = hi * ok_hi + (1 - hi) * ok_lo
left = hi * (1 - find_hi) + (1 - hi) * (1 - find_lo)
kept = (hi * (1 - find_hi) * ok_hi + (1 - hi) * (1 - find_lo) * ok_lo) / left
print(f"   all assigned: supplied {full:.3f}, withheld {full:.3f}, difference 0.  After leaving out the {1 - left:.0%} who rediscovered it: withheld {kept:.3f}, a false gain of {full - kept:+.3f}")
print("2. Comparing cost only where both arms were right.  C solves hard tasks oftener and pays for it.")
s = {"B": .2, "C": .8}; solve, give_up, easy = 10, 3, 2
all_ = {k: .5 * easy + .5 * (v * solve + (1 - v) * give_up) for k, v in s.items()}
print(f"   where both were right: ratio 1.00.  All assigned: C/B = {all_['C'] / all_['B']:.2f}, with {.5 + .5 * s['C']:.0%} right against {.5 + .5 * s['B']:.0%}")
print("3. How often `comparable` is granted to an arm that truly loses one task in five (margin 0.10)")
def one(n, lose, r):
    al = P.allocate([f"t{i}" for i in range(n)], ["h"], ("A", "B", "C"), r.random())
    rec = [{"code": a["code"], "quality": int(not (a["arm"] == "C" and r.random() < lose))} for a in al]
    return P.contrast(al, rec, "h", "C", "B", .10)["comparable"]
for n in (12, 29, 60):
    r = random.Random(n)
    print(f"   {n:3d} pairs: loses 20%: {sum(one(n, .2, r) for _ in range(runs)) / runs:.3f}   loses 2%: {sum(one(n, .02, r) for _ in range(runs)) / runs:.3f}   loses none: {float(one(n, 0, r)):.0f}")
print("4. Pairs needed with no loss at all before a loss rate can be put below a margin:", {m: math.ceil(math.log(.05) / math.log(1 - m)) for m in (.25, .10, .05)})
print("5. Smallest cost ratio seen 4 times in 5 (paired, 5% two-sided), by spread of the paired log ratio")
for n in (6, 12, 30, 60):
    print(f"   {n:3d} pairs: " + "   ".join(f"sd {sd}: {math.exp(-2.8 * sd / math.sqrt(n)):.2f}" for sd in (.3, .5, .8)))
print("6. Fresh investigators, two hosts and three arms, one host-task-arm each:", {n: n * 6 for n in (12, 29, 59)}, "for each comparison, judges and custodians apart")
