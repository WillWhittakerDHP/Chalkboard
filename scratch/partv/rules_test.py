"""python3 rules_test.py [quick]     what the rules for reading a result do when the truth is known.  Synthetic worlds only."""
import math, random, sys, partv as P
runs = 200 if "quick" in sys.argv else 1500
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
print("3. The quality gate, for an arm that is exactly as good as the reference (margin 0.10): bound on losses alone | on net losses")
def pair(n, p, d, r):
    lost = won = 0
    for _ in range(n):
        o, w = r.random() < p, r.random() < p - d
        lost += o and not w; won += w and not o
    return lost, won
up = {}
def gross(l, n):
    if (l, n) not in up: up[l, n] = P.upper(l, n)
    return up[l, n]
def rate(n, p, d, m, r):
    got = [pair(n, p, d, r) for _ in range(runs)]
    return sum(gross(l, n) <= m for l, _ in got) / runs, sum(P.net(l, w, n) <= m for l, w in got) / runs
for p in (.9, .8):
    print(f"   success {p}: " + "   ".join("{}: {:.2f} | {:.2f}".format(n, *rate(n, p, 0, .10, random.Random(n))) for n in (12, 29, 59, 120, 200)))
print("   worse by exactly the margin, net rule (wanted .05 at most): " + "   ".join(f"{n}: {rate(n, .9, .10, .10, random.Random(n + 1))[1]:.3f}" for n in (12, 29, 59, 120)))
print("   margin 0.20 and equally good, net rule: " + "   ".join(f"{n}: {rate(n, .9, 0, .20, random.Random(n + 2))[1]:.2f}" for n in (12, 20, 28, 40)))
print("4. Four units of cost and no difference between the arms: all four totals agree | and each is beyond chance")
for share in (0, .5, .9):
    for n in (12, 29):
        r, same, sure = random.Random(n), 0, 0
        for _ in range(runs // 2):
            rows = [[] for _ in P.UNITS]
            for _ in range(n):
                task, luck = r.gauss(0, .6), (r.gauss(0, .5), r.gauss(0, .5))
                for u in rows:
                    a, b = (math.exp(task + math.sqrt(share) * x + math.sqrt(1 - share) * r.gauss(0, .5)) for x in luck)
                    u.append(a - b)
            if len({sum(u) > 0 for u in rows}) == 1:
                same += 1; sure += all(P.flip(u, 200) <= .05 for u in rows)
        print(f"   {n} pairs, {share:.0%} of the luck shared by the units: {same / (runs // 2):.2f} | {sure / (runs // 2):.3f}")
print("5. Fresh investigators on two hosts, by pairs: three arms", {n: 6 * n for n in (12, 28, 120)}, " two arms", {n: 4 * n for n in (12, 28, 120)})
