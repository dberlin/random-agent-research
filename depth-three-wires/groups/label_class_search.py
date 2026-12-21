# Label classes (Section 6 of the paper).  For each group, computes the largest union X of conjugacy classes of
# nonidentity elements such that every u in X is
#   (1) [b a b^-1, a] for some a, b in X, and
#   (2) v*w with v*v = w*w = 1, where each of v, w is a commutator in G and a product of two elements of X,
# and reports FOUND if X is nonempty, closed under inverses and generates G.  Such an X is a label class.
# Groups are given as permutation groups; the order found is printed and should be compared with the known order.
# Run:  python label_class_search.py      (about five minutes; needs grplib.py and groups_more.py beside it)
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from grplib import mul, inv, closure, order, cyc, alt, psl2p, psl2_2k, matgroup_points, elem
from groups_more import GF, psl2q, psl3, psu3, suzuki8
def analyse2(name, gens):
    t0 = time.time(); G = closure(gens); n = len(gens[0]); e = tuple(range(n)); ginv = [inv(s) for s in gens]
    cls = {}; reps = []
    for g in G:
        if g in cls: continue
        cid = len(reps); reps.append(g); cls[g] = cid; fr = [g]
        while fr:
            nx = []
            for x in fr:
                for s, si in zip(gens, ginv):
                    y = mul(mul(s, x), si)
                    if y not in cls: cls[y] = cid; nx.append(y)
            fr = nx
    members = [[] for _ in reps]
    for g, c in cls.items(): members[c].append(g)
    ecls = cls[e]
    invcls = {c for c, r in enumerate(reps) if r != e and mul(r, r) == e}
    CM = {ecls}                                    # classes of commutators [a, b]
    for a in reps:
        ai = inv(a)
        for b in G: CM.add(cls[mul(mul(a, b), mul(ai, inv(b)))])
    X = set(range(len(reps))) - {ecls}; rounds = 0
    while X:
        rounds += 1
        Xel = [g for c in X for g in members[c]]
        PP = set()                                   # classes of products of two labels
        for c in X:
            a = reps[c]
            for b in Xel: PP.add(cls[mul(a, b)])
        goodinv = (invcls & PP & CM) | {ecls}
        ginvel = [g for c in goodinv for g in members[c]]
        SP = set()
        for c in goodinv:
            v = reps[c]
            for w in ginvel: SP.add(cls[mul(v, w)])
        hit = set()
        for c in X:
            a = reps[c]; ai = inv(a)
            for b in Xel:
                ap = mul(mul(b, a), inv(b)); hit.add(cls[mul(mul(ap, a), mul(inv(ap), ai))])
        Y = X & SP & hit
        if Y == X: break
        X = Y
    Xel = [g for c in X for g in members[c]]
    ok = bool(X) and all(cls[inv(reps[c])] in X for c in X) and len(closure(Xel[:80])) == len(G)
    if X and not ok: ok = all(cls[inv(reps[c])] in X for c in X) and len(closure(Xel)) == len(G)
    print(f"{name}: |G|={len(G)} -> label class (joint) {'FOUND' if ok else 'NONE'} ({len(X)} classes, {len(Xel)} elements, rounds={rounds}, commutator classes {len(CM)}/{len(reps)}, {time.time()-t0:.1f}s)")
    sys.stdout.flush()
jobs = [("A5", alt(5)), ("PSL(2,7)", psl2p(7)), ("A6", alt(6)), ("PSL(2,8)", psl2_2k(3, 0b1011)), ("PSL(2,11)", psl2p(11)),
 ("PSL(2,13)", psl2p(13)), ("PSL(2,17)", psl2p(17)), ("A7", alt(7)), ("PSL(2,19)", psl2p(19)), ("PSL(2,16)", psl2_2k(4, 0b10011)),
 ("PSL(3,3)", matgroup_points(3, 3, [elem(3, i, j, 3) for i in range(3) for j in range(3) if i != j], True)),
 ("PSU(3,3)", psu3(GF(3, 2, [1, 0, 1]), 3)[0]), ("PSL(2,23)", psl2p(23)), ("PSL(2,25)", psl2q(GF(5, 2, [3, 0, 1]))),
 ("M11", [cyc(11, tuple(range(11))), cyc(11, (2, 6, 10, 7), (3, 9, 4, 5))]), ("PSL(2,27)", psl2q(GF(3, 3, [1, 2, 0, 1]))),
 ("PSL(2,29)", psl2p(29)), ("PSL(2,31)", psl2p(31)), ("A8", alt(8)), ("PSL(3,4)", psl3(GF(2, 2, [1, 1, 1]))),
 ("PSL(2,32)", psl2q(GF(2, 5, [1, 0, 1, 0, 0, 1]))), ("PSL(2,37)", psl2p(37)), ("PSL(2,41)", psl2p(41)), ("PSL(2,43)", psl2p(43)),
 ("PSL(2,47)", psl2p(47)), ("Sz(8)", suzuki8(0)[0]),
 ("SL(2,5) control", matgroup_points(5, 2, [elem(2, 0, 1, 5), elem(2, 1, 0, 5)], False)), ("S4 control", [cyc(4, (0, 1)), cyc(4, (0, 1, 2, 3))]),
 ("S5 control", [cyc(5, (0, 1)), cyc(5, (0, 1, 2, 3, 4))])]
for name, gens in jobs: analyse2(name, gens)
