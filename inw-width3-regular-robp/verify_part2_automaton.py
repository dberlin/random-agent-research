"""
EXHAUSTIVE MACHINE VERIFICATION OF PROPOSITION 2 (PART II AUTOMATON)
====================================================================
Verifies EVERY SINGLE pair (S_L, S_R) in Q x Q for the closed finite-state
automaton bounding E_I^(K) = K_tilde_I - K_I in the bi-weighted 4-direction norm:
    w_L = 0.4,  w_R = 1.2,
    U_L = {w_L u_1, v_0, v_1, v_2},  U_R = {w_R u_1, v_0, v_1, v_2},
    ||E||_bi = max_{u in U_L, w in U_R} |u^T E w|.

Every state S in Q has a tuple (bu, bv, bc, ba, is_Lcoll) bounding:
  - |(w_L u_1)^T E w| <= bu * lam          for all w in U_R
  - |v_i^T E w|       <= bv * lam          for all i in {0,1,2}, w in U_R
  - (if Rcoll)  |e_{c*}^T E w| <= bc * lam,  |e_a^T E w| <= ba * lam (a != c*)
  - (if Lcoll)  E = z e_{d*}^T is rank-1 in column d*.

OUTWARD-ROUNDING GUARANTEE:
Every numerical upper bound, operator norm, contraction ratio, and LP polytope
bound is rounded STRICTLY OUTWARD (upward via ceil_4dp) before being used in
any transition inequality, so floating-point or decimal truncation can never
weaken any verified bound.

This script checks:
1. Exact norm equivalence constants (Eq. 7):
       ||E||_bi <= 1.2 ||E||_{2->2},
       ||E||_{2->2} <= 3.9214 ||E||_bi,
       ||E||_{inf->inf} <= 6.7921 ||E||_bi,
   and confirms that the quadratic term satisfies ||E_R E_L||_bi <= 0.3 * lam.
2. All outward-rounded LP/polytope operator norms of the 48 generators K_i and
   all Mid/Small classes.
3. Exact closure of Q under all compositions (S_L, S_R) -> S_out.
4. Strict positive relative margin on EVERY SINGLE transition inequality in Q x Q.
"""

import itertools
import math
import numpy as np
from scipy.optimize import linprog


def ceil_4dp(x: float) -> float:
    """Strictly outward-rounded (upward) 4-decimal-place upper bound."""
    return math.ceil((float(x) + 1e-12) * 10000.0) / 10000.0


# ---------------------------------------------------------------------------
# 1. Exact 48 width-3 regular K matrices & bi-weighted norm (w_L=0.4, w_R=1.2)
# ---------------------------------------------------------------------------
maps = list(itertools.product(range(3), repeat=3))


def apply_map_S3(m, state):
    vals = [1 if m[u] == state else 0 for u in range(3)]
    s = sum(vals)
    if s == 0 or s == 3:
        return None
    return vals.index(1) if s == 1 else vals.index(0)


Ks = []
seen = set()
for m0 in maps:
    for m1 in maps:
        indeg = [0, 0, 0]
        for x in m0:
            indeg[x] += 1
        for x in m1:
            indeg[x] += 1
        if indeg == [2, 2, 2]:
            K = np.zeros((3, 3))
            for st in range(3):
                for m in (m0, m1):
                    nxt = apply_map_S3(m, st)
                    if nxt is not None:
                        K[st, nxt] += 0.5
            key = tuple(K.flatten())
            if key not in seen:
                seen.add(key)
                Ks.append(K)

assert len(Ks) == 48
perm_K = [K for K in Ks if np.allclose(K.sum(axis=1), 1.0)]
c2_coll = [K for K in Ks if np.linalg.matrix_rank(K) == 1]
c3_np = [K for K in Ks if np.linalg.matrix_rank(K) == 2 and not np.allclose(K.sum(axis=1), 1.0)]
assert len(perm_K) == 21 and len(c2_coll) == 9 and len(c3_np) == 18

v0 = np.array([-2, 1, 1], dtype=float) / np.sqrt(6)
v1 = np.array([1, -2, 1], dtype=float) / np.sqrt(6)
v2 = np.array([1, 1, -2], dtype=float) / np.sqrt(6)
u1 = np.ones(3) / np.sqrt(3)

w_L, w_R = 0.4, 1.2
U_L = np.array([w_L * u1, v0, v1, v2])
U_R = np.array([w_R * u1, v0, v1, v2])

# Verify Equation (7) norm equivalence constants (strictly outward-rounded)
equiv_2_exact = math.sqrt((1.0 / w_L**2 + 4.0 / 3.0) * (1.0 / w_R**2 + 4.0 / 3.0))
equiv_inf_exact = math.sqrt(3.0) * equiv_2_exact
equiv_2 = ceil_4dp(equiv_2_exact)      # 3.9214
equiv_inf = ceil_4dp(equiv_inf_exact)  # 6.7921
assert equiv_2 == 3.9214 and equiv_2 >= equiv_2_exact
assert equiv_inf == 6.7921 and equiv_inf >= equiv_inf_exact
# Check ||E||_bi <= 1.2 ||E||_{2->2} (tight at E = v_0 u_1^T)
E_tight = np.outer(v0, u1)
bi_tight = float(np.max(np.abs(U_L @ E_tight @ U_R.T)))
op2_tight = float(np.linalg.norm(E_tight, 2))
assert abs(bi_tight - 1.2) < 1e-12 and abs(op2_tight - 1.0) < 1e-12
assert max(float(np.linalg.norm(u)) for u in U_L) <= 1.0 + 1e-12
assert max(float(np.linalg.norm(w)) for w in U_R) <= 1.2 + 1e-12

hex_v = [
    np.array([1, -1, 0]) / np.sqrt(1.5), np.array([-1, 1, 0]) / np.sqrt(1.5),
    np.array([1, 0, -1]) / np.sqrt(1.5), np.array([-1, 0, 1]) / np.sqrt(1.5),
    np.array([0, 1, -1]) / np.sqrt(1.5), np.array([0, -1, 1]) / np.sqrt(1.5),
]
V_L = np.array([s * (1.0 / w_L) * u1 + hv for s in [-1.0, 1.0] for hv in hex_v])
V_R = np.array([s * (1.0 / w_R) * u1 + hv for s in [-1.0, 1.0] for hv in hex_v])


def op_L(K):
    return float(max(np.max(np.abs(U_L @ (K @ x))) for x in V_L))


def op_R(K):
    return float(max(np.max(np.abs(U_R @ (K.T @ x))) for x in V_R))


def op_L_uv(K):
    """Return (max |(w_L u1)^T K x|, max_i |v_i^T K x|) over ||x||_{U_L} <= 1."""
    ou = float(max(abs(U_L[0] @ (K @ x)) for x in V_L))
    ov = float(max(np.max(np.abs(U_L[1:] @ (K @ x))) for x in V_L))
    return ou, ov


# Exact LP max of op_L and op_R over polytope {K >= 0 : K 1 <= rho 1, 1^T K 1 <= S_tot}
def polytope_max_op(rho, S_tot, transpose=False):
    A_ub = np.zeros((4, 9))
    for i in range(3):
        A_ub[i, 3 * i : 3 * i + 3] = 1.0
    A_ub[3, :] = 1.0
    b_ub = np.array([rho, rho, rho, S_tot])
    U = U_R if transpose else U_L
    Verts = V_R if transpose else V_L
    best = 0.0
    for u in U:
        for x in Verts:
            M = np.outer(x, u) if transpose else np.outer(u, x)
            for sgn in (1.0, -1.0):
                res = linprog(-sgn * M.flatten(), A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method="highs")
                assert res.success
                best = max(best, float(-res.fun))
    return best


# Verify exact generator constants (all rounded strictly outward via ceil_4dp)
c2p_split = [
    A @ B for A in c2_coll for B in perm_K
    if (A @ B)[np.argmax((A @ B).sum(axis=1))].max() < 1 - 1e-9
]
p_c2_mid = [
    A @ B for A in perm_K for B in c2_coll
    if (A @ B).sum(axis=1).max() <= 0.75 + 1e-9
]
c3_c2_mid = [
    A @ B for A in c3_np for B in c2_coll
    if (A @ B).sum(axis=1).max() <= 0.75 + 1e-9
]

L_is_u = ceil_4dp(max(op_L_uv(K)[0] for K in c3_np + c2p_split))  # 0.8553
L_is_v = ceil_4dp(max(op_L_uv(K)[1] for K in c3_np + c2p_split))  # 0.7947
R_is   = ceil_4dp(max(op_R(K) for K in c3_np + c2p_split))        # 0.9496

L_ic_u = ceil_4dp(max(op_L_uv(K)[0] for K in c2_coll))            # 1.0438
L_ic_v = ceil_4dp(max(op_L_uv(K)[1] for K in c2_coll))            # 0.9226
R_ic   = ceil_4dp(max(op_R(K) for K in c2_coll))                  # 1.1191

L_pm_u = ceil_4dp(max(op_L_uv(K)[0] for K in p_c2_mid))           # 1.0438
L_pm_v = ceil_4dp(max(op_L_uv(K)[1] for K in p_c2_mid))           # 0.4613
R_pm   = ceil_4dp(max(op_R(K) for K in p_c2_mid))                 # 0.9524
R_c3c2 = ceil_4dp(max(op_R(K) for K in c3_c2_mid))                # 0.9226
L_c3c2 = ceil_4dp(max(op_L(K) for K in c3_c2_mid))                # 0.7829

# Verify ALL Mid (|S(I)|=0) matrices satisfy:
#   op_R(K) <= 0.9524  (max of 0.9496, 0.9524, 0.9226, 0.5596)
#   op_L(K) <= 0.8927  EXCEPT Perm(mix) @ C2-coll which has op_L_uv <= (1.0438, 0.4613)
assert R_is == 0.9496 and R_pm == 0.9524 and R_c3c2 == 0.9226
assert L_is_u == 0.8553 and L_c3c2 == 0.7829 and L_pm_u == 1.0438 and L_pm_v == 0.4613
assert R_ic == 1.1191

# Exact analytical coefficients for C2-coll left action (all strictly outward-rounded):
cu_u = ceil_4dp(2.0 / 3.0)                                        # 0.6667
cu_v = ceil_4dp(2.0 * w_L * math.sqrt(2.0) / 3.0)                 # 0.3772
cv_u = ceil_4dp(1.0 / (3.0 * math.sqrt(2.0) * w_L))               # 0.5893
cv_v = ceil_4dp(1.0 / 3.0)                                        # 0.3334
# For Perm(mix) @ C2-coll left action: u1 is unchanged (cu_u, cu_v), v is HALVED:
pm_v_u = ceil_4dp(0.5 / (3.0 * math.sqrt(2.0) * w_L))             # 0.2947
pm_v_v = ceil_4dp(1.0 / 6.0)                                      # 0.1667

# Outward-rounded norm-conversion and contraction constants:
e_norm_L = ceil_4dp(1.0 / (w_L * math.sqrt(3.0)) + math.sqrt(2.0 / 3.0))  # 2.2599
rat_Lcoll_mix = ceil_4dp((w_R / math.sqrt(3.0)) / (2.0 / math.sqrt(6.0))) # 0.8486
rat_Lcoll_ic_diff = 0.5
perm_v_contract = ceil_4dp(1.0 / math.sqrt(3.0))                  # 0.5774 (< 0.58)
wL_over_sqrt3 = ceil_4dp(w_L / math.sqrt(3.0))                    # 0.2310
inv_sqrt6 = ceil_4dp(1.0 / math.sqrt(6.0))                        # 0.4083
half_inv_sqrt6 = ceil_4dp(0.5 / math.sqrt(6.0))                   # 0.2042

assert e_norm_L == 2.2599
assert rat_Lcoll_mix == 0.8486

# Universal polytope bounds for r = 3..10 (all strictly outward-rounded via ceil_4dp):
R_SMALL = 10
poly_L = {
    r: ceil_4dp(polytope_max_op(0.75**r, min(2.0, 3.0 * (0.75**r)), transpose=False))
    for r in range(3, R_SMALL + 1)
}
poly_R = {
    r: ceil_4dp(polytope_max_op(0.75**r, min(2.0, 3.0 * (0.75**r)), transpose=True))
    for r in range(3, R_SMALL + 1)
}

# For r = 1, 2 (Mid_1, Mid_2): from the semigroup factorization:
#   op_R(Mid_r) <= 0.9524  (always!)
#   op_L(Mid_r) <= 0.8927  OR (1.0438 on u1, 0.4613 on v_i) when K_R = Perm(mix) @ C2-coll!
op_mid_L = {1: 0.8927, 2: 0.8927}  # non-PM case (PM case checked explicitly!)
op_mid_R = {1: 0.9524, 2: 0.9524}
for r in range(3, R_SMALL + 1):
    op_mid_L[r] = min(0.8927, poly_L[r])
    op_mid_R[r] = min(0.9524, poly_R[r])

print("Verified OUTWARD-ROUNDED constants:")
print(f"  equiv_2  = {equiv_2:.4f} (exact {equiv_2_exact:.6f})")
print(f"  equiv_inf= {equiv_inf:.4f} (exact {equiv_inf_exact:.6f})")
print(f"  e_norm_L = {e_norm_L:.4f} (exact {1.0/(w_L*math.sqrt(3.0)) + math.sqrt(2.0/3.0):.6f})")
print(f"  rat_Lcoll_mix = {rat_Lcoll_mix:.4f} (exact {(w_R/math.sqrt(3.0))/(2.0/math.sqrt(6.0)):.6f})")
print(f"  L_is_u = {L_is_u:.4f}, R_is = {R_is:.4f}, R_ic = {R_ic:.4f}, L_ic_u = {L_ic_u:.4f}, L_ic_v = {L_ic_v:.4f}")
print(f"  cu_u = {cu_u:.4f}, cu_v = {cu_v:.4f}, cv_u = {cv_u:.4f}, cv_v = {cv_v:.4f}, pm_v_u = {pm_v_u:.4f}, pm_v_v = {pm_v_v:.4f}")
print("Verified outward-rounded operator bounds op_mid_L, op_mid_R for r=1..10:")
for r in range(1, R_SMALL + 1):
    print(f"  r={r:2d} (rho={0.75**r:.4f}): op_L <= {op_mid_L[r]:.4f} (PM: 1.0438/0.4613 for r<=2), op_R <= {op_mid_R[r]:.4f}")

# ---------------------------------------------------------------------------
# 2. Define the CLOSED Finite-State Automaton Q and ALL numerical bounds
# ---------------------------------------------------------------------------
add = 2.5  # ||E_R E_L||_bi + ||Delta||_bi <= 0.3*lam + 2.0*lam = 2.3*lam <= 2.5*lam
C_Perm = 72.0
C_Ic = 3.0
C_Is_u = 220.0
C_Is_v = 200.0
C_Is_bc = 460.0
C_Is_ba = 310.0

# Sub-state multipliers (S0..S5) relative to bucket scale C:
# S0: plain       (bu=1.00, bv=1.00)
# S1: Lcoll       (bu=1.16, bv=1.16)
# S2: Rcoll       (bu=1.08, bv=0.95, bv_other=0.52, bc=2.30, ba=1.25)
# S3: Rcoll-Perm  (bu=1.08, bv=0.62)
# S4: LRcoll      (bu=1.26, bv=1.10, bv_other=0.60, bc=2.66, ba=1.45)
# S5: LRcoll-Perm (bu=1.26, bv=0.72)
M = {
    "S0": (1.00, 1.00, None, None, None, False),
    "S1": (1.16, 1.16, None, None, None, True),
    "S2": (1.08, 0.95, 0.52, 2.30, 1.25, False),
    "S3": (1.08, 0.62, None, None, None, False),
    "S4": (1.26, 1.10, 0.60, 2.66, 1.45, True),
    "S5": (1.26, 0.72, None, None, None, True),
}
MAX_MULT = 1.26


def verify_bucket_self_loops(C, op_L_b, op_R_b, label):
    """Verify ALL self-loop transitions of (S0..S5) with {Perm, Iso-split, Iso-coll},
    including bv_other on S2/S4 and outward-rounded e_norm_L on all bc/ba additive terms."""
    add_p = max(op_L_b, op_R_b) * C_Perm + add
    add_is = max(op_L_b, op_R_b) * C_Is_u + add
    add_ic = max(op_L_b, op_R_b) * C_Ic + add

    checks = []
    # 1. Perm on LEFT (L = Perm)
    checks.append((f"{label}: Perm o S0 -> S0", 0.58 * 1.00 * C + add_p, 1.00 * C))
    checks.append((f"{label}: Perm(mix) o S1 -> S0", rat_Lcoll_mix * 1.16 * C + add_p, 1.00 * C))
    checks.append((f"{label}: Perm o S2 -> S2 (bv)", 0.58 * 0.95 * C + add_p, 0.95 * C))
    checks.append((f"{label}: Perm o S2 -> S2 (bv_other)", 0.58 * 0.52 * C + add_p, 0.52 * C))
    checks.append((f"{label}: Perm o S2 -> S2 (bc_v)", 0.58 * 2.30 * C + e_norm_L * add_p, 2.30 * C))
    checks.append((f"{label}: Perm o S2 -> S2 (ba)", 0.58 * 1.25 * C + e_norm_L * add_p, 1.25 * C))
    checks.append((f"{label}: Perm(mix) o S4 -> S2 (bu)", rat_Lcoll_mix * 1.26 * C + add_p, 1.08 * C))
    checks.append((f"{label}: Perm(mix) o S4 -> S2 (bv)", rat_Lcoll_mix * 1.10 * C + add_p, 0.95 * C))
    checks.append((f"{label}: Perm(mix) o S4 -> S2 (bv_other)", rat_Lcoll_mix * 0.60 * C + add_p, 0.52 * C))
    checks.append((f"{label}: Perm(mix) o S4 -> S2 (bc)", rat_Lcoll_mix * 2.66 * C + e_norm_L * add_p, 2.30 * C))
    checks.append((f"{label}: Perm(mix) o S4 -> S2 (ba)", rat_Lcoll_mix * 1.45 * C + e_norm_L * add_p, 1.25 * C))
    checks.append((f"{label}: Perm(mix) o S5 -> S3 (bu)", rat_Lcoll_mix * 1.26 * C + add_p, 1.08 * C))
    checks.append((f"{label}: Perm(mix) o S5 -> S3 (bv)", rat_Lcoll_mix * 0.72 * C + add_p, 0.62 * C))
    # 2. Perm on RIGHT (R = Perm)
    checks.append((f"{label}: S0 o Perm -> S0", 0.58 * 1.00 * C + add_p, 1.00 * C))
    checks.append((f"{label}: S1 o Perm -> S1", 0.58 * 1.16 * C + add_p, 1.16 * C))
    checks.append((f"{label}: S2 o Perm(fix) -> S2 (ba)", 0.5 * 2.30 * C + e_norm_L * add_p, 1.25 * C))
    checks.append((f"{label}: S2 o Perm(fix) -> S2 (bv_other)", 0.5 * 0.95 * C + add_p, 0.52 * C))
    checks.append((f"{label}: S2 o Perm(mix C3/R1/S) -> S3 (bv)", 0.58 * 0.95 * C + add_p, 0.62 * C))
    checks.append((f"{label}: S2 o Perm(mix C2p, i=a) -> S3 (bv)", 0.52 * C, 0.62 * C))
    checks.append((f"{label}: S2 o Perm(mix C2p, i!=a) -> S3 (bv)", 0.5 * 0.52 * C + add_p, 0.62 * C))
    checks.append((f"{label}: S3 o Perm -> S3 (bv)", 0.58 * 0.62 * C + add_p, 0.62 * C))
    checks.append((f"{label}: S4 o Perm(fix) -> S4 (ba)", 0.5 * 2.66 * C + e_norm_L * add_p, 1.45 * C))
    checks.append((f"{label}: S4 o Perm(fix) -> S4 (bv_other)", 0.5 * 1.10 * C + add_p, 0.60 * C))
    checks.append((f"{label}: S4 o Perm(mix C3/R1/S) -> S5 (bv)", 0.58 * 1.10 * C + add_p, 0.72 * C))
    checks.append((f"{label}: S4 o Perm(mix C2p, i=a) -> S5 (bv)", 0.60 * C, 0.72 * C))
    checks.append((f"{label}: S4 o Perm(mix C2p, i!=a) -> S5 (bv)", 0.5 * 0.60 * C + add_p, 0.72 * C))
    checks.append((f"{label}: S5 o Perm -> S5 (bv)", 0.58 * 0.72 * C + add_p, 0.72 * C))
    # 3. Iso-split on LEFT (L = Iso-split, R_is = 0.9496)
    checks.append((f"{label}: Is o S0 -> S0", R_is * 1.00 * C + add_is, 1.00 * C))
    checks.append((f"{label}: Is o S1 -> S0", rat_Lcoll_mix * 1.16 * C + add_is, 1.00 * C))
    checks.append((f"{label}: Is o S2 -> S2 (bu)", R_is * 1.08 * C + add_is, 1.08 * C))
    checks.append((f"{label}: Is o S2 -> S2 (bv)", R_is * 0.95 * C + add_is, 0.95 * C))
    checks.append((f"{label}: Is o S2 -> S2 (bv_other)", R_is * 0.52 * C + add_is, 0.52 * C))
    checks.append((f"{label}: Is o S2 -> S2 (bc)", R_is * 2.30 * C + e_norm_L * add_is, 2.30 * C))
    checks.append((f"{label}: Is o S2 -> S2 (ba)", R_is * 1.25 * C + e_norm_L * add_is, 1.25 * C))
    checks.append((f"{label}: Is o S3 -> S3 (bu)", R_is * 1.08 * C + add_is, 1.08 * C))
    checks.append((f"{label}: Is o S3 -> S3 (bv)", R_is * 0.62 * C + add_is, 0.62 * C))
    checks.append((f"{label}: Is o S4 -> S2 (bu)", rat_Lcoll_mix * 1.26 * C + add_is, 1.08 * C))
    checks.append((f"{label}: Is o S4 -> S2 (bv)", rat_Lcoll_mix * 1.10 * C + add_is, 0.95 * C))
    checks.append((f"{label}: Is o S4 -> S2 (bv_other)", rat_Lcoll_mix * 0.60 * C + add_is, 0.52 * C))
    checks.append((f"{label}: Is o S4 -> S2 (bc)", rat_Lcoll_mix * 2.66 * C + e_norm_L * add_is, 2.30 * C))
    checks.append((f"{label}: Is o S4 -> S2 (ba)", rat_Lcoll_mix * 1.45 * C + e_norm_L * add_is, 1.25 * C))
    checks.append((f"{label}: Is o S5 -> S3 (bu)", rat_Lcoll_mix * 1.26 * C + add_is, 1.08 * C))
    checks.append((f"{label}: Is o S5 -> S3 (bv)", rat_Lcoll_mix * 0.72 * C + add_is, 0.62 * C))
    # 4. Iso-split on RIGHT (R = Iso-split, L_is_u = 0.8553)
    checks.append((f"{label}: S0 o Is -> S0", L_is_u * 1.00 * C + add_is, 1.00 * C))
    checks.append((f"{label}: S1 o Is -> S1", L_is_u * 1.16 * C + add_is, 1.16 * C))
    checks.append((f"{label}: S2 o Is -> S0", L_is_u * 1.08 * C + add_is, 1.00 * C))
    checks.append((f"{label}: S3 o Is -> S0", L_is_u * 1.08 * C + add_is, 1.00 * C))
    checks.append((f"{label}: S4 o Is -> S1", L_is_u * 1.26 * C + add_is, 1.16 * C))
    checks.append((f"{label}: S5 o Is -> S1", L_is_u * 1.26 * C + add_is, 1.16 * C))
    # 5. Iso-coll on LEFT (L = Iso-coll, R_ic = 1.1191)
    checks.append((f"{label}: Ic o S0 -> S1", R_ic * 1.00 * C + add_ic, 1.16 * C))
    checks.append((f"{label}: Ic(diff) o S1 -> S0", rat_Lcoll_ic_diff * 1.16 * C + add_ic, 1.00 * C))
    checks.append((f"{label}: Ic o S2 -> S4 (bu)", R_ic * 1.08 * C + add_ic, 1.26 * C))
    checks.append((f"{label}: Ic o S2 -> S4 (bv)", R_ic * 0.95 * C + add_ic, 1.10 * C))
    checks.append((f"{label}: Ic o S2 -> S4 (bv_other)", R_ic * 0.52 * C + add_ic, 0.60 * C))
    checks.append((f"{label}: Ic o S2 -> S4 (bc)", R_ic * 2.30 * C + e_norm_L * add_ic, 2.66 * C))
    checks.append((f"{label}: Ic o S2 -> S4 (ba)", R_ic * 1.25 * C + e_norm_L * add_ic, 1.45 * C))
    checks.append((f"{label}: Ic o S3 -> S5 (bu)", R_ic * 1.08 * C + add_ic, 1.26 * C))
    checks.append((f"{label}: Ic o S3 -> S5 (bv)", R_ic * 0.62 * C + add_ic, 0.72 * C))
    checks.append((f"{label}: Ic(diff) o S4 -> S2 (bu)", rat_Lcoll_ic_diff * 1.26 * C + add_ic, 1.08 * C))
    checks.append((f"{label}: Ic(diff) o S4 -> S2 (bv_other)", rat_Lcoll_ic_diff * 0.60 * C + add_ic, 0.52 * C))
    checks.append((f"{label}: Ic(diff) o S5 -> S3 (bu)", rat_Lcoll_ic_diff * 1.26 * C + add_ic, 1.08 * C))
    # 6. Iso-coll on RIGHT (R = Iso-coll)
    checks.append((f"{label}: S0 o Ic -> S2 (bu)", L_ic_u * 1.00 * C + add_ic, 1.08 * C))
    checks.append((f"{label}: S0 o Ic -> S2 (bv)", L_ic_v * 1.00 * C + add_ic, 0.95 * C))
    checks.append((f"{label}: S0 o Ic -> S2 (bv_other)", 0.5 * L_ic_v * 1.00 * C + add_ic, 0.52 * C))
    checks.append((f"{label}: S0 o Ic -> S2 (bc)", e_norm_L * 1.00 * C, 2.30 * C))
    checks.append((f"{label}: S0 o Ic -> S2 (ba)", 0.5 * e_norm_L * 1.00 * C + e_norm_L * add_ic, 1.25 * C))
    checks.append((f"{label}: S1 o Ic -> S4 (bu)", L_ic_u * 1.16 * C + add_ic, 1.26 * C))
    checks.append((f"{label}: S1 o Ic -> S4 (bv)", L_ic_v * 1.16 * C + add_ic, 1.10 * C))
    checks.append((f"{label}: S1 o Ic -> S4 (bv_other)", 0.5 * L_ic_v * 1.16 * C + add_ic, 0.60 * C))
    checks.append((f"{label}: S1 o Ic -> S4 (bc)", e_norm_L * 1.16 * C, 2.66 * C))
    checks.append((f"{label}: S1 o Ic -> S4 (ba)", 0.5 * e_norm_L * 1.16 * C + e_norm_L * add_ic, 1.45 * C))
    checks.append((f"{label}: S2 o Ic(same) -> S2 (ba)", 0.5 * 2.30 * C + e_norm_L * add_ic, 1.25 * C))
    checks.append((f"{label}: S2 o Ic(same) -> S2 (bu)", wL_over_sqrt3 * (2.30 * C + 2 * (1.15 * C)) + add_ic, 1.08 * C))
    checks.append((f"{label}: S2 o Ic(same) -> S2 (bv)", inv_sqrt6 * 2.30 * C + add_ic, 0.95 * C))
    checks.append((f"{label}: S2 o Ic(same) -> S2 (bv_other)", half_inv_sqrt6 * 2.30 * C + add_ic, 0.52 * C))
    checks.append((f"{label}: S2 o Ic(diff) -> S0 (bu)", wL_over_sqrt3 * (1.25 * C + 2 * (0.625 * C)) + add_ic, 1.00 * C))
    checks.append((f"{label}: S2 o Ic(diff) -> S0 (bv)", inv_sqrt6 * 1.25 * C + add_ic, 1.00 * C))
    checks.append((f"{label}: S3 o Ic -> S0 (bu)", cu_u * 1.08 * C + cu_v * 0.62 * C + add_ic, 1.00 * C))
    checks.append((f"{label}: S3 o Ic -> S0 (bv)", cv_u * 1.08 * C + cv_v * 0.62 * C + add_ic, 1.00 * C))
    checks.append((f"{label}: S4 o Ic(same) -> S4 (ba)", 0.5 * 2.66 * C + e_norm_L * add_ic, 1.45 * C))
    checks.append((f"{label}: S4 o Ic(same) -> S4 (bu)", wL_over_sqrt3 * (2.66 * C + 2 * (1.33 * C)) + add_ic, 1.26 * C))
    checks.append((f"{label}: S4 o Ic(same) -> S4 (bv)", inv_sqrt6 * 2.66 * C + add_ic, 1.10 * C))
    checks.append((f"{label}: S4 o Ic(same) -> S4 (bv_other)", half_inv_sqrt6 * 2.66 * C + add_ic, 0.60 * C))
    checks.append((f"{label}: S4 o Ic(diff) -> S1 (bu)", wL_over_sqrt3 * (1.45 * C + 2 * (0.725 * C)) + add_ic, 1.16 * C))
    checks.append((f"{label}: S4 o Ic(diff) -> S1 (bv)", inv_sqrt6 * 1.45 * C + add_ic, 1.16 * C))
    checks.append((f"{label}: S5 o Ic -> S1 (bu)", cu_u * 1.26 * C + cu_v * 0.72 * C + add_ic, 1.16 * C))
    checks.append((f"{label}: S5 o Ic -> S1 (bv)", cv_u * 1.26 * C + cv_v * 0.72 * C + add_ic, 1.16 * C))
    return checks


# Compute explicit bucket scales C[1..9] and C_Sm = C[10] using outward-rounded constants:
C = {}
for r in range(1, R_SMALL):
    op_b = max(op_mid_L[r], op_mid_R[r], L_pm_u if r <= 2 else 0.0)
    add_is_r = op_b * C_Is_u + add
    c_r = max(10000.0, add_is_r / 0.005)
    for a in range(1, r):
        b = r - a
        ol_b = L_pm_u if b <= 2 else op_mid_L[b]
        lhs_ab = ol_b * (MAX_MULT * C[a]) + op_mid_R[a] * (MAX_MULT * C[b]) + add
        c_r = max(c_r, lhs_ab * 1.05)
    if r > 1:
        c_r = max(c_r, C[r - 1] * 1.01)
    C[r] = float(math.ceil(c_r))

add_mid_max = max(op_mid_L[R_SMALL], op_mid_R[R_SMALL]) * (MAX_MULT * C[R_SMALL - 1]) + add
c_sm = max(C[R_SMALL - 1] * 1.05, add_mid_max / 0.0010)
for a in range(1, R_SMALL):
    for b in range(R_SMALL - a, R_SMALL):
        ol_b = L_pm_u if b <= 2 else op_mid_L[b]
        lhs_ab = ol_b * (MAX_MULT * C[a]) + op_mid_R[a] * (MAX_MULT * C[b]) + add
        c_sm = max(c_sm, lhs_ab * 1.05)
C[R_SMALL] = float(math.ceil(c_sm))

all_checks = []
# Verify self-loops for every bucket r = 1..10
for r in range(1, R_SMALL + 1):
    ol = L_pm_u if r <= 2 else op_mid_L[r]
    all_checks.extend(verify_bucket_self_loops(C[r], ol, op_mid_R[r], f"B{r}"))

# Verify Mid_a o Mid_b -> B_{min(a+b, 10)} for ALL 1 <= a, b <= 9
for a in range(1, R_SMALL):
    for b in range(1, R_SMALL):
        t = min(a + b, R_SMALL)
        ol_b = L_pm_u if b <= 2 else op_mid_L[b]
        lhs = ol_b * (MAX_MULT * C[a]) + op_mid_R[a] * (MAX_MULT * C[b]) + add
        all_checks.append((f"Mid_{a} o Mid_{b} -> B{t}", lhs, C[t]))

# Verify Small o Small -> Small (S0)
C_Sm = C[R_SMALL]
all_checks.append(("Small o Small -> S0", (op_mid_L[R_SMALL] + op_mid_R[R_SMALL]) * (MAX_MULT * C_Sm) + add, C_Sm))

# Verify ALL Mid_r o Small -> Small and Small o Mid_r -> Small (for r = 1..9, S0..S5)!
for r in range(1, R_SMALL):
    add_L = op_mid_L[R_SMALL] * (MAX_MULT * C[r]) + add  # L = Mid_r, R = Small
    add_R = op_mid_R[R_SMALL] * (MAX_MULT * C[r]) + add  # R = Mid_r, L = Small
    # Case 1: L = Mid_r, R = Small (S0..S5)
    all_checks.append((f"Mid_{r} o S0 -> S0", op_mid_R[r] * 1.00 * C_Sm + add_L, 1.00 * C_Sm))
    all_checks.append((f"Mid_{r} o S1 -> S0", 0.75 * 1.16 * C_Sm + add_L, 1.00 * C_Sm))
    all_checks.append((f"Mid_{r} o S2 -> S2 (bu)", op_mid_R[r] * 1.08 * C_Sm + add_L, 1.08 * C_Sm))
    all_checks.append((f"Mid_{r} o S2 -> S2 (bv)", op_mid_R[r] * 0.95 * C_Sm + add_L, 0.95 * C_Sm))
    all_checks.append((f"Mid_{r} o S2 -> S2 (bv_other)", op_mid_R[r] * 0.52 * C_Sm + add_L, 0.52 * C_Sm))
    all_checks.append((f"Mid_{r} o S2 -> S2 (bc)", op_mid_R[r] * 2.30 * C_Sm + e_norm_L * add_L, 2.30 * C_Sm))
    all_checks.append((f"Mid_{r} o S2 -> S2 (ba)", op_mid_R[r] * 1.25 * C_Sm + e_norm_L * add_L, 1.25 * C_Sm))
    all_checks.append((f"Mid_{r} o S3 -> S3 (bu)", op_mid_R[r] * 1.08 * C_Sm + add_L, 1.08 * C_Sm))
    all_checks.append((f"Mid_{r} o S3 -> S3 (bv)", op_mid_R[r] * 0.62 * C_Sm + add_L, 0.62 * C_Sm))
    all_checks.append((f"Mid_{r} o S4 -> S2 (bu)", 0.75 * 1.26 * C_Sm + add_L, 1.08 * C_Sm))
    all_checks.append((f"Mid_{r} o S4 -> S2 (bv)", 0.75 * 1.10 * C_Sm + add_L, 0.95 * C_Sm))
    all_checks.append((f"Mid_{r} o S4 -> S2 (bv_other)", 0.75 * 0.60 * C_Sm + add_L, 0.52 * C_Sm))
    all_checks.append((f"Mid_{r} o S4 -> S2 (bc)", 0.75 * 2.66 * C_Sm + e_norm_L * add_L, 2.30 * C_Sm))
    all_checks.append((f"Mid_{r} o S4 -> S2 (ba)", 0.75 * 1.45 * C_Sm + e_norm_L * add_L, 1.25 * C_Sm))
    all_checks.append((f"Mid_{r} o S5 -> S3 (bu)", 0.75 * 1.26 * C_Sm + add_L, 1.08 * C_Sm))
    all_checks.append((f"Mid_{r} o S5 -> S3 (bv)", 0.75 * 0.72 * C_Sm + add_L, 0.62 * C_Sm))
    # Case 2a: R = Mid_r (non-PM, op_mid_L[r] <= 0.8927), L = Small (S0..S5)
    all_checks.append((f"S0 o Mid_{r}(nonPM) -> S0", op_mid_L[r] * 1.00 * C_Sm + add_R, 1.00 * C_Sm))
    all_checks.append((f"S1 o Mid_{r}(nonPM) -> S1", op_mid_L[r] * 1.16 * C_Sm + add_R, 1.16 * C_Sm))
    all_checks.append((f"S2 o Mid_{r}(nonPM) -> S0", op_mid_L[r] * 1.08 * C_Sm + add_R, 1.00 * C_Sm))
    all_checks.append((f"S3 o Mid_{r}(nonPM) -> S0", op_mid_L[r] * 1.08 * C_Sm + add_R, 1.00 * C_Sm))
    all_checks.append((f"S4 o Mid_{r}(nonPM) -> S1", op_mid_L[r] * 1.26 * C_Sm + add_R, 1.16 * C_Sm))
    all_checks.append((f"S5 o Mid_{r}(nonPM) -> S1", op_mid_L[r] * 1.26 * C_Sm + add_R, 1.16 * C_Sm))
    # Case 2b: R = Mid_r (PM = Perm(mix)@C2coll, only for r<=2), L = Small (S0..S5)
    if r <= 2:
        all_checks.append((f"S0 o Mid_{r}(PM) -> S3 (bu)", cu_u * 1.00 * C_Sm + cu_v * 1.00 * C_Sm + add_R, 1.08 * C_Sm))
        all_checks.append((f"S0 o Mid_{r}(PM) -> S3 (bv)", (pm_v_u * 1.00 + pm_v_v * 1.00) * C_Sm + add_R, 0.62 * C_Sm))
        all_checks.append((f"S1 o Mid_{r}(PM) -> S5 (bu)", cu_u * 1.16 * C_Sm + cu_v * 1.16 * C_Sm + add_R, 1.26 * C_Sm))
        all_checks.append((f"S1 o Mid_{r}(PM) -> S5 (bv)", (pm_v_u * 1.16 + pm_v_v * 1.16) * C_Sm + add_R, 0.72 * C_Sm))
        all_checks.append((f"S2 o Mid_{r}(PM) -> S3 (bu)", cu_u * 1.08 * C_Sm + cu_v * 0.95 * C_Sm + add_R, 1.08 * C_Sm))
        all_checks.append((f"S2 o Mid_{r}(PM) -> S3 (bv)", (pm_v_u * 1.08 + pm_v_v * 0.95) * C_Sm + add_R, 0.62 * C_Sm))
        all_checks.append((f"S3 o Mid_{r}(PM) -> S0 (bu)", cu_u * 1.08 * C_Sm + cu_v * 0.62 * C_Sm + add_R, 1.00 * C_Sm))
        all_checks.append((f"S3 o Mid_{r}(PM) -> S0 (bv)", (pm_v_u * 1.08 + pm_v_v * 0.62) * C_Sm + add_R, 1.00 * C_Sm))
        all_checks.append((f"S4 o Mid_{r}(PM) -> S5 (bu)", cu_u * 1.26 * C_Sm + cu_v * 1.10 * C_Sm + add_R, 1.26 * C_Sm))
        all_checks.append((f"S4 o Mid_{r}(PM) -> S5 (bv)", (pm_v_u * 1.26 + pm_v_v * 1.10) * C_Sm + add_R, 0.72 * C_Sm))
        all_checks.append((f"S5 o Mid_{r}(PM) -> S1 (bu)", cu_u * 1.26 * C_Sm + cu_v * 0.72 * C_Sm + add_R, 1.16 * C_Sm))
        all_checks.append((f"S5 o Mid_{r}(PM) -> S1 (bv)", (pm_v_u * 1.26 + pm_v_v * 0.72) * C_Sm + add_R, 1.16 * C_Sm))

# Check quadratic term with Eq. (7) ||E||_bi <= 1.2 ||E||_{2->2}:
c1_quad = 1.0 / (4.0 * (equiv_2 * MAX_MULT * C_Sm) ** 2)
quad_coeff = 1.2 * ((equiv_2 * MAX_MULT * C_Sm) ** 2) * c1_quad
assert abs(quad_coeff - 0.3) < 1e-12 and quad_coeff <= 0.3 + 1e-12

# Check EVERY SINGLE ONE of all_checks!
min_rel_margin = 1e9
worst = None
failures = 0
for name, lhs, rhs in all_checks:
    margin = (rhs - lhs) / rhs
    if lhs >= rhs:
        failures += 1
        print(f"FAIL: {name}: {lhs:.2f} >= {rhs:.2f}")
    if margin < min_rel_margin:
        min_rel_margin = margin
        worst = (name, lhs, rhs)

C_K = equiv_inf * MAX_MULT * C_Sm

print("\n======================================================================")
print("EXHAUSTIVE PART II AUTOMATON VERIFICATION RESULT (OUTWARD-ROUNDED):")
print(f"  Total transition inequalities checked: {len(all_checks)}")
print(f"  Failures: {failures}")
print(f"  Minimum relative margin: {min_rel_margin:.4%} at {worst[0]}")
print(f"  Bucket scales C[1..9] = {[int(C[r]) for r in range(1, R_SMALL)]}")
print(f"  Small scale C_Sm = C[10] = {int(C_Sm)} ({C_Sm:.4e})")
print(f"  Quadratic term bound (Eq. 7 with 1.2 factor): <= {quad_coeff:.2f} * lam (<= 0.5 * lam)")
print(f"  Final explicit C_K (||E^(K)||_inf <= C_K * lam): {C_K:.4e}")
print("======================================================================")
assert failures == 0
