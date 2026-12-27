module
public import SudanSlice
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
noncomputable section
open Finset Polynomial
namespace Sudan.RR
variable {K : Type} [Field K]

/-- Coefficient box: at depth i at most Q + i t slots per Y-coefficient. -/
def Box (R : Bi K) (x t : ℕ) := R.natDegree ≤ t ∧ ∀ i, (R.coeff i).natDegree ≤ x

theorem Box.child {R : Bi K} {x t : ℕ} (h : Box R x t) (a : K) :
    Box (RR.child R a) (x+t) t := by
  refine ⟨(child_height _ _).trans h.1,?_⟩
  intro i
  by_cases e : t < i
  · rw [coeff_eq_zero_of_natDegree_lt (((child_height _ _).trans h.1).trans_lt e)]; simp
  rw [RR.child,grow_entry]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow,add_comm]
  refine Nat.add_le_add ?_ (not_lt.mp e)
  have bound (j : ℕ) : ((strip R).coeff j).natDegree ≤ x := by
    rw [strip_entry,natDegree_divByMonic _ (monic_X_pow _)]
    exact (Nat.sub_le _ _).trans (h.2 j)
  generalize hs : strip R = U at *
  conv => lhs; arg 1; arg 1; arg 1; rw [← U.sum_monomial_eq, Polynomial.sum]
  rw [map_sum,finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw [taylor_monomial,coeff_C_mul]
  have hm : ((X + C a)^j).map C = (X + C (C a))^j := by simp
  rw [← hm, coeff_map]
  exact natDegree_mul_le.trans (by simpa using bound j)

variable [Fintype K] [DecidableEq K]

/-- Brute force comparison on every field element, not a factoring oracle. -/
def rootsAt (R : Bi K) := univ.filter fun a : K => (headPoly R).eval a = 0

theorem roots_eq {R : Bi K} (nz : R ≠ 0) : rootsAt R = (headPoly R).roots.toFinset := by
  ext a; simp [rootsAt,mem_roots (head_ne nz),IsRoot]

theorem roots_card {R : Bi K} (nz : R ≠ 0) : (rootsAt R).card ≤ (headPoly R).natDegree := by
  rw [roots_eq nz]; exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem root_sum {R : Bi K} (nz : R ≠ 0) :
    (∑ a ∈ rootsAt R, (headPoly (child R a)).natDegree) ≤ (headPoly R).natDegree := by
  rw [roots_eq nz]
  refine le_trans (sum_le_sum (fun a _ => (child_budget nz a).2)) ?_
  simp_rw [← count_roots]
  rw [Multiset.toFinset_sum_count_eq]
  exact card_roots' _

/-- Enumerate coefficients from the low end. The last root creates an
output, not another recursive search node. -/
def candidates (R : Bi K) : ℕ → Finset K[X]
  | 0 => (rootsAt R).image C
  | d+1 => (rootsAt R).biUnion fun a => (candidates (child R a) d).image (fun P => X*P+C a)

def nodes (R : Bi K) : ℕ → ℕ
  | 0 => 1
  | d+1 => 1 + ∑ a ∈ rootsAt R, nodes (child R a) d

theorem complete {R : Bi K} {P : K[X]} {d : ℕ} (deg : P.natDegree ≤ d) (root : R.eval P = 0) :
    P ∈ candidates R d := by
  induction d generalizing R P with
  | zero =>
    refine mem_image.mpr ⟨P.coeff 0,mem_filter.mpr ⟨mem_univ _,head_root root⟩,?_⟩
    exact (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg)).symm
  | succ d ih =>
    refine mem_biUnion.mpr ⟨P.coeff 0,mem_filter.mpr ⟨mem_univ _,head_root root⟩,
      mem_image.mpr ⟨P.divX,ih ?_ ?_,X_mul_divX_add _⟩⟩
    · rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    · rw [child_eval,X_mul_divX_add]; exact strip_root root

theorem candidate_degree {R : Bi K} {P : K[X]} {d : ℕ} (h : P ∈ candidates R d) :
    P.natDegree ≤ d := by
  induction d generalizing R P with
  | zero => obtain ⟨a,_,rfl⟩ := mem_image.mp h; simp
  | succ d ih =>
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp ha
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact natDegree_mul_le.trans (by rw [natDegree_X,add_comm]; exact Nat.succ_le_succ (ih hq))

theorem candidates_bound {R : Bi K} (nz : R ≠ 0) (d : ℕ) :
    (candidates R d).card ≤ (headPoly R).natDegree := by
  induction d generalizing R with
  | zero => exact card_image_le.trans (roots_card nz)
  | succ d ih =>
    rw [candidates]
    exact card_biUnion_le.trans ((sum_le_sum fun a _ =>
      card_image_le.trans (ih (child_budget nz a).1)).trans (root_sum nz))

theorem nodes_bound {R : Bi K} (nz : R ≠ 0) (d : ℕ) :
    nodes R d ≤ 1 + d * (headPoly R).natDegree := by
  induction d generalizing R with
  | zero => simp [nodes]
  | succ d ih =>
    rw [nodes,Nat.succ_mul,add_comm (d*_)]
    apply Nat.add_le_add_left
    refine le_trans (sum_le_sum fun a _ => ih (child_budget nz a).1) ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
    exact Nat.add_le_add (roots_card nz) (Nat.mul_le_mul_left _ (root_sum nz))

end Sudan.RR
