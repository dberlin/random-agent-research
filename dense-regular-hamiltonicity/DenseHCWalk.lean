module

public import DenseHCTapes

@[expose] public section

namespace DenseHC.Factor.Walk
open Sample Approx Finset
open scoped Classical

variable {V I : Type} [Fintype V] [Nonempty V] {A H : DGraph V}

def flip (A : DGraph V) : DGraph V := fun i j => A j i

noncomputable def edge (A : DGraph V) : Flow V := fun i j => ind (A i j)

noncomputable def extend (A : DGraph V) (W : Flow V) : Flow V :=
  fun i j => mean (fun z => W i z * ind (A z j))

/-- Odd-length walks, always from rows to columns. There are `2*k`
intermediate copies, sampled independently with replacement. -/
noncomputable def odd (A : DGraph V) : ℕ → Flow V
  | 0 => edge A
  | k+1 => extend A (extend (flip A) (odd A k))

def UnitRange (W : Flow V) := ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1

omit [Fintype V] [Nonempty V] in
theorem edge_range (A : DGraph V) : UnitRange (edge A) := fun _ _ => ⟨ind_nonneg _,ind_le_one _⟩

theorem UnitRange.extend_bound {W : Flow V} (h : UnitRange W) (A : DGraph V) :
    UnitRange (extend A W) := by
  intro i j
  constructor
  · exact (mean_const (A := V) 0).symm.le.trans (mean_mono fun k =>
      mul_nonneg (h i k).1 (ind_nonneg _))
  · exact (mean_mono (g := fun _ => 1) fun k => (mul_le_of_le_one_right (h i k).1
      (ind_le_one (A k j))).trans (h i k).2).trans_eq (mean_const _)

theorem odd_range (A : DGraph V) (k : ℕ) : UnitRange (odd A k) := by
  induction k with
  | zero => exact edge_range A
  | succ k h => exact (h.extend_bound _).extend_bound _

noncomputable def discrepancy (W U : Flow V) := ∑ i, ∑ j, |W i j - U i j|

omit [Nonempty V] in
theorem edge_diff (A H : DGraph V) : discrepancy (edge A) (edge H) = distance A H := by
  rw [distance,entries_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  by_cases a : A i j <;> by_cases b : H i j <;> simp [a,b,edge,ind]

omit [Nonempty V] in
theorem flip_diff (A H : DGraph V) : distance (flip A) (flip H) = distance A H := by
  rw [← edge_diff,← edge_diff,discrepancy,discrepancy,sum_comm]; rfl

omit [Fintype V] [Nonempty V] in
theorem prod_bound {a b c d : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    |a*c-b*d| ≤ |a-b| + |c-d| := by
  rw [show a*c-b*d = (a-b)*d + a*(c-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg a0,abs_of_nonneg d0]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) d1)
    (mul_le_of_le_one_left (abs_nonneg _) a1)

theorem stability {W U : Flow V} (h : UnitRange W) (A H : DGraph V) :
    discrepancy (extend A W) (extend H U) ≤ discrepancy W U + distance A H := by
  let n : ℝ := Nat.card V
  have np : 0 < n := denominator V
  let p := fun i k => |W i k - U i k|
  let q := fun k j => |ind (A k j) - ind (H k j)|
  have point (i j : V) : n * |extend A W i j - extend H U i j| ≤
      (∑ k, p i k) + ∑ k, q k j := by
    unfold extend mean
    rw [← sub_div,abs_div,abs_of_pos np,mul_div_cancel₀ _ np.ne',← sum_sub_distrib,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    exact fun k _ => prod_bound (h i k).1 (h i k).2 (ind_nonneg _) (ind_le_one _)
  have all := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => point i j
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at all
  apply le_of_mul_le_mul_left _ np
  rw [← edge_diff,mul_add]
  have e : (∑ j, ∑ k, q k j) = discrepancy (edge A) (edge H) := by rw [sum_comm]; rfl
  rw [e] at all
  exact all

theorem odd_stability (A H : DGraph V) (k : ℕ) :
    discrepancy (odd A k) (odd H k) ≤ (2 * (k : ℝ) + 1) * distance A H := by
  induction k with
  | zero => simp [odd,edge_diff]
  | succ k h =>
    have first := stability (U := odd H k) (odd_range A k) (flip A) (flip H)
    have second := stability (U := extend (flip H) (odd H k))
      ((odd_range A k).extend_bound (flip A)) A H
    rw [flip_diff] at first
    rw [odd,odd,Nat.cast_succ]
    linarith only [h,first,second]

def internal (R : DGraph V) (p : Labels V I) : DGraph V := fun i j => R i j ∧ p.row i = p.col j

omit [Nonempty V] in
theorem odd_support (R : DGraph V) (p : Labels V I) (k : ℕ) (i j : V) (ne : p.row i ≠ p.col j) :
    odd (internal R p) k i j = 0 := by
  induction k generalizing j with
  | zero => simp [odd,edge,internal,ind,ne]
  | succ k ih =>
    have zero : ∀ z, extend (flip (internal R p)) (odd (internal R p) k) i z *
        ind (internal R p z j) = 0 := by
      intro z
      by_cases hz : internal R p z j
      · have h : ∀ y, odd (internal R p) k i y * ind (flip (internal R p) y z) = 0 := by
          intro y
          by_cases hy : flip (internal R p) y z
          · rw [ih y (fun e => ne ((e.trans hy.2.symm).trans hz.2)),zero_mul]
          · simp [ind,hy]
        simp only [extend,mean,h,sum_const_zero,zero_div,zero_mul]
      · simp [ind,hz]
    rw [odd,extend,mean]
    simp only [zero,sum_const_zero,zero_div]

end DenseHC.Factor.Walk
