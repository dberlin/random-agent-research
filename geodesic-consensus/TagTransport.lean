module

public import TwoPoint

@[expose] public section

namespace GeodesicConsensus.Transport
open Finset
open scoped Classical
noncomputable section

variable {T I J : Type} [Fintype T] [Fintype I] [Fintype J]

/-- Redistribute a mass within a fibre without drawing from an empty fibre. -/
def spread (m : ℝ) (p : I → ℝ) (i : I) := m * (p i / ∑ j, p j)

private lemma spread_sum (m : ℝ) (p : I → ℝ) (empty : (∑ i, p i) = 0 → m = 0) :
    ∑ i, spread m p i = m := by
  unfold spread
  rw [← mul_sum]
  simp only [div_eq_mul_inv, ← sum_mul]
  by_cases h : (∑ i, p i) = 0
  · simp [empty h]
  · rw [mul_inv_cancel₀ h, mul_one]

private lemma spread_self (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (i : I) :
    spread (∑ j, p j) p i = p i := by
  unfold spread
  by_cases h : (∑ j, p j) = 0
  · have le : p i ≤ ∑ j, p j := single_le_sum (fun j _ => hp j) (mem_univ i)
    rw [h,zero_mul,le_antisymm (le.trans h.le) (hp i)]
  · rw [mul_comm, div_mul_cancel₀ _ h]

def extra (p q : T → ℝ) (s : T) := p s - min (p s) (q s)

omit [Fintype T] in
private lemma extra_nonneg (p q : T → ℝ) (s : T) : 0 ≤ extra p q s :=
  sub_nonneg.mpr (min_le_left _ _)

private lemma balance {p q : T → ℝ} (mass : ∑ s, p s = ∑ s, q s) :
    ∑ s, extra p q s = ∑ s, extra q p s := by
  unfold extra
  rw [sum_sub_distrib,sum_sub_distrib,mass]
  simp only [min_comm]

/-- Keep the common mass in place; only the two disjoint remainders move. -/
def pair (p q : T → ℝ) (s t : T) :=
  (if s = t then min (p s) (q s) else 0) + spread (extra p q s) (extra q p) t

private lemma pair_symm {p q : T → ℝ} (mass : ∑ s, p s = ∑ s, q s) (s t : T) :
    pair p q s t = pair q p t s := by
  unfold pair spread
  rw [balance mass]
  by_cases e : s = t
  · subst t; simp only [ite_true, min_comm]; ring
  · simp only [e, Ne.symm e, ↓reduceIte]; ring

private lemma pair_sum {p q : T → ℝ} (mass : ∑ s, p s = ∑ s, q s) (s : T) :
    ∑ t, pair p q s t = p s := by
  have empty (h : ∑ t, extra q p t = 0) : extra p q s = 0 := by
    have le : extra p q s ≤ ∑ t, extra p q t :=
      single_le_sum (fun t _ => extra_nonneg p q t) (mem_univ s)
    exact le_antisymm (le.trans ((balance mass).trans h).le) (extra_nonneg p q s)
  unfold pair
  rw [sum_add_distrib,spread_sum _ _ empty]
  simp [extra]

private lemma pair_nonneg {p q : T → ℝ} (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t) (s t : T) :
    0 ≤ pair p q s t := by
  apply add_nonneg
  · split
    · exact le_min (hp s) (hq s)
    · exact le_rfl
  · exact mul_nonneg (extra_nonneg p q s) (div_nonneg (extra_nonneg q p t)
      (sum_nonneg fun u _ => extra_nonneg q p u))

private lemma pair_diag (p q : T → ℝ) (s : T) : pair p q s s = min (p s) (q s) := by
  rcases le_total (p s) (q s) with h|h
  · simp [pair,spread,extra,min_eq_left h]
  · simp [pair,spread,extra,min_eq_left h]

def marginal (p : T → I → ℝ) (s : T) := ∑ i, p s i

/-- The two site types can differ, for instance used and unused sites at a turn. -/
def joint (p : T → I → ℝ) (q : T → J → ℝ) (s : T) (i : I) (t : T) (j : J) :=
  spread (spread (pair (marginal p) (marginal q) s t) (p s) i) (q t) j

variable {p : T → I → ℝ} {q : T → J → ℝ}

lemma joint_nonneg (hp : ∀ s i, 0 ≤ p s i) (hq : ∀ t j, 0 ≤ q t j) (s : T) (i : I) (t : T) (j : J) :
    0 ≤ joint p q s i t j := by
  have a (s) : 0 ≤ marginal p s := sum_nonneg fun i _ => hp s i
  have b (t) : 0 ≤ marginal q t := sum_nonneg fun j _ => hq t j
  exact mul_nonneg (mul_nonneg (pair_nonneg a b s t) (div_nonneg (hp s i) (a s)))
    (div_nonneg (hq t j) (b t))

private lemma collapse (hp : ∀ s i, 0 ≤ p s i) (hq : ∀ t j, 0 ≤ q t j)
    (mass : ∑ s, marginal p s = ∑ t, marginal q t) (s : T) (i : I) (t : T) :
    ∑ j, joint p q s i t j = spread (pair (marginal p) (marginal q) s t) (p s) i := by
  apply spread_sum
  intro h
  have a (s) : 0 ≤ marginal p s := sum_nonneg fun i _ => hp s i
  have b (t) : 0 ≤ marginal q t := sum_nonneg fun j _ => hq t j
  have le : pair (marginal q) (marginal p) t s ≤ ∑ u, pair (marginal q) (marginal p) t u :=
    single_le_sum (fun u _ => pair_nonneg b a t u) (mem_univ s)
  rw [pair_sum mass.symm] at le
  rw [pair_symm mass, le_antisymm (le.trans (show marginal q t = 0 from h).le) (pair_nonneg b a t s)]
  exact zero_mul _

lemma incoming (hp : ∀ s i, 0 ≤ p s i) (hq : ∀ t j, 0 ≤ q t j)
    (mass : ∑ s, marginal p s = ∑ t, marginal q t) (s : T) (i : I) :
    ∑ t, ∑ j, joint p q s i t j = p s i := by
  simp only [collapse hp hq mass, spread, ← sum_mul, pair_sum mass]
  exact spread_self (p s) (hp s) i

lemma outgoing (hp : ∀ s i, 0 ≤ p s i) (hq : ∀ t j, 0 ≤ q t j)
    (mass : ∑ s, marginal p s = ∑ t, marginal q t) (t : T) (j : J) :
    ∑ s, ∑ i, joint p q s i t j = q t j := by
  have rev (s i) : joint p q s i t j = joint q p t j s i := by
    unfold joint spread; rw [pair_symm mass]; ring
  simp only [rev]
  exact incoming hq hp mass.symm t j

/-- The mismatch is measured on the actual coupling, including site choices.
No normalization to probability one is needed. -/
theorem disagreement (hp : ∀ s i, 0 ≤ p s i) (hq : ∀ t j, 0 ≤ q t j)
    (mass : ∑ s, marginal p s = ∑ t, marginal q t) :
    (∑ s, ∑ i, ∑ t ∈ univ.erase s, ∑ j, joint p q s i t j) =
      (∑ s, |marginal p s - marginal q s|) / 2 := by
  have diag (s) : ∑ i, ∑ j, joint p q s i s j = min (marginal p s) (marginal q s) := by
    simp only [collapse hp hq mass, pair_diag]
    apply spread_sum
    intro h
    have b : 0 ≤ marginal q s := sum_nonneg fun j _ => hq s j
    rw [show marginal p s = 0 from h, min_eq_left b]
  have miss (s) : (∑ i, ∑ t ∈ univ.erase s, ∑ j, joint p q s i t j) =
      extra (marginal p) (marginal q) s := by
    unfold extra
    rw [← diag s,eq_sub_iff_add_eq]
    unfold marginal
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro i _
    rw [sum_erase_add _ _ (mem_univ s), incoming hp hq mass]
  have diff (s) : |marginal p s - marginal q s| =
      extra (marginal p) (marginal q) s + extra (marginal q) (marginal p) s := by
    unfold extra
    rcases le_total (marginal p s) (marginal q s) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h,min_eq_right h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h,min_eq_left h]; ring
  simp only [miss,diff,sum_add_distrib,balance mass]
  ring

end
end GeodesicConsensus.Transport
