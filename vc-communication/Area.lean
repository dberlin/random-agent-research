module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Signed rectangle transfer. All areas and correlations are unnormalised. -/
namespace VC
open Finset
noncomputable section

variable {X Y I : Type} {q δ K D : ℝ}

/-- The power sum estimate, in a form not requiring positive fibre sizes. -/
theorem power_sum (s : Finset I) (a : I → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    {n t : ℝ} (hn : 0 < n) (ht : 0 < t) (hc : (s.card : ℝ) ≤ n)
    (hs : ∑ i ∈ s, a i ≤ t) (hq : 0 ≤ q) (hd : 0 ≤ δ) (he : q + δ = 1) :
    ∑ i ∈ s, (a i) ^ q ≤ t ^ q * n ^ δ := by
  have scale : 0 < t ^ q * n ^ δ := by positivity
  apply (div_le_one scale).mp
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ i ∈ s, (q * (a i / t) + δ * (1 / n)) := by
      refine sum_le_sum fun i hi => ?_
      have := Real.geom_mean_le_arith_mean2_weighted hq hd
        (div_nonneg (ha i hi) ht.le) (show (0 : ℝ) ≤ 1 / n by positivity) he
      rw [Real.div_rpow (ha i hi) ht.le, Real.div_rpow zero_le_one hn.le, Real.one_rpow,
        div_mul_div_comm, mul_one] at this
      exact this
    _ ≤ 1 := by
      rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, nsmul_eq_mul]
      have h₁ := mul_le_mul_of_nonneg_left ((div_le_one ht).mpr hs) hq
      have h₂ := mul_le_mul_of_nonneg_left ((div_le_one hn).mpr hc) hd
      rw [show (s.card : ℝ) * (δ * (1 / n)) = δ * (s.card / n) by ring]
      linarith

/-- At scale u there are at most K u^D blocks, each with at most b/u⁴
    changed columns. The exponent equation leaves a summable 1/u. -/
theorem scale_cost (s : Finset I) (a : I → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    {t b u : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hu : 0 < u) (hk : 0 < K)
    (hc : (s.card : ℝ) ≤ K * u ^ D) (hs : ∑ i ∈ s, a i ≤ t)
    (hq : 0 ≤ q) (hd : 0 ≤ δ) (he : q + δ = 1) (hexp : D * δ = 1) :
    (∑ i ∈ s, (a i) ^ q) * (b / u ^ (4:ℝ)) ^ (1/2:ℝ) ≤
      (t ^ q * b ^ (1/2:ℝ)) * K ^ δ / u := by
  have h := power_sum s a ha (by positivity) ht hc hs hq hd he
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (b / u ^ (4:ℝ)) ^ (1/2:ℝ))).trans_eq ?_
  rw [Real.mul_rpow hk.le (by positivity), Real.div_rpow hb (by positivity),
    ← Real.rpow_mul hu.le, ← Real.rpow_mul hu.le, hexp, Real.rpow_one,
    show (4:ℝ)*(1/2) = 2 by norm_num, Real.rpow_two]
  field_simp

/-- A row relation is represented by its set of accepting columns. -/
abbrev Test (X Y : Type) := X → Finset Y

def rect (A : Finset X) (B : Finset Y) (f : X → Y → ℝ) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, f x y

def cost (q : ℝ) (A : Finset X) (B : Finset Y) : ℝ :=
  (A.card : ℝ) ^ q * (B.card : ℝ) ^ (1/2:ℝ)

def Bound (f : X → Y → ℝ) (q L : ℝ) : Prop :=
  ∀ A B, |rect A B f| ≤ L * cost q A B

variable [DecidableEq Y]

def mask (R : Test X Y) (f : X → Y → ℝ) : X → Y → ℝ :=
  fun x y => if y ∈ R x then f x y else 0

/-- One scale of signed chaining, grouped by the child representatives.
    The parent and child column sets need not be nested. -/
theorem step {f : X → Y → ℝ} {L u : ℝ} (hf : Bound f q L) (hl : 0 ≤ L)
    (hq : 0 ≤ q) (hd : 0 ≤ δ) (he : q + δ = 1) (hexp : D * δ = 1)
    (hk : 0 < K) (hu : 0 < u) (A : Finset X) (B : Finset Y)
    (R : Test X Y) (parent : Finset Y → Finset Y)
    (hc : ((A.image R).card : ℝ) ≤ K * u ^ D)
    (hclose : ∀ r ∈ A.image R, ∀ W : Finset Y, W ⊆ B →
      (W ⊆ r \ parent r ∨ W ⊆ parent r \ r) → (W.card : ℝ) ≤ B.card / u ^ (4:ℝ)) :
    |rect A B (mask R f) - rect A B (mask (parent ∘ R) f)| ≤
      2 * L * (cost q A B * K ^ δ / u) := by
  by_cases hA : A = ∅
  · subst A; simp only [rect, sum_empty, sub_self, abs_zero]; unfold cost; positivity
  let F := fun r => A.filter fun x => R x = r
  let w : Finset Y → ℕ := fun r => (F r).card
  have fib : ∀ x ∈ A, R x ∈ A.image R := fun x hx => mem_image_of_mem R hx
  have total : ∑ r ∈ A.image R, (w r : ℝ) ≤ A.card := by
    have eq := sum_fiberwise_of_maps_to fib (fun _ => (1:ℝ))
    simpa [w,F] using eq.le
  have sc := scale_cost (A.image R) (fun r => (w r : ℝ)) (fun _ _ => by positivity)
    (show 0 < (A.card : ℝ) by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hA))
    (show 0 ≤ (B.card : ℝ) by positivity) hu hk hc total hq hd he hexp
  unfold rect
  rw [← sum_sub_distrib, ← sum_fiberwise_of_maps_to fib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ A.image R, 2 * L * ((w r : ℝ) ^ q * ((B.card : ℝ) / u ^ (4:ℝ)) ^ (1/2:ℝ)) := by
      refine sum_le_sum fun r hr => ?_
      let P := B ∩ (r \ parent r)
      let N := B ∩ (parent r \ r)
      have aux (W : Finset Y) (hw : W ⊆ B) (hs : W ⊆ r \ parent r ∨ W ⊆ parent r \ r) :
          |rect (F r) W f| ≤ L * ((w r : ℝ) ^ q * ((B.card : ℝ) / u ^ (4:ℝ)) ^ (1/2:ℝ)) := by
        refine (hf (F r) W).trans ?_
        unfold cost
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (hclose r hr W hw hs) (by norm_num)) (by positivity)) hl
      have pp := aux P inter_subset_left (Or.inl inter_subset_right)
      have nn := aux N inter_subset_left (Or.inr inter_subset_right)
      have e : (∑ x ∈ F r, ((∑ y ∈ B, mask R f x y) - (∑ y ∈ B, mask (parent ∘ R) f x y))) =
          rect (F r) P f - rect (F r) N f := by
        unfold rect
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun x hx => ?_
        have ex := (mem_filter.mp hx).2
        simp only [P, N, mask, Function.comp_apply, ex]
        rw [← filter_mem_eq_inter, ← filter_mem_eq_inter, sum_filter, sum_filter,
          ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ r <;> by_cases hz : y ∈ parent r <;> simp [hy,hz]
      change |∑ x ∈ F r, ((∑ y ∈ B, mask R f x y) - (∑ y ∈ B, mask (parent ∘ R) f x y))| ≤ _
      rw [e]
      linarith [abs_sub (rect (F r) P f) (rect (F r) N f)]
    _ = 2 * L * ((∑ r ∈ A.image R, (w r : ℝ) ^ q) * ((B.card : ℝ) / u ^ (4:ℝ)) ^ (1/2:ℝ)) := by
      rw [← mul_sum, ← sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left sc (by positivity)

end
end VC
