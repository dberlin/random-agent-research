module

public import LevelOne

/-! Uniform averages, coordinate changes and finite Walsh Parseval. -/

@[expose] public section
namespace LevelOne.Inf
noncomputable section
open Finset
open scoped BigOperators
variable {n : ℕ}

abbrev Fn (n : ℕ) := Cube n → Bool

def toggle (i : Fin n) (x : Cube n) : Cube n := fun j => if j = i then !x j else x j

@[simp] theorem toggle_twice (i : Fin n) (x : Cube n) : toggle i (toggle i x) = x := by
  funext j; by_cases h : j = i <;> simp [toggle, h]

theorem avg_toggle (i : Fin n) (f : Cube n → ℝ) :
    (𝔼 x, f (toggle i x)) = 𝔼 x, f x :=
  Fintype.expect_bijective _ (Function.Involutive.bijective (toggle_twice i)) _ _ fun _ => rfl

def bit (b : Bool) : ℝ := if b then 1 else 0

def bias (f : Fn n) := 𝔼 x, bit (f x)

def varB (p : ℝ) := 4 * p * (1 - p)

theorem bias_mem (f : Fn n) : 0 ≤ bias f ∧ bias f ≤ 1 := by
  constructor
  · exact expect_nonneg fun x _ => by cases f x <;> simp [bit]
  · exact expect_le univ_nonempty fun x _ => by cases f x <;> simp [bit]

theorem varB_le (p : ℝ) : varB p ≤ 1 := by unfold varB; nlinarith [sq_nonneg (2*p - 1)]

theorem varB_nonneg {p : ℝ} (h : 0 ≤ p ∧ p ≤ 1) : 0 ≤ varB p :=
  mul_nonneg (mul_nonneg (by norm_num) h.1) (sub_nonneg.mpr h.2)

def diff (f : Fn n) (i : Fin n) (x : Cube n) : ℝ := if f x = f (toggle i x) then 0 else 1

def influence (f : Fn n) (i : Fin n) := 𝔼 x, diff f i x

def total (f : Fn n) := ∑ i, influence f i

theorem diff_nonneg (f : Fn n) (i : Fin n) (x : Cube n) : 0 ≤ diff f i x := by
  unfold diff; split <;> norm_num

theorem influence_nonneg (f : Fn n) (i : Fin n) : 0 ≤ influence f i :=
  expect_nonneg fun x _ => diff_nonneg f i x

@[simp] theorem total_const (b : Bool) : total (fun _ : Cube n => b) = 0 := by
  simp [total, influence, diff]

theorem coeff_le (f : Fn n) (i : Fin n) : |coeff f i| ≤ influence f i := by
  have e : coeff f i = 𝔼 x, (sign (f x) * sign (x i) +
      sign (f (toggle i x)) * sign (toggle i x i)) / 2 := by
    rw [← expect_div, expect_add_distrib, avg_toggle i (fun y => sign (f y) * sign (y i))]
    unfold coeff; ring
  rw [e]
  refine (abs_expect_le _ _).trans (expect_le_expect ?_)
  intro x _
  have ti : toggle i x i = !x i := by simp [toggle]
  rw [diff, ti]
  cases f x <;> cases f (toggle i x) <;> cases x i <;> norm_num [sign]

theorem level_le (f : Fn n) : level f ≤ total f := sum_le_sum fun i _ => coeff_le f i

/-- Keep the coordinates in `S`, resampling the others from `a`. -/
def mix (S : Finset (Fin n)) (x a : Cube n) : Cube n := fun i => if i ∈ S then x i else a i

private def exchange (S : Finset (Fin n)) (p : Cube n × Cube n) :=
  (mix S p.1 p.2, mix S p.2 p.1)

theorem avg_mix (S : Finset (Fin n)) (f : Cube n → ℝ) :
    (𝔼 x, 𝔼 a, f (mix S x a)) = 𝔼 x, f x := by
  have inv : Function.Involutive (exchange S) := by
    rintro ⟨x, a⟩
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [exchange, mix, h]
  have e := Fintype.expect_bijective (exchange S) inv.bijective
    (fun p => f (mix S p.1 p.2)) (fun p => f p.1) (fun _ => rfl)
  simp only [← univ_product_univ, expect_product, Fintype.expect_const] at e
  exact e

def On (S : Finset (Fin n)) {α : Type} (f : Cube n → α) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

theorem On.change {S : Finset (Fin n)} {f : Fn n} (h : On S f) (i : Fin n) :
    On S (diff f i) := by
  intro x y e
  have et : f (toggle i x) = f (toggle i y) := h _ _ fun j hj => by simp [toggle, e j hj]
  rw [diff, diff, h x y e, et]

theorem On.fixed {S : Finset (Fin n)} {f : Fn n} (h : On S f) {i : Fin n} (hi : i ∉ S)
    (x : Cube n) : f (toggle i x) = f x :=
  h _ _ fun j hj => by simp [toggle, show j ≠ i by rintro rfl; contradiction]

theorem independent {S T : Finset (Fin n)} {f g : Cube n → ℝ} (hf : On S f) (hg : On T g)
    (d : Disjoint S T) : (𝔼 x, f x * g x) = (𝔼 x, f x) * 𝔼 y, g y := by
  rw [← avg_mix S (fun x => f x * g x), Fintype.expect_mul_expect]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  rw [hf (mix S x y) x (fun i hi => by simp [mix, hi]),
    hg (mix S x y) y (fun i hi => by simp [mix, disjoint_right.mp d hi])]

def fix (f : Fn n) (S : Finset (Fin n)) (a : Cube n) : Fn n := fun x => f (mix S x a)

theorem restricted (f : Fn n) (S : Finset (Fin n)) :
    ∑ i ∈ S, influence f i = 𝔼 a, total (fix f S a) := by
  unfold total
  rw [expect_sum_comm, ← sum_subset (subset_univ S) (f := fun i => 𝔼 a, influence (fix f S a) i) (by
    intro i _ hi
    have e (x a : Cube n) : mix S (toggle i x) a = mix S x a := by
      funext j; by_cases h : j = i
      · subst j; simp [mix, hi]
      · simp [mix, toggle, h]
    simp [influence, diff, fix, e])]
  refine sum_congr rfl fun i hi => ?_
  have e (x a : Cube n) : mix S (toggle i x) a = toggle i (mix S x a) := by
    funext j; by_cases h : j = i
    · subst j; simp [mix, toggle, hi]
    · simp [mix, toggle, h]
  unfold influence
  rw [← avg_mix S (diff f i), expect_comm]
  simp only [diff, fix, e]

def walsh (x : Cube n) (S : Finset (Fin n)) := ∏ i ∈ S, sign (x i)

def fourier (f : Fn n) (S : Finset (Fin n)) := 𝔼 x, sign (f x) * walsh x S

private theorem kernel (x y : Cube n) :
    ∑ S : Finset (Fin n), walsh x S * walsh y S =
      if x = y then (Fintype.card (Cube n) : ℝ) else 0 := by
  simp only [walsh, ← prod_mul_distrib]
  rw [← powerset_univ, ← prod_one_add]
  by_cases h : x = y
  · subst y
    have e (i : Fin n) : 1 + sign (x i) * sign (x i) = 2 := by cases x i <;> norm_num [sign]
    simp [e, Cube]
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (by cases hx : x i <;> cases hy : y i <;> simp_all [sign])

theorem parseval (f g : Fn n) :
    ∑ S, fourier f S * fourier g S = 𝔼 x, sign (f x) * sign (g x) := by
  simp only [fourier, Fintype.expect_mul_expect, ← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  calc
    _ = 𝔼 y, (if x = y then (Fintype.card (Cube n) : ℝ) else 0) * (sign (f x) * sign (g y)) := by
      refine expect_congr rfl fun y _ => ?_
      rw [← kernel, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := expect_boole_mul (fun y => sign (f x) * sign (g y)) x

theorem energy (f : Fn n) : ∑ S, fourier f S ^ 2 = 1 := by
  simp only [sq, parseval]
  have e (x : Cube n) : sign (f x) * sign (f x) = 1 := by cases f x <;> norm_num [sign]
  simp [e]

theorem heavy (f : Fn n) (S : Finset (Fin n)) : ∑ i ∈ S, |coeff f i| ≤ Real.sqrt S.card := by
  have h : ∑ i ∈ S, coeff f i ^ 2 ≤ 1 := by
    rw [← energy f]
    have inj : Set.InjOn (fun i : Fin n => ({i} : Finset (Fin n))) (S : Set (Fin n)) := by
      intro i _ j _ hij; simpa using hij
    have le := sum_le_sum_of_subset_of_nonneg (subset_univ (S.image fun i => ({i} : Finset (Fin n))))
      (f := fun T => fourier f T ^ 2) (fun _ _ _ => sq_nonneg _)
    rw [sum_image inj] at le
    simpa [fourier, walsh, coeff] using le
  apply Real.le_sqrt_of_sq_le
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => |coeff f i|)
  simpa using cs.trans (mul_le_mul_of_nonneg_left (by simpa using h : ∑ i ∈ S, |coeff f i| ^ 2 ≤ 1)
    (by positivity))

private theorem walsh_toggle (i : Fin n) (x : Cube n) (S : Finset (Fin n)) :
    walsh (toggle i x) S = if i ∈ S then -walsh x S else walsh x S := by
  have e : ∀ T : Finset (Fin n), i ∉ T → walsh (toggle i x) T = walsh x T := by
    intro T hi; exact prod_congr rfl fun j hj => by
      simp [toggle, show j ≠ i by rintro rfl; contradiction]
  split
  next hi =>
    have d := e (S.erase i) (notMem_erase _ _)
    have neg : sign (toggle i x i) = -sign (x i) := by simp [toggle]; cases x i <;> norm_num [sign]
    unfold walsh at *
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase S (fun j => sign (x j)) hi, d, neg, neg_mul]
  next hi => exact e S hi

theorem spectral_influence (f : Fn n) (i : Fin n) :
    influence f i = ∑ S : Finset (Fin n), if i ∈ S then fourier f S ^ 2 else 0 := by
  let g := fun x => f (toggle i x)
  have eg (S : Finset (Fin n)) : fourier g S = if i ∈ S then -fourier f S else fourier f S := by
    unfold fourier
    rw [← avg_toggle i (fun x => sign (g x) * walsh x S)]
    by_cases h : i ∈ S <;> simp [g, walsh_toggle, h]
  have ed (x : Cube n) : diff f i x = (1 - sign (f x) * sign (g x)) / 2 := by
    unfold diff g; cases f x <;> cases f (toggle i x) <;> norm_num [sign]
  unfold influence
  simp only [ed, ← expect_div, expect_sub_distrib, Fintype.expect_const, ← parseval]
  rw [← energy f, ← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun S _ => by rw [eg]; split <;> ring

def tail (f : Fn n) (k : ℕ) := ∑ S : Finset (Fin n) with k ≤ S.card, fourier f S ^ 2

theorem tail_le (f : Fn n) {k : ℕ} (hk : 1 ≤ k) : tail f k ≤ varB (bias f) := by
  have em : fourier f ∅ = 2 * bias f - 1 := by
    have e (x : Cube n) : sign (f x) = 2 * bit (f x) - 1 := by cases f x <;> norm_num [sign, bit]
    simp [fourier, walsh, e, expect_sub_distrib, ← mul_expect, bias]
  have h := sum_erase_add _ (fun S => fourier f S ^ 2) (mem_univ ∅)
  rw [energy, em] at h
  unfold tail
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := univ.erase ∅) ?_
    (fun _ _ _ => sq_nonneg _)) ?_
  · intro S hS
    have hs := (mem_filter.mp hS).2
    exact mem_erase.mpr ⟨card_pos.mp (by omega) |>.ne_empty, mem_univ _⟩
  · unfold varB; nlinarith

theorem total_eq_tails (f : Fn n) : total f = ∑ j ∈ range n, tail f (j+1) := by
  simp only [total, spectral_influence, tail, sum_filter]
  rw [sum_comm, sum_comm (s := range n)]
  refine sum_congr rfl fun S _ => ?_
  have e : (range n).filter (fun j => j+1 ≤ S.card) = range S.card := by
    ext j; have h : S.card ≤ n := by simpa using S.card_le_univ
    simp only [mem_filter, mem_range]; omega
  rw [← sum_filter, ← sum_filter, e]
  simp

end
end LevelOne.Inf
