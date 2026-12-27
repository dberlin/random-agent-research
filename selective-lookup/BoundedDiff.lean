module

public import CubeTilt
public import Exposure

/-!
# Bounded differences and pooled row laws in L1

* `bounded_diff`: the bounded-differences (McDiarmid) inequality for a function
  of the rows of a uniform address assignment, by counting. The proof bounds
  the moment generating function by induction over the rows on which the
  function depends (`BoundedDiff.mgf_bound`), using Hoeffding's lemma in the
  form `E exp (s (Z - E Z)) ≤ exp (s² c² / 2)` for a variable of range at most
  `c` (`BoundedDiff.mgf_one`).
* `pooled_l1_tail`: "pooling under deletion". The sum of the final row laws of
  the retained rows is close in L1 to the sum of their first-stage row laws.
* `pooled_l1_uniform`: the first stage against the uniform law.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

namespace BoundedDiff

/-! ## Product spaces: resampling one coordinate -/

section General

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

omit [Nonempty α] in
/-- Resampling coordinate `i` preserves the uniform law (sum form). -/
theorem sum_update (i : ι) (g : (ι → α) → ℝ) :
    ∑ X : ι → α, ∑ a : α, g (Function.update X i a) = Fintype.card α * ∑ X, g X := by
  have hinv : Function.Involutive
      (fun p : (ι → α) × α => (Function.update p.1 i p.2, p.1 i)) := by
    rintro ⟨X, a⟩
    simp
  calc ∑ X : ι → α, ∑ a : α, g (Function.update X i a)
      = ∑ p : (ι → α) × α, g (Function.update p.1 i p.2) :=
        (Fintype.sum_prod_type (fun p : (ι → α) × α => g (Function.update p.1 i p.2))).symm
    _ = ∑ p : (ι → α) × α, g p.1 := Equiv.sum_comp hinv.toPerm (fun p => g p.1)
    _ = ∑ X : ι → α, ∑ _a : α, g X := Fintype.sum_prod_type _
    _ = Fintype.card α * ∑ X, g X := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_sum]

/-- Resampling coordinate `i` preserves the uniform law. -/
theorem expect_update (i : ι) (g : (ι → α) → ℝ) :
    (𝔼 X : ι → α, 𝔼 a : α, g (Function.update X i a)) = 𝔼 X, g X := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Fintype.expect_eq_sum_div_card]
  rw [← sum_div, sum_update, mul_div_cancel_left₀ _ hα]

theorem expect_row (i : ι) (φ : α → ℝ) : (𝔼 Z : ι → α, φ (Z i)) = 𝔼 w, φ w := by
  rw [← expect_update i (fun Z => φ (Z i))]
  simp only [Function.update_self]
  exact expect_const univ_nonempty _

theorem expect_row_mul {i j : ι} (hij : i ≠ j) (φ ψ : α → ℝ) (hφ : (𝔼 w, φ w) = 0) :
    (𝔼 Z : ι → α, φ (Z i) * ψ (Z j)) = 0 := by
  rw [← expect_update i (fun Z => φ (Z i) * ψ (Z j))]
  have h (Z : ι → α) :
      (𝔼 a, φ (Function.update Z i a i) * ψ (Function.update Z i a j)) = 0 := by
    simp only [Function.update_self, Function.update_of_ne hij.symm]
    rw [← expect_mul, hφ, zero_mul]
  simp only [h]
  exact expect_const univ_nonempty _

/-- The second moment of a sum of independent mean-zero terms. -/
theorem expect_sq_sum (R : Finset ι) (d : ι → α → ℝ) (hd : ∀ i ∈ R, (𝔼 w, d i w) = 0) :
    (𝔼 Z : ι → α, (∑ i ∈ R, d i (Z i)) ^ 2) = ∑ i ∈ R, 𝔼 w, d i w ^ 2 := by
  have h1 (Z : ι → α) :
      (∑ i ∈ R, d i (Z i)) ^ 2 = ∑ i ∈ R, ∑ j ∈ R, d i (Z i) * d j (Z j) := by
    rw [sq, sum_mul_sum]
  simp only [h1]
  rw [expect_sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [expect_sum_comm, sum_eq_single_of_mem i hi
    fun j _ hji => expect_row_mul hji.symm _ _ (hd i hi)]
  simp only [← sq]
  exact expect_row i fun w => d i w ^ 2

theorem sq_expect_le {β : Type*} [Fintype β] [Nonempty β] (g : β → ℝ) :
    (𝔼 x, g x) ^ 2 ≤ 𝔼 x, g x ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset β)) (f := g)
  rw [card_univ] at h
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
    div_le_div_iff₀ (by positivity) hN]
  calc (∑ x, g x) ^ 2 * (Fintype.card β : ℝ)
      ≤ ((Fintype.card β : ℝ) * ∑ x, g x ^ 2) * Fintype.card β :=
        mul_le_mul_of_nonneg_right h hN.le
    _ = (∑ x, g x ^ 2) * (Fintype.card β : ℝ) ^ 2 := by ring

theorem expect_sub_sq_le (φ : α → ℝ) (t : ℝ) (h : (𝔼 w, φ w) = t) :
    (𝔼 w, (φ w - t) ^ 2) ≤ 𝔼 w, φ w ^ 2 := by
  have e (w : α) : (φ w - t) ^ 2 = φ w ^ 2 - 2 * t * φ w + t ^ 2 := by ring
  simp only [e]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, h, expect_const univ_nonempty]
  nlinarith [sq_nonneg t]

/-! ## Hoeffding's lemma -/

theorem exp_le_cosh_add (t z : ℝ) (ht : 0 < t) (hz : |z| ≤ t) :
    Real.exp z ≤ Real.cosh t + z / t * Real.sinh t := by
  have h1 := abs_le.mp hz
  have hconv := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show 0 ≤ (t + z) / (2 * t) from div_nonneg (by linarith) (by linarith))
    (show 0 ≤ (t - z) / (2 * t) from div_nonneg (by linarith) (by linarith))
    (by field_simp; ring)
  have e : ((t + z) / (2 * t)) • t + ((t - z) / (2 * t)) • (-t) = z := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [e] at hconv
  simp only [smul_eq_mul] at hconv
  rw [Real.cosh_eq, Real.sinh_eq]
  calc Real.exp z ≤ _ := hconv
    _ = _ := by
      field_simp
      ring

/-- Hoeffding's lemma for a variable of range at most `c`. -/
theorem mgf_one (g : α → ℝ) {c : ℝ} (hg : ∀ a a', |g a - g a'| ≤ c) (s : ℝ) :
    (𝔼 a, Real.exp (s * (g a - 𝔼 a', g a'))) ≤ Real.exp (s ^ 2 * c ^ 2 / 2) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 𝔼 a', g a' := ⟨_, rfl⟩
  rw [← hm]
  have hc : 0 ≤ c :=
    (abs_nonneg _).trans (hg (Classical.arbitrary α) (Classical.arbitrary α))
  have hdev (a : α) : |g a - m| ≤ c := by
    have e : g a - m = 𝔼 a', (g a - g a') := by
      rw [expect_sub_distrib, expect_const univ_nonempty, hm]
    rw [e]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun a' _ => hg a a')
  have hmean : (𝔼 a, (g a - m)) = 0 := by
    rw [expect_sub_distrib, expect_const univ_nonempty, hm, sub_self]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = |s| * c := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hz (a : α) : |s * (g a - m)| ≤ t := by
    rw [abs_mul, ht]
    exact mul_le_mul_of_nonneg_left (hdev a) (abs_nonneg s)
  rcases ht0.eq_or_lt with h0 | hpos
  · have hz0 (a : α) : s * (g a - m) = 0 := by
      have h := hz a
      rw [← h0] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    simp only [hz0, Real.exp_zero]
    rw [expect_const univ_nonempty]
    exact Real.one_le_exp (by positivity)
  · have e (a : α) : Real.cosh t + s * (g a - m) / t * Real.sinh t =
        Real.cosh t + (s / t * Real.sinh t) * (g a - m) := by ring
    calc (𝔼 a, Real.exp (s * (g a - m)))
        ≤ 𝔼 a, (Real.cosh t + s * (g a - m) / t * Real.sinh t) :=
          expect_le_expect fun a _ => exp_le_cosh_add t _ hpos (hz a)
      _ = Real.cosh t := by
        simp only [e]
        rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect, hmean, mul_zero,
          add_zero]
      _ ≤ Real.exp (t ^ 2 / 2) := Real.cosh_le_exp_half_sq t
      _ = Real.exp (s ^ 2 * c ^ 2 / 2) := by rw [ht, mul_pow, sq_abs]

/-! ## The moment generating function -/

/-- The moment generating function of a function with bounded differences
depending on the coordinates in `J`. -/
theorem mgf_bound (s : ℝ) {c : ℝ} (J : Finset ι) :
    ∀ f : (ι → α) → ℝ,
      (∀ X X' : ι → α, (∀ i ∈ J, X i = X' i) → f X = f X') →
      (∀ (X X' : ι → α) (i : ι), (∀ i', i' ≠ i → X' i' = X i') → |f X - f X'| ≤ c) →
      (𝔼 X, Real.exp (s * (f X - 𝔼 X', f X'))) ≤ Real.exp (s ^ 2 * J.card * c ^ 2 / 2) := by
  induction J using Finset.induction_on with
  | empty =>
    intro f hdep _
    have hconst (X : ι → α) : f X = 𝔼 X', f X' := by
      have h (X' : ι → α) : f X' = f X := hdep X' X (by simp)
      simp only [h]
      rw [expect_const univ_nonempty]
    have e (X : ι → α) : f X - 𝔼 X', f X' = 0 := sub_eq_zero.mpr (hconst X)
    simp only [e, mul_zero, Real.exp_zero, card_empty, Nat.cast_zero, zero_mul, zero_div]
    rw [expect_const univ_nonempty]
  | insert i J hi ih =>
    intro f hdep hdiff
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 𝔼 X', f X' := ⟨_, rfl⟩
    rw [← hm]
    obtain ⟨f', hf'⟩ : ∃ f' : (ι → α) → ℝ, ∀ X, f' X = 𝔼 a, f (Function.update X i a) :=
      ⟨_, fun _ => rfl⟩
    have hm' : (𝔼 X, f' X) = m := by
      simp only [hf']
      rw [hm]
      exact expect_update i f
    have hdep' : ∀ X X' : ι → α, (∀ i' ∈ J, X i' = X' i') → f' X = f' X' := by
      intro X X' h
      rw [hf', hf']
      refine expect_congr rfl fun a _ => hdep _ _ fun i' hi' => ?_
      rcases mem_insert.mp hi' with rfl | h'
      · simp
      · have hne : i' ≠ i := fun e => hi (e ▸ h')
        simp [Function.update_of_ne hne, h i' h']
    have hdiff' : ∀ (X X' : ι → α) (i₀ : ι), (∀ i', i' ≠ i₀ → X' i' = X i') →
        |f' X - f' X'| ≤ c := by
      intro X X' i₀ h
      rw [hf', hf', ← expect_sub_distrib]
      refine (abs_expect_le _ _).trans
        (expect_le univ_nonempty fun a _ => hdiff _ _ i₀ fun i' hi' => ?_)
      by_cases e : i' = i
      · subst e
        simp
      · simp [Function.update_of_ne e, h i' hi']
    have hih := ih f' hdep' hdiff'
    rw [hm'] at hih
    have hstep (X : ι → α) : (𝔼 a, Real.exp (s * (f (Function.update X i a) - m))) ≤
        Real.exp (s * (f' X - m)) * Real.exp (s ^ 2 * c ^ 2 / 2) := by
      have h1 := mgf_one (fun a => f (Function.update X i a)) (c := c)
        (fun a a' => hdiff _ _ i fun i' hi' => by simp [Function.update_of_ne hi']) s
      beta_reduce at h1
      rw [← hf'] at h1
      have h2 (a : α) : Real.exp (s * (f (Function.update X i a) - m)) =
          Real.exp (s * (f' X - m)) * Real.exp (s * (f (Function.update X i a) - f' X)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simp only [h2]
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    calc (𝔼 X, Real.exp (s * (f X - m)))
        = 𝔼 X, 𝔼 a, Real.exp (s * (f (Function.update X i a) - m)) :=
          (expect_update i fun X => Real.exp (s * (f X - m))).symm
      _ ≤ 𝔼 X, Real.exp (s * (f' X - m)) * Real.exp (s ^ 2 * c ^ 2 / 2) :=
          expect_le_expect fun X _ => hstep X
      _ = (𝔼 X, Real.exp (s * (f' X - m))) * Real.exp (s ^ 2 * c ^ 2 / 2) :=
          (expect_mul _ _ _).symm
      _ ≤ Real.exp (s ^ 2 * J.card * c ^ 2 / 2) * Real.exp (s ^ 2 * c ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hih (Real.exp_pos _).le
      _ = Real.exp (s ^ 2 * (insert i J).card * c ^ 2 / 2) := by
        rw [← Real.exp_add, card_insert_of_notMem hi]
        congr 1
        push_cast
        ring

/-- The bounded-differences inequality on a finite product space. -/
theorem tail_bound (f : (ι → α) → ℝ) (J : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (hdep : ∀ X X' : ι → α, (∀ i ∈ J, X i = X' i) → f X = f X')
    (hdiff : ∀ (X X' : ι → α) (i : ι), (∀ i', i' ≠ i → X' i' = X i') → |f X - f X'| ≤ c)
    {y : ℝ} (hy : 0 ≤ y) :
    ((univ.filter fun X : ι → α => (𝔼 X', f X') + y ≤ f X).card : ℝ) / Fintype.card (ι → α)
      ≤ Real.exp (-(y ^ 2) / (2 * J.card * c ^ 2)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 𝔼 X', f X' := ⟨_, rfl⟩
  have hmgf := mgf_bound (c := c) (y / (J.card * c ^ 2)) J f hdep hdiff
  rw [← hm] at hmgf ⊢
  have hN : (0 : ℝ) < Fintype.card (ι → α) := by exact_mod_cast Fintype.card_pos
  by_cases hD : (2 * (J.card : ℝ) * c ^ 2) = 0
  · rw [hD, div_zero, Real.exp_zero, div_le_one hN]
    exact_mod_cast card_le_univ _
  have hK : (J.card : ℝ) ≠ 0 := fun h => hD (by rw [h]; ring)
  have hc' : c ≠ 0 := fun h => hD (by rw [h]; ring)
  have hK0 : (0 : ℝ) < J.card := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hK)
  have hc0 : 0 < c := lt_of_le_of_ne hc (Ne.symm hc')
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = y / (J.card * c ^ 2) := ⟨_, rfl⟩
  rw [← hs] at hmgf
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hmark := card_filter_le_sum (fun X : ι → α => m + y ≤ f X)
    (fun X => Real.exp (s * (f X - m)) * Real.exp (-(s * y))) (fun X => by positivity)
    (fun X hX => by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have := mul_nonneg hs0 (sub_nonneg.mpr hX)
      linarith)
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hN] at hmgf
  rw [div_le_iff₀ hN]
  calc ((univ.filter fun X : ι → α => m + y ≤ f X).card : ℝ)
      ≤ ∑ X, Real.exp (s * (f X - m)) * Real.exp (-(s * y)) := hmark
    _ = (∑ X, Real.exp (s * (f X - m))) * Real.exp (-(s * y)) := (sum_mul _ _ _).symm
    _ ≤ Real.exp (s ^ 2 * J.card * c ^ 2 / 2) * Fintype.card (ι → α) * Real.exp (-(s * y)) :=
        mul_le_mul_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = Real.exp (-(y ^ 2) / (2 * J.card * c ^ 2)) * Fintype.card (ι → α) := by
      rw [mul_right_comm, ← Real.exp_add]
      congr 2
      rw [hs]
      field_simp
      ring

end General

/-! ## Row laws under resampling the free bits -/

variable {b B : ℕ}

/-- The assignment with the rows of `Z` on the bits in `Φ` and those of `X₀`
elsewhere. -/
def merge (Φ : Finset (Fin B × Fin b)) (X₀ Z : Addr b B) : Addr b B :=
  fun i j => if (i, j) ∈ Φ then Z i j else X₀ i j

theorem sameOff_merge (Φ : Finset (Fin B × Fin b)) (X₀ Z : Addr b B) :
    SameOff Φ X₀ (merge Φ X₀ Z) := fun i j hij => by simp [merge, hij]

theorem merge_row (Φ : Finset (Fin B × Fin b)) (X₀ : Addr b B) {Z Z' : Addr b B} {i : Fin B}
    (h : Z i = Z' i) : merge Φ X₀ Z i = merge Φ X₀ Z' i := by
  funext j
  simp only [merge, h]

/-- Resampling the bits in `Φ` preserves the uniform law (sum form). -/
theorem sum_merge (Φ : Finset (Fin B × Fin b)) (h : Addr b B → ℝ) :
    ∑ X₀ : Addr b B, ∑ Z : Addr b B, h (merge Φ X₀ Z) =
      Fintype.card (Addr b B) * ∑ X, h X := by
  have hinv : Function.Involutive
      (fun p : Addr b B × Addr b B => (merge Φ p.1 p.2, merge Φ p.2 p.1)) := by
    rintro ⟨X, Z⟩
    refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_) <;>
      by_cases hij : (i, j) ∈ Φ <;> simp [merge, hij]
  calc ∑ X₀ : Addr b B, ∑ Z : Addr b B, h (merge Φ X₀ Z)
      = ∑ p : Addr b B × Addr b B, h (merge Φ p.1 p.2) :=
        (Fintype.sum_prod_type (fun p : Addr b B × Addr b B => h (merge Φ p.1 p.2))).symm
    _ = ∑ p : Addr b B × Addr b B, h p.1 := Equiv.sum_comp hinv.toPerm (fun p => h p.1)
    _ = ∑ X : Addr b B, ∑ _Z : Addr b B, h X := Fintype.sum_prod_type _
    _ = Fintype.card (Addr b B) * ∑ X, h X := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_sum]

/-- A probability is at most `ε` if it is so after resampling the bits in `Φ`,
whatever the other bits. -/
theorem prob_le_of_merge (Φ : Finset (Fin B × Fin b)) (E : Addr b B → Prop) [DecidablePred E]
    (ε : ℝ)
    (key : ∀ X₀ : Addr b B, ((univ.filter fun Z : Addr b B => E (merge Φ X₀ Z)).card : ℝ) ≤
      ε * Fintype.card (Addr b B)) :
    ((univ.filter E).card : ℝ) / Fintype.card (Addr b B) ≤ ε := by
  have hN : (0 : ℝ) < Fintype.card (Addr b B) := by exact_mod_cast Fintype.card_pos
  have h1 := sum_merge Φ (fun X => if E X then (1 : ℝ) else 0)
  simp only [sum_boole] at h1
  have h2 : ∑ X₀ : Addr b B, ((univ.filter fun Z : Addr b B => E (merge Φ X₀ Z)).card : ℝ) ≤
      ∑ _X₀ : Addr b B, ε * Fintype.card (Addr b B) := sum_le_sum fun X₀ _ => key X₀
  rw [h1, sum_const, card_univ, nsmul_eq_mul] at h2
  rw [div_le_iff₀ hN]
  exact le_of_mul_le_mul_left h2 hN

theorem rowLaw_congr_row (F : Finset (Fin B × Fin b)) {X X' : Addr b B} (i : Fin B)
    (h : X i = X' i) (a : Word b) : rowLaw F X i a = rowLaw F X' i a := by
  unfold rowLaw
  rw [h]

theorem rowLaw_of_sameOff {Φ : Finset (Fin B × Fin b)} {X X' : Addr b B} (h : SameOff Φ X X')
    (i : Fin B) (a : Word b) : rowLaw Φ X' i a = rowLaw Φ X i a := by
  unfold rowLaw
  exact if_congr (forall_congr' fun j => forall_congr' fun hj => by rw [h i j hj]) rfl rfl

theorem rowLaw_sq (F : Finset (Fin B × Fin b)) (X : Addr b B) (i : Fin B) (a : Word b) :
    rowLaw F X i a ^ 2 =
      ((2 : ℝ) ^ (univ.filter fun j => (i, j) ∈ F).card)⁻¹ * rowLaw F X i a := by
  unfold rowLaw
  split_ifs <;> ring

theorem sum_rowLaw_sq (F : Finset (Fin B × Fin b)) (X : Addr b B) (i : Fin B) :
    ∑ a, rowLaw F X i a ^ 2 = ((2 : ℝ) ^ (univ.filter fun j => (i, j) ∈ F).card)⁻¹ := by
  simp only [rowLaw_sq]
  rw [← mul_sum, rowLaw_sum, mul_one]

/-- Averaging the final row law over the values of the bits in `Φ` gives the
first-stage row law. -/
theorem expect_rowLaw_merge {Φ F₀ : Finset (Fin B × Fin b)} (hsub : F₀ ⊆ Φ) (X₀ : Addr b B)
    (i : Fin B) (a : Word b) :
    (𝔼 w : Word b, rowLaw F₀ (merge Φ X₀ (fun _ => w)) i a) = rowLaw Φ X₀ i a := by
  by_cases hA : ∀ j, (i, j) ∉ Φ → a j = X₀ i j
  · obtain ⟨S, hS⟩ : ∃ S : Finset (Fin b), S = univ.filter fun j => (i, j) ∈ F₀ := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : Finset (Fin b), P = univ.filter fun j => (i, j) ∈ Φ := ⟨_, rfl⟩
    have hSP : S ⊆ P := by
      intro j hj
      rw [hS, mem_filter] at hj
      rw [hP, mem_filter]
      exact ⟨mem_univ _, hsub hj.2⟩
    have hT : rowLaw Φ X₀ i a = ((2 : ℝ) ^ P.card)⁻¹ := by
      unfold rowLaw
      rw [hP]
      split_ifs
      rfl
    have hcond (w : Word b) : (∀ j, (i, j) ∉ F₀ → a j = merge Φ X₀ (fun _ => w) i j) ↔
        ∀ j, j ∉ (P \ S)ᶜ → w j = a j := by
      constructor
      · intro h j hj
        rw [mem_compl, not_not, mem_sdiff, hP, hS, mem_filter, mem_filter] at hj
        have h1 := h j fun h' => hj.2 ⟨mem_univ _, h'⟩
        simp only [merge, hj.1.2, ↓reduceIte] at h1
        exact h1.symm
      · intro h j hj
        by_cases hΦ : (i, j) ∈ Φ
        · have h1 := h j (by
            rw [mem_compl, not_not, mem_sdiff, hP, hS, mem_filter, mem_filter]
            exact ⟨⟨mem_univ _, hΦ⟩, fun h' => hj h'.2⟩)
          simp only [merge, hΦ, ↓reduceIte]
          exact h1.symm
        · simp only [merge, hΦ, ↓reduceIte]
          exact hA j hΦ
    have hterm (w : Word b) : rowLaw F₀ (merge Φ X₀ (fun _ => w)) i a =
        if (∀ j, j ∉ (P \ S)ᶜ → w j = a j) then ((2 : ℝ) ^ S.card)⁻¹ else 0 := by
      unfold rowLaw
      rw [← hS]
      exact if_congr (hcond w) rfl rfl
    have hk : (P \ S)ᶜ.card + P.card = b + S.card := by
      have h1 := card_compl_add_card (P \ S)
      have h2 := card_sdiff_add_card_eq_card hSP
      rw [Fintype.card_fin] at h1
      omega
    have hk' : (2 : ℝ) ^ (P \ S)ᶜ.card * 2 ^ P.card = 2 ^ b * 2 ^ S.card := by
      rw [← pow_add, ← pow_add, hk]
    have hW : (Fintype.card (Word b) : ℝ) = 2 ^ b := by simp
    simp only [hterm]
    rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, card_agreeOff,
      hT, hW]
    push_cast
    field_simp
    linarith
  · have hT : rowLaw Φ X₀ i a = 0 := by
      unfold rowLaw
      split_ifs
      rfl
    have hterm (w : Word b) : rowLaw F₀ (merge Φ X₀ (fun _ => w)) i a = 0 := by
      have hneg : ¬ ∀ j, (i, j) ∉ F₀ → a j = merge Φ X₀ (fun _ => w) i j := by
        intro h
        refine hA fun j hj => ?_
        have h1 := h j fun h' => hj (hsub h')
        simp only [merge, hj, ↓reduceIte] at h1
        exact h1
      unfold rowLaw
      split_ifs
      rfl
    simp only [hterm, hT]
    exact expect_const univ_nonempty _

/-! ## The pooled deviation -/

/-- The L1 distance between the sum of the final row laws and the sum of the
first-stage row laws over the rows `R₀`, after resampling the bits in `Φ`. -/
def pooled (Φ F₀ : Finset (Fin B × Fin b)) (R₀ : Finset (Fin B)) (X₀ Z : Addr b B) : ℝ :=
  ∑ a : Word b, |∑ i ∈ R₀, (rowLaw F₀ (merge Φ X₀ Z) i a - rowLaw Φ X₀ i a)|

theorem pooled_dep (Φ F₀ : Finset (Fin B × Fin b)) (R₀ : Finset (Fin B)) (X₀ : Addr b B)
    (Z Z' : Addr b B) (h : ∀ i ∈ R₀, Z i = Z' i) :
    pooled Φ F₀ R₀ X₀ Z = pooled Φ F₀ R₀ X₀ Z' := by
  unfold pooled
  refine sum_congr rfl fun a _ => congrArg abs (sum_congr rfl fun i hi => ?_)
  rw [rowLaw_congr_row F₀ i (merge_row Φ X₀ (h i hi)) a]

theorem pooled_diff (Φ F₀ : Finset (Fin B × Fin b)) (R₀ : Finset (Fin B)) (X₀ : Addr b B)
    (Z Z' : Addr b B) (i₀ : Fin B) (h : ∀ i', i' ≠ i₀ → Z' i' = Z i') :
    |pooled Φ F₀ R₀ X₀ Z - pooled Φ F₀ R₀ X₀ Z'| ≤ 2 := by
  have hpt (a : Word b) :
      |(∑ i ∈ R₀, (rowLaw F₀ (merge Φ X₀ Z) i a - rowLaw Φ X₀ i a)) -
        ∑ i ∈ R₀, (rowLaw F₀ (merge Φ X₀ Z') i a - rowLaw Φ X₀ i a)| ≤
      rowLaw F₀ (merge Φ X₀ Z) i₀ a + rowLaw F₀ (merge Φ X₀ Z') i₀ a := by
    have e : (∑ i ∈ R₀, (rowLaw F₀ (merge Φ X₀ Z) i a - rowLaw Φ X₀ i a)) -
        ∑ i ∈ R₀, (rowLaw F₀ (merge Φ X₀ Z') i a - rowLaw Φ X₀ i a) =
        ∑ i ∈ R₀, (rowLaw F₀ (merge Φ X₀ Z) i a - rowLaw F₀ (merge Φ X₀ Z') i a) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h0 := rowLaw_nonneg F₀ (merge Φ X₀ Z) i₀ a
    have h0' := rowLaw_nonneg F₀ (merge Φ X₀ Z') i₀ a
    rw [e]
    calc |∑ i ∈ R₀, (rowLaw F₀ (merge Φ X₀ Z) i a - rowLaw F₀ (merge Φ X₀ Z') i a)|
        ≤ ∑ i ∈ R₀, |rowLaw F₀ (merge Φ X₀ Z) i a - rowLaw F₀ (merge Φ X₀ Z') i a| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |rowLaw F₀ (merge Φ X₀ Z) i a - rowLaw F₀ (merge Φ X₀ Z') i a| :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
      _ = |rowLaw F₀ (merge Φ X₀ Z) i₀ a - rowLaw F₀ (merge Φ X₀ Z') i₀ a| :=
          Fintype.sum_eq_single i₀ fun i hi => by
            rw [rowLaw_congr_row F₀ i (merge_row Φ X₀ (h i hi)) a, sub_self, abs_zero]
      _ ≤ _ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  unfold pooled
  rw [← sum_sub_distrib]
  calc abs (∑ a : Word b, (|∑ i ∈ R₀, (rowLaw F₀ (merge Φ X₀ Z) i a - rowLaw Φ X₀ i a)| -
          |∑ i ∈ R₀, (rowLaw F₀ (merge Φ X₀ Z') i a - rowLaw Φ X₀ i a)|))
      ≤ ∑ a : Word b, abs (|∑ i ∈ R₀, (rowLaw F₀ (merge Φ X₀ Z) i a - rowLaw Φ X₀ i a)| -
          |∑ i ∈ R₀, (rowLaw F₀ (merge Φ X₀ Z') i a - rowLaw Φ X₀ i a)|) :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Word b,
          (rowLaw F₀ (merge Φ X₀ Z) i₀ a + rowLaw F₀ (merge Φ X₀ Z') i₀ a) :=
        sum_le_sum fun a _ => (abs_abs_sub_abs_le _ _).trans (hpt a)
    _ = 2 := by
      rw [sum_add_distrib, rowLaw_sum, rowLaw_sum]
      norm_num

/-- The mean of the pooled deviation. -/
theorem pooled_mean {Φ F₀ : Finset (Fin B × Fin b)} (hsub : F₀ ⊆ Φ) (X₀ : Addr b B)
    (R₀ : Finset (Fin B)) (u : ℕ)
    (hu : ∀ i ∈ R₀, u ≤ (univ.filter fun j : Fin b => (i, j) ∈ F₀).card) :
    (𝔼 Z : Addr b B, pooled Φ F₀ R₀ X₀ Z) ≤ Real.sqrt (2 ^ b * R₀.card / 2 ^ u) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin B → Word b → Word b → ℝ, ∀ i w a,
      d i w a = rowLaw F₀ (merge Φ X₀ (fun _ => w)) i a - rowLaw Φ X₀ i a :=
    ⟨_, fun _ _ _ => rfl⟩
  have hS (Z : Addr b B) : pooled Φ F₀ R₀ X₀ Z = ∑ a : Word b, |∑ i ∈ R₀, d i (Z i) a| := by
    unfold pooled
    refine sum_congr rfl fun a _ => congrArg abs (sum_congr rfl fun i _ => ?_)
    rw [hd]
    rfl
  simp only [hS]
  have hd0 (i : Fin B) (a : Word b) : (𝔼 w, d i w a) = 0 := by
    simp only [hd]
    rw [expect_sub_distrib, expect_const univ_nonempty, expect_rowLaw_merge hsub, sub_self]
  have hvar : ∀ i ∈ R₀, ∑ a, 𝔼 w, d i w a ^ 2 ≤ ((2 : ℝ) ^ u)⁻¹ := by
    intro i hi
    calc ∑ a, 𝔼 w, d i w a ^ 2
        ≤ ∑ a, 𝔼 w : Word b, rowLaw F₀ (merge Φ X₀ (fun _ => w)) i a ^ 2 :=
          sum_le_sum fun a _ => by
            simp only [hd]
            exact expect_sub_sq_le _ _ (expect_rowLaw_merge hsub X₀ i a)
      _ = 𝔼 w : Word b, ∑ a, rowLaw F₀ (merge Φ X₀ (fun _ => w)) i a ^ 2 :=
          (expect_sum_comm _ _ _).symm
      _ = 𝔼 _w : Word b, ((2 : ℝ) ^ (univ.filter fun j => (i, j) ∈ F₀).card)⁻¹ :=
          expect_congr rfl fun w _ => sum_rowLaw_sq _ _ _
      _ = ((2 : ℝ) ^ (univ.filter fun j => (i, j) ∈ F₀).card)⁻¹ := expect_const univ_nonempty _
      _ ≤ ((2 : ℝ) ^ u)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hu i hi))
  have hsq (Z : Addr b B) : (∑ a : Word b, |∑ i ∈ R₀, d i (Z i) a|) ^ 2 ≤
      2 ^ b * ∑ a : Word b, (∑ i ∈ R₀, d i (Z i) a) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Word b)))
      (f := fun a => |∑ i ∈ R₀, d i (Z i) a|)
    simp only [sq_abs, card_univ] at h
    have hW : (Fintype.card (Word b) : ℝ) = 2 ^ b := by simp
    rw [hW] at h
    exact h
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  calc (𝔼 Z : Addr b B, ∑ a : Word b, |∑ i ∈ R₀, d i (Z i) a|) ^ 2
      ≤ 𝔼 Z : Addr b B, (∑ a : Word b, |∑ i ∈ R₀, d i (Z i) a|) ^ 2 := sq_expect_le _
    _ ≤ 𝔼 Z : Addr b B, 2 ^ b * ∑ a : Word b, (∑ i ∈ R₀, d i (Z i) a) ^ 2 :=
        expect_le_expect fun Z _ => hsq Z
    _ = 2 ^ b * ∑ a : Word b, 𝔼 Z : Addr b B, (∑ i ∈ R₀, d i (Z i) a) ^ 2 := by
        rw [← mul_expect, expect_sum_comm]
    _ = 2 ^ b * ∑ a : Word b, ∑ i ∈ R₀, 𝔼 w, d i w a ^ 2 := by
        congr 1
        exact sum_congr rfl fun a _ => expect_sq_sum R₀ (fun i w => d i w a) fun i _ => hd0 i a
    _ = 2 ^ b * ∑ i ∈ R₀, ∑ a : Word b, 𝔼 w, d i w a ^ 2 := by rw [sum_comm]
    _ ≤ 2 ^ b * ∑ _i ∈ R₀, ((2 : ℝ) ^ u)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_le_sum hvar) (by positivity)
    _ = 2 ^ b * R₀.card / 2 ^ u := by
        rw [sum_const, nsmul_eq_mul]
        ring

end BoundedDiff

open BoundedDiff

variable {b B : ℕ}

/-- **Bounded differences on rows** (McDiarmid's inequality). A function of a
uniform address assignment that depends only on the rows in `J` and changes by
at most `c` when one row changes exceeds its mean by `y` with probability at
most `exp (-y² / (2 |J| c²))`. -/
theorem bounded_diff (f : Addr b B → ℝ) (J : Finset (Fin B)) {c : ℝ} (hc : 0 ≤ c)
    (hdep : ∀ X X' : Addr b B, (∀ i ∈ J, X i = X' i) → f X = f X')
    (hdiff : ∀ (X X' : Addr b B) (i : Fin B), (∀ i', i' ≠ i → X' i' = X i') → |f X - f X'| ≤ c)
    {y : ℝ} (hy : 0 ≤ y) :
    ((univ.filter fun X : Addr b B => (𝔼 X', f X') + y ≤ f X).card : ℝ) / Fintype.card (Addr b B)
      ≤ Real.exp (-(y ^ 2) / (2 * J.card * c ^ 2)) :=
  tail_bound f J hc hdep hdiff hy

/-- **Pooled row laws in L1** ("pooling under deletion"). `Φ` is the set of
bits free after a first stage; the final free set `F X ⊆ Φ` and the retained
rows `R X` are determined by the bits outside `Φ`, and every retained row keeps
at least `u` free bits. Then, except with probability `exp (-n x² / 8)`, either
fewer than `n` rows are retained or the L1 distance between the sum of the
final row laws and the sum of the first-stage row laws of the retained rows is
below `sqrt (2^b |R| / 2^u) + x |R|`. -/
theorem pooled_l1_tail (Φ : Finset (Fin B × Fin b))
    (F : Addr b B → Finset (Fin B × Fin b)) (R : Addr b B → Finset (Fin B))
    (hF : ∀ X X', SameOff Φ X X' → F X' = F X) (hR : ∀ X X', SameOff Φ X X' → R X' = R X)
    (hsub : ∀ X, F X ⊆ Φ) (u : ℕ)
    (hu : ∀ X, ∀ i ∈ R X, u ≤ (univ.filter fun j : Fin b => (i, j) ∈ F X).card)
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((univ.filter fun X : Addr b B => n ≤ (R X).card ∧
        Real.sqrt (2 ^ b * (R X).card / 2 ^ u) + x * (R X).card ≤
          ∑ a : Word b, |∑ i ∈ R X, (rowLaw (F X) X i a - rowLaw Φ X i a)|).card : ℝ)
      / Fintype.card (Addr b B) ≤ Real.exp (-(n * x ^ 2) / 8) := by
  have hN : (0 : ℝ) < Fintype.card (Addr b B) := by exact_mod_cast Fintype.card_pos
  refine prob_le_of_merge Φ _ _ fun X₀ => ?_
  have hFm (Z : Addr b B) : F (merge Φ X₀ Z) = F X₀ := hF _ _ (sameOff_merge Φ X₀ Z)
  have hRm (Z : Addr b B) : R (merge Φ X₀ Z) = R X₀ := hR _ _ (sameOff_merge Φ X₀ Z)
  have hTm (Z : Addr b B) (i : Fin B) (a : Word b) :
      rowLaw Φ (merge Φ X₀ Z) i a = rowLaw Φ X₀ i a :=
    rowLaw_of_sameOff (sameOff_merge Φ X₀ Z) i a
  by_cases hn : n ≤ (R X₀).card
  · have hmean := pooled_mean (hsub X₀) X₀ (R X₀) u (hu X₀)
    have hbd := tail_bound (pooled Φ (F X₀) (R X₀) X₀) (R X₀) (c := 2) (by norm_num)
      (pooled_dep Φ (F X₀) (R X₀) X₀) (pooled_diff Φ (F X₀) (R X₀) X₀)
      (y := x * (R X₀).card) (by positivity)
    rw [div_le_iff₀ hN] at hbd
    have hle : -((x * ((R X₀).card : ℝ)) ^ 2) / (2 * (R X₀).card * 2 ^ 2) ≤ -(n * x ^ 2) / 8 := by
      have hn' : (n : ℝ) ≤ (R X₀).card := Nat.cast_le.mpr hn
      by_cases hr : ((R X₀).card : ℝ) = 0
      · have hn0 : (n : ℝ) = 0 := le_antisymm (hr ▸ hn') (Nat.cast_nonneg _)
        rw [hr, hn0]
        simp
      · have e : -((x * ((R X₀).card : ℝ)) ^ 2) / (2 * (R X₀).card * 2 ^ 2) =
            -(((R X₀).card : ℝ) * x ^ 2) / 8 := by
          field_simp
          ring
        rw [e]
        have := mul_le_mul_of_nonneg_right hn' (sq_nonneg x)
        linarith
    calc ((univ.filter fun Z : Addr b B => n ≤ (R (merge Φ X₀ Z)).card ∧
          Real.sqrt (2 ^ b * (R (merge Φ X₀ Z)).card / 2 ^ u) + x * (R (merge Φ X₀ Z)).card ≤
            ∑ a : Word b, |∑ i ∈ R (merge Φ X₀ Z), (rowLaw (F (merge Φ X₀ Z)) (merge Φ X₀ Z) i a -
              rowLaw Φ (merge Φ X₀ Z) i a)|).card : ℝ)
        ≤ ((univ.filter fun Z : Addr b B => (𝔼 Z', pooled Φ (F X₀) (R X₀) X₀ Z') +
            x * (R X₀).card ≤ pooled Φ (F X₀) (R X₀) X₀ Z).card : ℝ) := by
          refine Nat.cast_le.mpr (card_le_card fun Z hZ => ?_)
          simp only [mem_filter, mem_univ, true_and] at hZ ⊢
          have h2 := hZ.2
          rw [hFm, hRm] at h2
          simp only [hTm] at h2
          have h3 : Real.sqrt (2 ^ b * (R X₀).card / 2 ^ u) + x * (R X₀).card ≤
              pooled Φ (F X₀) (R X₀) X₀ Z := h2
          linarith
      _ ≤ Real.exp (-((x * ((R X₀).card : ℝ)) ^ 2) / (2 * (R X₀).card * 2 ^ 2)) *
            Fintype.card (Addr b B) := hbd
      _ ≤ Real.exp (-(n * x ^ 2) / 8) * Fintype.card (Addr b B) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) hN.le
  · rw [filter_false_of_mem fun Z _ hZ => hn (hRm Z ▸ hZ.1), card_empty, Nat.cast_zero]
    exact mul_nonneg (Real.exp_pos _).le hN.le

/-- **First stage against uniform.** For a fixed set `Φ₁` of free bits and
fixed rows `R₀` each having at least `v` free bits, the sum of the row laws of
the rows in `R₀` is within `sqrt (2^b |R₀| / 2^v) + x |R₀|` of `|R₀|` times the
uniform law in L1, except with probability `exp (-|R₀| x² / 8)`. -/
theorem pooled_l1_uniform (Φ₁ : Finset (Fin B × Fin b)) (R₀ : Finset (Fin B)) (v : ℕ)
    (hv : ∀ i ∈ R₀, v ≤ (univ.filter fun j : Fin b => (i, j) ∈ Φ₁).card) {x : ℝ} (hx : 0 ≤ x) :
    ((univ.filter fun X : Addr b B =>
        Real.sqrt (2 ^ b * R₀.card / 2 ^ v) + x * R₀.card ≤
          ∑ a : Word b, |∑ i ∈ R₀, (rowLaw Φ₁ X i a - 1 / 2 ^ b)|).card : ℝ)
      / Fintype.card (Addr b B) ≤ Real.exp (-(R₀.card * x ^ 2) / 8) := by
  have h := pooled_l1_tail (b := b) (B := B) univ (fun _ => Φ₁) (fun _ => R₀)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => subset_univ _) v (fun _ => hv) R₀.card hx
  have hU (X : Addr b B) (i : Fin B) (a : Word b) : rowLaw univ X i a = 1 / 2 ^ b := by
    unfold rowLaw
    simp
  refine le_trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card fun X hX => ?_)) (Nat.cast_nonneg _)) h
  simp only [mem_filter, mem_univ, true_and, hU, le_refl] at hX ⊢
  exact hX

end

end SelectiveLookup

section Audit

open SelectiveLookup

#print axioms bounded_diff
#print axioms pooled_l1_tail
#print axioms pooled_l1_uniform

end Audit
