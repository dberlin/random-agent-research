module

public import LookupTelescope

@[expose] public section

namespace PrimeLookup

open scoped BigOperators
open Real (exp log)

noncomputable section

variable {U I : Type*} [Fintype U] [DecidableEq U]

/-- A fixed sign row tested against the uniform Boolean table. -/
theorem lookupSign_mgf (v : U → ℝ) (hv : ∀ u, |v u| = 1) (t : ℝ) :
    (𝔼 y : U → Bool, exp (t * ∑ u, lookupSign (y u) * v u)) ≤
      exp (Fintype.card U * (t ^ 2 / 2)) := by
  have h (u : U) : (∑ b : Bool, exp (t * (lookupSign b * v u))) = 2 * Real.cosh t := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hv u) with e | e <;>
      simp [lookupSign, e, Real.cosh_eq] <;> ring
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, Real.exp_nat_mul]
  simp only [Finset.mul_sum, Real.exp_sum]
  rw [← Fintype.prod_sum (fun u (b : Bool) => exp (t * (lookupSign b * v u)))]
  simp only [h, Finset.prod_const, Finset.card_univ, mul_pow]
  rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ Fintype.card U ≠ 0)]
  exact pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq t) _

/-- The adaptive choice of a row costs the log of its actual image size, plus
one orientation bit. All logarithms are natural. -/
theorem lookupSign_code (v : (U → Bool) → U → ℝ) (hv : ∀ y u, |v y u| = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    t * (𝔼 y : U → Bool, |∑ u, lookupSign (y u) * v y u|) ≤
      log 2 + log (Finset.univ.image v).card + Fintype.card U * (t ^ 2 / 2) := by
  let S := Finset.univ.image v
  let Z (y : U → Bool) (w : U → ℝ) := t * ∑ u, lookupSign (y u) * w u
  let C := log 2 + log S.card + Fintype.card U * (t ^ 2 / 2)
  have hs : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty.image v)
  have hb : (𝔼 y, exp |Z y (v y)|) ≤ exp C := by
    calc
      _ ≤ 𝔼 y, ∑ w ∈ S, (exp (Z y w) + exp (-Z y w)) := by
        apply Finset.expect_le_expect
        intro y _
        refine (Real.exp_abs_le _).trans ?_
        exact Finset.single_le_sum (f := fun w => exp (Z y w) + exp (-Z y w))
          (fun _ _ => by positivity) (Finset.mem_image_of_mem v (Finset.mem_univ y))
      _ ≤ ∑ _w ∈ S, (exp (Fintype.card U * (t ^ 2 / 2)) +
          exp (Fintype.card U * (t ^ 2 / 2))) := by
        rw [Finset.expect_sum_comm]
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw
        rw [Finset.expect_add_distrib]
        refine add_le_add (lookupSign_mgf _ (hv y) t) ?_
        simpa only [Z, neg_mul, neg_sq] using lookupSign_mgf _ (hv y) (-t)
      _ = exp C := by
        rw [Finset.sum_const, nsmul_eq_mul]
        unfold C
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hs]
        ring
  have he : (𝔼 y, (|Z y (v y)| - C + 1)) ≤ 1 := by
    refine (Finset.expect_le_expect (fun y _ => Real.add_one_le_exp (|Z y (v y)| - C))).trans ?_
    simp only [Real.exp_sub, ← Finset.expect_div]
    exact (div_le_one (Real.exp_pos C)).mpr hb
  simp only [Z, abs_mul, abs_of_nonneg ht, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Fintype.expect_const, ← Finset.mul_expect] at he
  change _ ≤ C
  linarith only [he]

variable [Fintype I] [DecidableEq I]

/-- Count the distinct answer rows at a fixed outside address assignment. -/
def lookupRowCount (V : (U → Bool) → (I → U) → ℝ) (i : I) (x : I → U) : ℕ :=
  (Finset.univ.image fun y u => V y (Function.update x i u)).card

/-- A bound on the mean log support controls the expected absolute correlation.
The exponential tilt is shared by all outside assignments. -/
theorem lookupRow_le_of_mean_log (V : (U → Bool) → (I → U) → ℝ)
    (hv : ∀ y x, |V y x| = 1) (i : I) {H : ℝ}
    (hH : (𝔼 x, log (lookupRowCount V i x)) ≤ H) :
    lookupRow id V i ≤ Real.sqrt (2 * (log 2 + H) / Fintype.card U) := by
  rcases isEmpty_or_nonempty U with h | hU
  · have : IsEmpty (I → U) := ⟨fun x => h.false (x i)⟩
    simp [lookupRow]
  let t := lookupRow id V i
  have ht : 0 ≤ t := Finset.expect_nonneg fun _ _ => abs_nonneg _
  have hn : 0 < (Fintype.card U : ℝ) := by positivity
  let A (x : I → U) (y : U → Bool) := |∑ u, lookupSign (y u) * V y (Function.update x i u)|
  have he : t = (𝔼 x, 𝔼 y, A x y) / Fintype.card U := by
    unfold t lookupRow
    rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    simp only [A, id_eq, Fintype.expect_eq_sum_div_card (K := ℝ) (ι := U), abs_div,
      abs_of_pos hn, ← Finset.expect_div]
  have h : (𝔼 x, t * (𝔼 y, A x y)) ≤
      𝔼 x, (log 2 + log (lookupRowCount V i x) + Fintype.card U * (t ^ 2 / 2)) := by
    apply Finset.expect_le_expect
    intro x _
    exact lookupSign_code (fun y u => V y (Function.update x i u)) (fun y _ => hv y _) t ht
  rw [← Finset.mul_expect, ← (eq_div_iff hn.ne').mp he, Finset.expect_add_distrib,
    Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_const] at h
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hn).mpr
  change t ^ 2 * _ ≤ _
  linarith only [h, hH]

end

end PrimeLookup
