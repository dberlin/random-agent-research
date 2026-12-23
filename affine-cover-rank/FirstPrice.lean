import LogCommunication
import Headlines

namespace AffineCoverRank.Flats
open Real Finset
noncomputable section

theorem LogCommunication.mono {X Y : Type} [Fintype X] [Fintype Y] {A : Matrix X Y ℝ}
    {n : ℕ} {K K' : ℝ} (h : LogCommunication A n K) (hr : 1 ≤ A.rank) (le : K ≤ K') :
    LogCommunication A n K' := by
  have hr' : 1 ≤ (A.rank : ℝ) := by exact_mod_cast hr
  have hv := zero_le_one.trans (loglog_one hr')
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right le hv), h.2.1,
    h.2.2.trans (mul_le_mul_of_nonneg_right (add_le_add_left le 1) hv)⟩

/-- A common constant for the count estimate and the stronger communication bound. -/
def firstCountFactor (α δ H : ℝ) : ℝ :=
  let Q := 2^21 * (1 + H + |logb 2 (8*((3:ℝ)^H / α^H)/δ)|)^2 / δ
  let P := 5700 * Q^2
  max (|Mδ δ| * H^3 / α) (4*P*(3+logb 2 P)/α)

/-- Corollary 1 for polynomially many affine pieces. -/
theorem first_price {n s : ℕ} {α δ H : ℝ} (f : Cube n → ℝ) (bit : ∀ z, f z = 1 ∨ f z = -1)
    (X Y : Finset (Cube n)) (D : Fin s → Space n) (a : Fin s → Cube n) (hs : 1 ≤ s)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+a i ∈ D i) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (hn : 1 ≤ n) (ha : 0 < α) (large : α*n ≤ logb 2 (sp f)) (hh : 1 ≤ H)
    (hc : logb 2 (2*s) ≤ H*logb 2 (2+n)) :
    let u := logb 2 (2+n)
    let v := logb 2 (2+(tbl f X Y).rank)
    let K := firstCountFactor α δ H
    (n:ℝ) ≤ K*u^2*(u+v) ∧ LogCommunication (tbl f X Y) n K := by
  intro u v K
  have hf := sign_ne_zero bit
  have hr := (spectral_entropy_rank f hf X Y hδ h1 floor).1
  let r : ℝ := (tbl f X Y).rank
  have hr' : 1 ≤ r := by unfold r; exact_mod_cast hr
  have ns : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ H := by linarith
  constructor
  · have hu : 0 ≤ u := logb_nonneg (by norm_num) (by linarith)
    have hv : 0 ≤ v := logb_nonneg (by norm_num) (show 1 ≤ 2+r by linarith)
    have hs' : 0 ≤ logb 2 (2*s) := logb_nonneg (by norm_num) (by linarith)
    have hsr : 0 ≤ logb 2 (2*s*r) := logb_nonneg (by norm_num) (by nlinarith)
    have hsum : logb 2 (2*s*r) ≤ H*(u+v) := by
      rw [logb_mul (by positivity) (by linarith), mul_add]
      exact add_le_add hc ((logb_le_logb_of_le (by norm_num) (by linarith : 0 < r)
        (show r ≤ 2+r by linarith)).trans (le_mul_of_one_le_left hv hh))
    calc
      (n:ℝ) ≤ |Mδ δ| * H^3 / α * u^2 * (u+v) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm (n:ℝ)]
        refine (large.trans (count_rank f hf X Y D a hs pieces hδ h1 floor)).trans ?_
        calc
          _ ≤ |Mδ δ| * (H*u)^2 * (H*(u+v)) :=
            mul_le_mul (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hs' hc 2)
              (sq_nonneg _) (abs_nonneg _)) hsum hsr (by positivity)
          _ = _ := by ring
      _ ≤ K*u^2*(u+v) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (by positivity)
  · have poly : (s:ℝ) ≤ (3:ℝ)^H * (n:ℝ)^H := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      calc
        (s:ℝ) ≤ 2*s := by linarith
        _ ≤ (2+(n:ℝ))^H := by
          apply (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
          rw [logb_rpow_eq_mul_logb_of_pos (by positivity)]
          exact hc
        _ ≤ (3*(n:ℝ))^H := Real.rpow_le_rpow (by positivity) (by linarith) hp
    exact (polynomial_communication f bit X Y D a pieces hδ h1 floor hn ha large hs
      (by positivity) hp poly).mono hr (le_max_right _ _)

end
end AffineCoverRank.Flats
