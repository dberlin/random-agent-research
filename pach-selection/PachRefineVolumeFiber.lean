module

public import PachRefineCompression
public import PachNarrowGain

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Module Finset Real MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ}

lemma fiber_price {q : ℕ} (hq : 0 < q) {b c : ℝ} (pb : 0 < b) (pc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ (t^q)^2 = b/c ∧ (3/t)^q = exp (q*log 3-(log b-log c)/2) := by
  let v := (log b-log c)/(2*q)
  have eq : (q:ℝ)*v = (log b-log c)/2 := by unfold v; field_simp
  refine ⟨exp v,exp_pos _,?_,?_⟩
  · rw [← exp_nat_mul,eq,← exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      exp_sub,exp_log pb,exp_log pc]
  rw [div_pow,← exp_nat_mul,eq,exp_sub,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 3)]

lemma kappa_zero (hd : 0 < d) : ballKappa 0 ≤ 1 := by
  have h := ballKappa_prod_le 0 d (r := 0) (s := 1) (R := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply le_of_mul_le_mul_right _ (ballKappa_pos hd)
  simpa using h

lemma fiber (Y : Fin d → Space d) (S : Finset (Fin d)) (P : Map d)
    (nonempty : 0 < S.card) (pos : 0 < (gramOn Y S).det) (large : ∀ v, ‖v‖ ≤ ‖P v‖)
    (D : Set (Space d)) (bound : ∀ z ∈ D, ‖P z‖ ≤ 3) :
    volume.real D ≤ ballKappa S.card * exp (S.card*log 3-(log (jac P Y S)-log (gramOn Y S).det)/2) *
      volume.real ((sp Y S)ᗮ.orthogonalProjectionOnto '' D) := by
  have count : finrank ℝ (sp Y S) = Fintype.card S := (span_dim Y S pos).trans (Fintype.card_coe S).symm
  let B := (stdOrthonormalBasis ℝ (sp Y S)).reindex (Fintype.equivFinOfCardEq count.symm).symm
  have hp := pos.trans_le (jac_lower P large Y S)
  obtain ⟨t,tp,eq,price⟩ := fiber_price nonempty hp pos
  have gram : (t ^ Fintype.card S)^2 ≤ (Matrix.gram ℝ (fun j : S => P (B j))).det := by
    rw [Fintype.card_coe,eq,compressed Y S P B,mul_div_cancel_left₀ _ pos.ne']
  have cap (z) (hz : z ∈ D) : ‖z‖ ≤ 3 ∧ ‖P z‖ ≤ 3 := ⟨(large z).trans (bound z hz),bound z hz⟩
  have vol := (gram_volume_bounds (sp Y S) P D B B.orthonormal tp gram (R := 3) (ρ := 3)
    (by norm_num) (by norm_num) cap).1
  rw [count,Nat.sub_self,pow_zero,mul_one,Fintype.card_coe,price] at vol
  have dim := (nonempty.trans_le (card_le_univ S)).trans_eq (Fintype.card_fin _)
  rw [mul_assoc (ballKappa 0),mul_assoc (ballKappa 0)] at vol
  have hb := ballKappa_pos nonempty
  exact vol.trans (mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg hb.le (exp_pos _).le) measureReal_nonneg) (kappa_zero dim))

end PachSelection.Refine
