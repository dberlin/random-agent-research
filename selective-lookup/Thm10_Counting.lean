module

public import Thm10_Cover

/-! Quantitative form of Theorem 10. The error term is explicit also
outside the scaling used in the paper. -/

@[expose] public section
namespace SelectiveLookup.Feedback
open Real
noncomputable section

def countRatio (m d B : ℕ) : ℝ := (parityCount m B : ℝ) / parityCount d B

private theorem rounded {a : ℕ} {x y : ℝ} (hx : 0 < x) (hl : x ≤ a) (hu : (a : ℝ) ≤ y * x) :
    logb 2 x ≤ (Nat.clog 2 a : ℝ) ∧
    (Nat.clog 2 a : ℝ) ≤ logb 2 x + 1 + logb 2 y := by
  have ha := hx.trans_le hl
  have ha1 : (1 : ℝ) ≤ a := by
    have h : 0 < a := by exact_mod_cast ha
    exact_mod_cast h
  have hy : 0 < y := pos_of_mul_pos_left (ha.trans_le hu) hx.le
  have h : ⌈logb 2 (a : ℝ)⌉₊ = Nat.clog 2 a := by
    simpa only [Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 a
  rw [← h]
  constructor
  · exact (Real.logb_le_logb_of_le one_lt_two hx hl).trans (Nat.le_ceil _)
  · have ht := Real.logb_le_logb_of_le (b := 2) one_lt_two ha hu
    rw [Real.logb_mul hy.ne' hx.ne'] at ht
    have hn := Nat.ceil_lt_add_one (Real.logb_nonneg (b := 2) one_lt_two ha1)
    linarith

/-- Uniform in the feedback budget, with no asymptotic assumptions on M/B. -/
theorem counting_comparison (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
    {q : ℕ} (hq : 1 ≤ q) (hqM : q < Fintype.card ι) (hB : 2 * Fintype.card I ≤ Fintype.card ι) :
    let M := Fintype.card ι
    let B := Fintype.card I
    let L := logb 2 (countRatio M (q + 1) B)
    let R := (exactForward (oddVec : (I → ι) → Vec ι) q : ℝ) - 1
    L ≤ R ∧ R ≤ L + 1 + logb 2 ((B + 1 : ℝ) ^ 2 * (2 + B * log M)) := by
  let _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  obtain ⟨x,y,hxy⟩ := oddVec_ne (I := I) hab
  dsimp only
  rw [exactForward_eq _ hxy hq, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  have hD := parity_pos (Nat.succ_pos q) (Fintype.card I)
  have hM := parity_pos (show 0 < Fintype.card ι by omega) (Fintype.card I)
  refine rounded (x := countRatio (Fintype.card ι) (q + 1) (Fintype.card I))
    (by unfold countRatio; positivity) ?_ (affine_upper I hqM hB)
  rw [countRatio, div_le_iff₀ (by positivity)]
  exact_mod_cast counting (ι := ι) I q

/-- In particular the uncertainty is logarithmic in B as soon as
`log M ≤ C B`. The constant does not depend on the feedback budget. -/
theorem counting_log_error (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
    {q : ℕ} (hq : 1 ≤ q) (hqM : q < Fintype.card ι) (hB : 2 * Fintype.card I ≤ Fintype.card ι)
    {C : ℝ} (hC : 0 ≤ C) (hscale : log (Fintype.card ι) ≤ C * Fintype.card I) :
    let M := Fintype.card ι
    let B := Fintype.card I
    let L := logb 2 (countRatio M (q + 1) B)
    let R := (exactForward (oddVec : (I → ι) → Vec ι) q : ℝ) - 1
    L ≤ R ∧ R ≤ L + 1 + logb 2 (2 + C) + 4 * logb 2 (B + 1 : ℝ) := by
  obtain ⟨hl,hu⟩ := counting_comparison ι I hq hqM hB
  refine ⟨hl, hu.trans ?_⟩
  let B := (Fintype.card I : ℝ)
  have hb : 0 ≤ B := Nat.cast_nonneg _
  have lm : 0 ≤ log (Fintype.card ι) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card ι by omega))
  have he : (B + 1) ^ 2 * (2 + B * log (Fintype.card ι)) ≤ (2 + C) * (B + 1) ^ 4 := by
    have h₁ : 2 + B * log (Fintype.card ι) ≤ (2 + C) * (B + 1) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hscale hb, mul_nonneg hC hb]
    apply (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (B + 1))).trans
    exact le_of_eq (by ring)
  have hs := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) he
  rw [Real.logb_mul (by positivity : (2 : ℝ) + C ≠ 0) (by positivity), Real.logb_pow] at hs
  norm_num only [Nat.cast_ofNat] at hs
  dsimp only [B] at hs ⊢
  linarith

end
end SelectiveLookup.Feedback
