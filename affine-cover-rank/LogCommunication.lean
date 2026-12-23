import Headlines
import LinearCommunication
import CodimPrice
import LogInversion

/-! Corollary 3: the constants below are uniform in the dimension, table
and affine pieces. The second case does not require any bound on their count. -/
namespace AffineCoverRank.Flats
open Real Finset
noncomputable section
variable {n s c : ℕ} {δ α B C H : ℝ}

/-- The quantitative dimension and communication conclusions of Corollary 3. -/
def LogCommunication {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X Y ℝ) (n : ℕ) (K : ℝ) : Prop :=
  let r : ℝ := A.rank
  let v := logb 2 (2+r)*logb 2 (logb 2 (4+r))
  (n:ℝ) ≤ K*v ∧ max 1 (logb 2 r) ≤ (commCost A:ℝ) ∧ (commCost A:ℝ) ≤ (K+1)*v

private theorem finish_protocol (f : Cube n → ℝ) (bit : ∀ z, f z = 1 ∨ f z = -1)
    (X Y : Finset (Cube n)) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (large : 0 < logb 2 (sp f)) {K : ℝ}
    (bound : let r : ℝ := (tbl f X Y).rank; (n:ℝ) ≤ K*(logb 2 (2+r)*logb 2 (logb 2 (4+r)))) :
    LogCommunication (tbl f X Y) n K := by
  have hr : 1 ≤ ((tbl f X Y).rank:ℝ) := by
    exact_mod_cast (spectral_entropy_rank f (sign_ne_zero bit) X Y hδ h1 floor).1
  obtain ⟨_,lower,upper⟩ := sign_protocol f bit X Y hδ h1 floor large
  refine ⟨bound,lower,upper.trans ?_⟩
  rw [add_mul,one_mul]; exact add_le_add bound (loglog_one hr)

variable (f : Cube n → ℝ) (bit : ∀ z, f z = 1 ∨ f z = -1) (X Y : Finset (Cube n))
    (D : Fin s → Space n) (a : Fin s → Cube n)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+a i ∈ D i)
    (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (hn : 1 ≤ n) (ha : 0 < α) (large : α*n ≤ logb 2 (sp f))
include bit pieces hδ h1 floor hn ha large

/-- **Corollary 3**, polynomially many affine pieces. -/
theorem polynomial_communication (hs : 1 ≤ s) (hc : 0 < C) (hb : 0 ≤ B)
    (poly : (s:ℝ) ≤ C * (n:ℝ)^B) :
    let Q := 2^21 * (1 + B + |logb 2 (8*(C / α^B)/δ)|)^2 / δ
    let P := 5700 * Q^2
    LogCommunication (tbl f X Y) n (4*P*(3+logb 2 P)/α) := by
  intro Q P
  have hf := sign_ne_zero bit
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have pos : 0 < logb 2 (sp f) := lt_of_lt_of_le (by positivity) large
  let L := logb 2 (2*(sp f:ℝ))
  let r : ℝ := (tbl f X Y).rank
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have hl : 1 ≤ L := (length_eq hf).2
  have len : α*n ≤ L := large.trans ((le_add_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 1)).trans (length_eq hf).1.symm.le)
  have scaled : (s:ℝ) ≤ C / α^B * L^B := by
    have h := Real.rpow_le_rpow (by positivity) len hb
    rw [Real.mul_rpow ha.le np.le] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right poly (by positivity : 0 ≤ α^B)).trans ?_
    rw [mul_assoc,mul_comm ((n:ℝ)^B)]; exact mul_le_mul_of_nonneg_left h hc.le
  have lower := polynomial_pieces f hf X Y D a hs pieces hδ h1 floor (by positivity) hb scaled
  have q1 : 1 ≤ Q := by
    unfold Q; apply (le_div_iff₀ hδ).mpr
    nlinarith [abs_nonneg (logb 2 (8*(C / α^B)/δ))]
  have p1 : 1 ≤ P := by unfold P; nlinarith
  have raw : L / logb 2 (2*L) ≤ P * logb 2 (2+r) := by
    apply (div_le_iff₀' (by linarith : 0 < P)).mp
    rw [show L / logb 2 (2*L) / P = L / (P * logb 2 (2*L)) by ring]
    exact lower
  have inv := invert_log_price hl p1 hr raw
  apply finish_protocol f bit X Y hδ h1 floor pos
  dsimp only
  rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm (n:ℝ)]
  exact len.trans inv

/-- **Corollary 3**, logarithmic codimension, with no restriction on `s`. -/
theorem codimension_communication (cap : ∀ i, dim (perp (D i)) ≤ c)
    (hc : 1+(c:ℝ) ≤ H*logb 2 (2+n)) :
    let P := 5700 * (codimFactor α δ H)^2
    LogCommunication (tbl f X Y) n (4*P*(3+logb 2 P)) := by
  intro P
  have hf := sign_ne_zero bit
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have pos : 0 < logb 2 (sp f) := lt_of_lt_of_le (by positivity) large
  let r : ℝ := (tbl f X Y).rank
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  obtain ⟨q1,h⟩ := codim_price f hf X Y D a pieces cap hδ h1 floor hn ha large hc
  have hy := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ) < 3)
    (show 3 ≤ 2+r by linarith)
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p1 : 1 ≤ P := by unfold P; nlinarith
  exact finish_protocol f bit X Y hδ h1 floor pos
    (invert_log_price n1 p1 hr (onelog_poly n1 q1 hy h))

end
end AffineCoverRank.Flats
