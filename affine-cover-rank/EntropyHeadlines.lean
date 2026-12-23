import LinearCommunication
import SpectralCap
import EntropyCompare

/-! Theorem 8 and Corollaries 4 and 5(b) from the actual normalized
spectrum. Theorem 9 removes the need for a piece count in these proofs. -/
namespace AffineCoverRank.Flats
open Real Finset
noncomputable section
variable {n s : ℕ} {δ α : ℝ}

/-- The additive constant of Corollary 4(b). -/
def entropyOffset (δ α : ℝ) := 3 + logb 2 (3/α) + 455/(δ*α^2)

private lemma width_one (hs : 1 ≤ s) (hd : 0 < δ) (h1 : δ ≤ 1) :
    1 ≤ (⌈logb 2 (8*s/δ)⌉₊ : ℝ) := by
  have ss : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ 8*s/δ by rw [le_div_iff₀ hd]; linarith)
  rw [logb_self_eq_one (by norm_num)] at h
  exact h.trans (Nat.le_ceil _)

private lemma offset_lower (hd : 0 < δ) (ha : 0 < α) (ha1 : α ≤ 1) :
    3/δ + 2 ≤ entropyOffset δ α := by
  have l := logb_nonneg (by norm_num : (1:ℝ)<2) (show 1 ≤ 3/α by rw [le_div_iff₀ ha]; linarith)
  have h : 3/δ ≤ 455/(δ*α^2) := by
    rw [div_le_div_iff₀ hd (by positivity)]
    nlinarith only [hd,mul_le_mul_of_nonneg_left (show α^2 ≤ 1 by nlinarith) hd.le]
  unfold entropyOffset; linarith

variable (f : Cube n → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube n))
    (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
include hf hδ h1 floor

/-- **Theorem 8**, both forms and the stated specialization. This also
holds for normalized real labels and arbitrary row and column sets. -/
theorem spectral_piece_bounds (hs : 1 ≤ s) :
    let H := spectralEntropy f
    let L := logb 2 (2*(sp f:ℝ))
    let w : ℝ := ⌈logb 2 (8*s/δ)⌉₊
    let r : ℝ := (tbl f X Y).rank
    H ≤ logb 2 r + logb 2 L + w + logb 2 (1/δ) + 6 + 5.76 * (w*L^2/δ)^((1:ℝ)/3) ∧
    (0 < H → let β := H/L;
             (∀ θ : ℝ, 0 < θ → θ < 1/2 → (1-2*θ)*H ≤
               w + logb 2 (16*r*L/δ) + 2 + 7.08*w/(δ*θ^2*β^2)) ∧
             3/4*H ≤ w + logb 2 (16*r*L/δ) + 2 + 453*w/(δ*β^2)) := by
  intro H L w r
  obtain ⟨hr,_,bound⟩ := spectral_entropy_rank f hf X Y hδ h1 floor
  have upper : H ≤ L := by
    unfold H L; rw [(length_eq hf).1]
    exact (spectral_cap f hf).1.trans (le_add_of_nonneg_left (by norm_num))
  exact entropy_compare hδ h1 (length_eq hf).2 (width_one hs hδ h1)
    (by unfold r; exact_mod_cast hr : 1 ≤ r) upper bound

/-- **Corollary 4(a,b)**. The power bound holds with no size condition
on the family, and consequently for all polynomial piece counts at once. -/
theorem spectral_rank_powers (hs : 1 ≤ s) (ha : 0 < α) (ha1 : α ≤ 1)
    (high : α * logb 2 (2*(sp f:ℝ)) ≤ spectralEntropy f) :
    let L := logb 2 (2*(sp f:ℝ))
    let w : ℝ := ⌈logb 2 (8*s/δ)⌉₊
    let r : ℝ := (tbl f X Y).rank
    let E := entropyOffset δ α
    3/4*α*L - logb 2 L - 3 - 455*w/(δ*α^2) ≤ logb 2 r ∧
      α*L/4 ≤ logb 2 r + E ∧ (sp f:ℝ) < (2:ℝ)^L ∧
      (2:ℝ)^L ≤ (2:ℝ)^(4*E/α)*r^(4/α) ∧ (sp f:ℝ) ≤ (2:ℝ)^(4*E/α)*(2+r)^(4/α) := by
  intro L w r E
  obtain ⟨hr,_,bound⟩ := spectral_entropy_rank f hf X Y hδ h1 floor
  have rr : 1 ≤ r := by unfold r; exact_mod_cast hr
  have hl : 1 ≤ L := (length_eq hf).2
  have hw : 1 ≤ w := width_one hs hδ h1
  have hp : 0 < α*L := mul_pos ha (by linarith)
  have h : α*L ≤ logb 2 r + 3/δ + 2 := high.trans bound
  have cheap : 3/δ ≤ 455*w/(δ*α^2) := by
    rw [div_le_div_iff₀ hδ (by positivity)]
    nlinarith only [hδ,mul_le_mul_of_nonneg_left (show α^2 ≤ 1 by nlinarith) hδ.le,
      mul_le_mul_of_nonneg_right hw hδ.le]
  have off : 3/δ+2 ≤ E := offset_lower hδ ha ha1
  have short : α*L/4 ≤ logb 2 r + E := by linarith
  have kpos : 0 < sp f := Nat.pos_of_ne_zero fun e => hf (zero_of_sp e)
  have strict : (sp f:ℝ) < (2:ℝ)^L := by
    unfold L; rw [rpow_logb (by norm_num) (by norm_num) (by positivity)]
    linarith [show (0:ℝ) < sp f by exact_mod_cast kpos]
  have pow := ent_power (L := L) (E := E) (by positivity : 0 < α/4) rr (by linarith)
  rw [show E/(α/4) = 4*E/α by ring,show 1/(α/4) = 4/α by ring] at pow
  refine ⟨by linarith [logb_nonneg (by norm_num : (1:ℝ)<2) hl],short,strict,pow,?_⟩
  exact (strict.le.trans pow).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by linarith) (by linarith) (by positivity)) (by positivity))

omit hf in
/-- **Corollaries 5(b) and 4(c)**. The first dimension estimate and the
communication bounds need neither affine pieces nor an upper bound on α. -/
theorem spectral_communication (bit : ∀ z, f z = 1 ∨ f z = -1) (hn : 1 ≤ n)
    (ha : 0 < α) (high : α*n ≤ spectralEntropy f) :
    let r : ℝ := (tbl f X Y).rank
    let d : ℝ := commCost (tbl f X Y)
    (n:ℝ) ≤ (logb 2 r + 3/δ + 2)/α ∧
      logb 2 (2+r)/(1+logb 2 3) ≤ d ∧ d ≤ (n:ℝ)+1 ∧
      (n:ℝ)+1 ≤ ((3/δ+3)/α+1)*logb 2 (2+r) ∧
      (n:ℝ) ≤ 8/α^2*(logb 2 r + entropyOffset δ (α/2)) := by
  intro r d
  have hf := sign_ne_zero bit
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hr,_,bound⟩ := spectral_entropy_rank f hf X Y hδ h1 floor
  obtain ⟨supp,top⟩ := spectral_cap f hf
  have a1 : α ≤ 1 := le_of_mul_le_mul_right (show α*n ≤ 1*(n:ℝ) by
    simpa using high.trans (supp.trans top)) np
  have pos : 0 < logb 2 (sp f) := lt_of_lt_of_le (by positivity) (high.trans supp)
  obtain ⟨lower,mid,upper⟩ := sign_protocol f bit X Y hδ h1 floor pos
  have raw : α*n ≤ logb 2 r + 3/δ + 2 := high.trans bound
  have rr : 1 ≤ r := by unfold r; exact_mod_cast hr
  have r0 : 0 < r := by linarith
  refine ⟨(le_div_iff₀ ha).mpr (by linarith),lower.trans mid,upper,?_,?_⟩
  · have l := log_two_plus r0.le
    have g := logb_le_logb_of_le (b := 2) (by norm_num) r0 (show r ≤ 2+r by linarith)
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    apply add_le_add _ l
    rw [le_div_iff₀ ha]
    linarith only [raw,g,l,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 3/δ+2)]
  · have off := offset_lower hδ (by positivity : 0 < α/2) (by linarith)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have t := mul_le_mul_of_nonneg_right (show α^2 ≤ α by nlinarith) np.le
    linarith only [raw,off,t,mul_pos ha np]

end
end AffineCoverRank.Flats
