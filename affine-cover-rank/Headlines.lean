import SmallFloor
import Bounds
import ListBound

/-! The general gluing theorem gives a second route to the count bound and
the single-log estimate. In this route neither a mask law nor a choice of
owners is an input. -/
namespace AffineCoverRank.Flats
open Real Finset
noncomputable section
variable {n s : ℕ} {δ : ℝ}

private lemma constant_lower (hδ : 0 < δ) (h1 : δ ≤ 1) :
    195 * (1 + logb 2 (1/δ))^2 ≤ Mδ δ := by
  have hd := logb_inv_nonneg hδ h1
  have ha : 195 ≤ Aδ δ := by
    unfold Aδ
    apply (le_div_iff₀ hδ).mpr
    nlinarith [one_le_log_four_div hδ h1]
  have hu : 195 * (1 + logb 2 (1/δ))^2 ≤ Uδ δ := by
    unfold Uδ; gcongr; linarith
  have h := one_le_Uδ hδ h1
  unfold Mδ
  nlinarith [logb_nonneg (by norm_num : (1:ℝ)<2) h]

private lemma scale (hδ : 0 < δ) (h1 : δ ≤ 1) {x : ℝ} (hx : 2 ≤ x) :
    logb 2 (x/δ) ≤ (1 + logb 2 (1/δ)) * logb 2 x := by
  have h : 1 ≤ logb 2 x := by
    simpa [logb_self_eq_one] using logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by norm_num : (0:ℝ)<2) hx
  rw [div_eq_mul_one_div x,logb_mul (by linarith) (by positivity)]
  nlinarith [logb_inv_nonneg hδ h1]

variable (f : Cube n → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube n))
    (D : Fin s → Space n) (a : Fin s → Cube n) (hs : 1 ≤ s)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+a i ∈ D i)
    (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
include hf hs pieces hδ h1 floor

/-- **Theorem 1**, including the stated Mδ, from the original XOR table. -/
theorem count_rank :
    logb 2 (sp f) ≤ Mδ δ * logb 2 (2*s)^2 * logb 2 (2*s*(tbl f X Y).rank) := by
  let r : ℝ := (tbl f X Y).rank
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hA : 2 ≤ (2:ℝ)*s := by linarith
  have hB : 2 ≤ 2*s*r := by nlinarith
  have hpos : 1 ≤ logb 2 (2*s) := by
    rw [logb_mul (by norm_num) (by linarith), logb_self_eq_one (by norm_num)]
    linarith [logb_nonneg (by norm_num : (1:ℝ)<2) hs']
  have posB : 0 ≤ logb 2 (2*s*r) := logb_nonneg (by norm_num) (by linarith)
  have hd := logb_inv_nonneg hδ h1
  refine (small_floor_product f hf X Y D a hs pieces hδ h1 floor).trans ?_
  let c := 1 + logb 2 (1/δ)
  have hp : 0 < c := by unfold c; linarith
  calc
    _ ≤ 195 * (c * logb 2 (2*s)) * (c * logb 2 (2*s*r)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (scale hδ h1 hA) (by norm_num))
        (scale hδ h1 hB) _ (by positivity)
      exact logb_nonneg (by norm_num) ((le_div_iff₀ hδ).mpr (by change _ ≤ 2*s*r; linarith))
    _ = 195 * c^2 * logb 2 (2*s) * logb 2 (2*s*r) := by ring
    _ ≤ Mδ δ * logb 2 (2*s)^2 * logb 2 (2*s*r) := by
      have hc : 195*c^2 ≤ Mδ δ := constant_lower hδ h1
      apply mul_le_mul_of_nonneg_right _ posB
      exact mul_le_mul hc (by nlinarith) (by linarith) (by linarith [sq_nonneg c])

/-- **Theorem 6**, with the rounded public width and no hypotheses on pieces
beyond their being a cover of the row set. -/
theorem single_log :
    let w : ℝ := ⌈logb 2 (8*s/δ)⌉₊
    logb 2 (sp f) ≤ 2^18 * (w/δ) * (8*w + logb 2 (tbl f X Y).rank) := by
  intro w
  let r : ℝ := (tbl f X Y).rank
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hA : 0 < 2*s/δ := by positivity
  have hl : logb 2 (2*s/δ) ≤ w :=
    (logb_le_logb_of_le (by norm_num) hA (by gcongr; linarith : (2:ℝ)*s/δ ≤ 8*s/δ)).trans
      (Nat.le_ceil _)
  have hB : logb 2 (2*s*r/δ) ≤ 8*w + logb 2 r := by
    rw [show (2:ℝ)*s*r/δ = (2*s/δ)*r by ring,logb_mul hA.ne' (by linarith)]; linarith
  have he : w ≤ w / δ := (le_div_iff₀ hδ).mpr (by nlinarith)
  refine (small_floor_product f hf X Y D a hs pieces hδ h1 floor).trans ?_
  have pos : 0 ≤ logb 2 (2*s*r/δ) := logb_nonneg (by norm_num)
    ((le_div_iff₀ hδ).mpr (by nlinarith))
  exact mul_le_mul (by linarith : 195 * logb 2 (2*s/δ) ≤ 2^18 * (w/δ)) hB pos (by positivity)

/-- The polynomial-piece consequence of Theorem 6. -/
theorem polynomial_pieces {C B : ℝ} (hc : 0 < C) (hb : 0 ≤ B)
    (poly : (s:ℝ) ≤ C * (logb 2 (2*sp f)) ^ B) :
    let L := logb 2 (2*sp f)
    let Q := 2^21 * (1 + B + |logb 2 (8*C/δ)|)^2 / δ
    L / (5700 * Q^2 * logb 2 (2*L)) ≤ logb 2 (2 + (tbl f X Y).rank) := by
  intro L Q
  let r : ℝ := (tbl f X Y).rank
  let w : ℝ := ⌈logb 2 (8*s/δ)⌉₊
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hp : 0 < sp f := card_pos.mpr (by
    by_contra h
    have e := not_nonempty_iff_eq_empty.mp h
    apply hf
    ext x
    have t := walsh_inversion f x
    have zero (u) : walsh f u = 0 := by
      by_contra hn
      have hu : u ∈ wsupp f := mem_filter.mpr ⟨mem_univ _,hn⟩
      simp [e] at hu
    simp [zero] at t
    simpa using t)
  have he : L = 1 + logb 2 (sp f) := by
    unfold L; rw [logb_mul (by norm_num) (by positivity),logb_self_eq_one (by norm_num)]
  have hL : 1 ≤ L := by
    rw [he]; exact le_add_of_nonneg_right (logb_nonneg (by norm_num) (by exact_mod_cast hp))
  have hq : 1 ≤ Q := by
    unfold Q
    apply (le_div_iff₀ hδ).mpr
    nlinarith [abs_nonneg (logb 2 (8*C/δ))]
  have wup : w ≤ 1 + logb 2 (8*s/δ) := by
    rw [add_comm]
    exact (Nat.ceil_lt_add_one (logb_nonneg (by norm_num)
      ((le_div_iff₀ hδ).mpr (by linarith)))).le
  have inp := onelog_input hδ hc hb hL (show 0 < (s:ℝ) by linarith) poly
    (show 0 ≤ w from Nat.cast_nonneg _) wup hr
  have start := single_log f hf X Y D a hs pieces hδ h1 floor
  have hg : logb 2 3 ≤ logb 2 (2+r) := logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have h := onelog_poly hL hq hg (he.trans_le (add_le_add le_rfl (start.trans inp)))
  change L / (5700 * Q^2 * logb 2 (2*L)) ≤ logb 2 (2+r)
  calc
    _ = (L / logb 2 (2*L)) / (5700 * Q^2) := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (h.trans_eq (mul_comm _ _))

end

/-- The general list bound in Theorem 5. The estimate for a nowhere-zero
label that omits the width in P is a separate statement. -/
theorem list_bound {n w : ℕ} {ι : Type*} [Fintype ι] (f : Cube n → ℝ) (hf : f ≠ 0)
    (V : ι → Cube n → ℝ) (μ : ι → ℝ) {M γ : ℝ}
    (hw : 1 ≤ w) (hm : 1 ≤ M) (hg : 0 < γ) (hg1 : γ ≤ 1)
    (width : ∀ i, Peeling.HasWidth w (V i))
    (gap : ∀ x, γ ≤ ∑ i, μ i * V i x)
    (bit : ∀ i x, V i x = 0 ∨ V i x = 1)
    (sparse : ∀ i, 0 < μ i → (sp (f * V i) : ℝ) ≤ M) :
    let P := 10 + logb 2 (M/γ) + w
    logb 2 (sp f) < 1024 * w * (⌈64*P/γ⌉₊:ℝ) ∧
      1024 * w * (⌈64*P/γ⌉₊:ℝ) ≤ 2^17 * (w/γ) * P := by
  intro P
  have cover (x) : ∃ i : {i // 0 < μ i}, V i.val x = 1 := by
    by_contra! bad
    have h : (∑ i, μ i * V i x) ≤ 0 := by
      apply sum_nonpos
      intro i _
      rcases bit i x with e | e
      · simp [e]
      rw [e,mul_one]
      exact le_of_not_gt fun h => bad ⟨i,h⟩ e
    exact (not_le_of_gt hg) ((gap x).trans h)
  have h := parity_cover f hf (fun i : {i // 0 < μ i} => V i.val) hw hm
    (fun i => width i.val) cover (fun i => sparse _ i.property)
  have hM : 0 < M := by linarith
  have hd : 0 ≤ logb 2 M := logb_nonneg (by norm_num) hm
  have hm' : logb 2 M ≤ logb 2 (M/γ) :=
    logb_le_logb_of_le (by norm_num) hM ((le_div_iff₀ hg).mpr (by nlinarith))
  have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have hp : 10 + logb 2 M + w ≤ P := by unfold P; linarith
  have lo : 64 * P ≤ (⌈64 * P / γ⌉₊ : ℝ) :=
    (show 64*P ≤ 64*P/γ from (le_div_iff₀ hg).mpr (by nlinarith)).trans (Nat.le_ceil _)
  have h3 : logb 2 (3*M) ≤ 2 + logb 2 M := by
    rw [logb_mul (by norm_num) hM.ne']
    have h' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [logb_pow,logb_self_eq_one (by norm_num)] at h'; norm_num at h'; linarith
  constructor
  · refine h.trans_lt ?_
    have step : 24*logb 2 (3*M) + 48*w + 1 ≤ 64*P := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (step.trans lo) (show 0 ≤ (w:ℝ) by positivity),
      mul_le_mul_of_nonneg_left lo (show 0 ≤ (w:ℝ) by positivity)]
  · have hp' : 0 < P := by linarith
    have up := Nat.ceil_lt_add_one (show 0 ≤ 64 * P / γ by positivity)
    have h1 : 1 ≤ P / γ := (le_div_iff₀ hg).mpr (by linarith)
    have he : (⌈64*P/γ⌉₊ : ℝ) ≤ 65 * (P/γ) := by
      linarith [show 64*P/γ = 64*(P/γ) by ring]
    calc
      _ ≤ 1024 * w * (65 * (P/γ)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 66560 * (w/γ) * P := by ring
      _ ≤ _ := by gcongr; norm_num

end AffineCoverRank.Flats
