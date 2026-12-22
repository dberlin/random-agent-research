import Interp
import Bounds

/-!
# Finite and algebraic lemmas for Theorem 4 (the count-ratio bound)

* `phi_nonneg`, `phi_half`, `kl_bad_atoms`, `kl_bad_atoms_bits`: a probability vector on `Q`
  answers with `B` answers of probability at most `1/(2Q)` has divergence from uniform at least
  `B/(5Q)` bits (Lemma 13).
* `bad_offset_count`: the arithmetic of (7.4), `B ≤ 320 λ s u / δ²`.
* `cut_cost`, `retained_gap`: the arithmetic of the cut rule and of the gap `δ/2` (Lemma 14).
* `sch`, `sp_sch_mul`, `sp_prod_sch_mul`, `prod_sub_one`, `retract_char`, `inconsistent_bound`,
  `retract_test`: the sparsity bookkeeping of a retraction (Lemma 15).
* `hash_budget`, `dyadic_weights`: the count of hash bits (Lemma 16).
* `logb_two_mul_le`, `strong_absorb`, `strong_poly`: the final absorptions (proof of Theorem 4 and
  Corollary 2).
-/

namespace AffineCoverRank

open Finset Real

/-! ## Divergence and bad atoms -/

/-- `φ(x) = x ln x + 1 - x` is antitone on `(0, 1]`. -/
lemma phi_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y * log y + 1 - y ≤ x * log x + 1 - x := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have h1 : log (y / x) ≤ y / x - 1 := log_le_sub_one_of_pos (div_pos hy0 hx)
  rw [log_div hy0.ne' hx.ne'] at h1
  have h2 : log y ≤ 0 := log_nonpos hy0.le hy
  have h3 : x * (log y - log x) ≤ y - x := by
    calc x * (log y - log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h1 hx.le
      _ = y - x := by field_simp
  nlinarith [h3, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hxy) h2]

/-- `φ ≥ 0` on `[0, ∞)`. -/
lemma phi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x * log x + 1 - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · have h := log_le_sub_one_of_pos (inv_pos.2 hx)
    rw [log_inv] at h
    have h' : x * (-log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one, mul_neg] at h'
    linarith

/-- `φ(x) ≥ (ln 2)/5` for `0 ≤ x ≤ 1/2`, since `φ(1/2) = (1 - ln 2)/2` and `ln 2 < 5/7`. -/
lemma phi_half {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) : log 2 / 5 ≤ x * log x + 1 - x := by
  have hl := log_two_lt_d9
  rcases hx.eq_or_lt with rfl | hx
  · simp; linarith
  · have h := phi_antitone hx hx2 (by norm_num)
    have hh : (1 / 2 : ℝ) * log (1 / 2) + 1 - 1 / 2 = (1 - log 2) / 2 := by
      rw [one_div, log_inv]; ring
    rw [hh] at h
    linarith

/-- **Bad atoms (Lemma 13), natural logarithms.** For a probability vector `p` on a finite set of
size `Q` and a set `Bad` of answers with `Q p_v ≤ 1/2`,
`Q · ∑ p_v ln(Q p_v) ≥ (ln 2 / 5) |Bad|`. -/
theorem kl_bad_atoms {α : Type*} [Fintype α] (p : α → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hsum : ∑ v, p v = 1) (Bad : Finset α)
    (hbad : ∀ v ∈ Bad, (Fintype.card α : ℝ) * p v ≤ 1 / 2) :
    log 2 / 5 * Bad.card ≤
      (Fintype.card α : ℝ) * ∑ v, p v * log ((Fintype.card α : ℝ) * p v) := by
  set Q : ℝ := ((Fintype.card α : ℕ) : ℝ) with hQdef
  have h1 : ∑ v, ((Q * p v) * log (Q * p v) + 1 - Q * p v) =
      Q * ∑ v, p v * log (Q * p v) := by
    have e1 : ∑ v, ((Q * p v) * log (Q * p v) + 1 - Q * p v) =
        ∑ v, Q * (p v * log (Q * p v)) + (∑ _v : α, (1 : ℝ) - Q * ∑ v, p v) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact sum_congr rfl (fun v _ => by ring)
    rw [e1, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.mul_sum]
    ring
  rw [← h1]
  have hQp : ∀ v, 0 ≤ Q * p v := fun v => mul_nonneg (Nat.cast_nonneg _) (hp v)
  calc log 2 / 5 * Bad.card = ∑ _v ∈ Bad, log 2 / 5 := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ v ∈ Bad, ((Q * p v) * log (Q * p v) + 1 - Q * p v) :=
        sum_le_sum (fun v hv => phi_half (hQp v) (hbad v hv))
    _ ≤ ∑ v, ((Q * p v) * log (Q * p v) + 1 - Q * p v) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => phi_nonneg (hQp v))

/-- **Bad atoms (Lemma 13), in bits:** `D(p ‖ uniform) ≥ |Bad| / (5Q)`. -/
theorem kl_bad_atoms_bits {α : Type*} [Fintype α] [Nonempty α] (p : α → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hsum : ∑ v, p v = 1) (Bad : Finset α)
    (hbad : ∀ v ∈ Bad, (Fintype.card α : ℝ) * p v ≤ 1 / 2) :
    (Bad.card : ℝ) / (5 * Fintype.card α) ≤
      ∑ v, p v * logb 2 ((Fintype.card α : ℝ) * p v) := by
  have h := kl_bad_atoms p hp hsum Bad hbad
  have hQ : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hl : 0 < log 2 := log_pos (by norm_num)
  have e : ∑ v, p v * logb 2 ((Fintype.card α : ℝ) * p v) =
      (∑ v, p v * log ((Fintype.card α : ℝ) * p v)) / log 2 := by
    rw [Finset.sum_div]; exact sum_congr rfl (fun v _ => by rw [logb]; ring)
  rw [e, div_le_div_iff₀ (by positivity) hl]
  nlinarith [h]

/-- **Bad offsets, the arithmetic of (7.4).** If the deficit increment `λu` dominates
`d B / (5Q)` and the compatible mass satisfies `d ≥ δ² Q / (64 s)`, then `B ≤ 320 λ s u / δ²`. -/
theorem bad_offset_count {lam u B d δ s Q : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hQ : 0 < Q)
    (hB : 0 ≤ B) (hd : δ ^ 2 * Q / (64 * s) ≤ d) (hinc : d * B / (5 * Q) ≤ lam * u) :
    B ≤ 320 * lam * s * u / δ ^ 2 := by
  have h1 : δ ^ 2 * Q / (64 * s) * B / (5 * Q) ≤ lam * u :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hB) (by positivity)) hinc
  have h2 : δ ^ 2 * Q / (64 * s) * B / (5 * Q) = δ ^ 2 * B / (320 * s) := by
    field_simp; ring
  rw [h2, div_le_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)]
  calc B * δ ^ 2 = δ ^ 2 * B := by ring
    _ ≤ lam * u * (320 * s) := h1
    _ = 320 * lam * s * u := by ring

/-- **The cut rule (Lemma 14).** A piece cut with compatible mass `d < δ² Q/(64 s)` keeps at
most `(8d/δ)/Q < δ/(8s)` of its column count outside the excluded columns. -/
theorem cut_cost {d δ s Q : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hQ : 0 < Q)
    (hd : d < δ ^ 2 * Q / (64 * s)) : 8 * d / δ * (1 / Q) < δ / (8 * s) := by
  have : 8 * d / δ * (1 / Q) = 8 * d / (δ * Q) := by field_simp
  rw [this, div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [lt_div_iff₀ (by positivity)] at hd
  nlinarith [mul_pos hδ hQ]

/-- **The gap (Lemma 14).** `δ - 3δ/8 - s τ ≥ δ/2` for `τ = δ²/(128 s)` and `δ ≤ 1`. -/
theorem retained_gap {δ s : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 < s) :
    δ / 2 ≤ δ - 3 * δ / 8 - s * (δ ^ 2 / (128 * s)) := by
  have : s * (δ ^ 2 / (128 * s)) = δ ^ 2 / 128 := by field_simp
  rw [this]; nlinarith

/-! ## Retractions -/

variable {d : ℕ}

/-- The signed character `x ↦ (-1)^(v·x + c)`. -/
def sch (v : Cube d) (c : ZMod 2) : Cube d → ℝ := fun x => sgn (dot v x + c)

lemma sch_eq (v : Cube d) (c : ZMod 2) (x : Cube d) : sch v c x = sgn c * chi v x := by
  simp only [sch, chi, sgn_add]; ring

lemma sch_zero : sch (0 : Cube d) 0 = 1 := by
  funext x; simp [sch, dot, sgn]

lemma walsh_sch_mul (v : Cube d) (c : ZMod 2) (g : Cube d → ℝ) (u : Cube d) :
    walsh (sch v c * g) u = sgn c * walsh g (u + v) := by
  simp only [walsh, Pi.mul_apply, sch_eq, Finset.mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [chi_add_left]; ring

/-- Multiplying by a signed character does not increase sparsity. -/
theorem sp_sch_mul (v : Cube d) (c : ZMod 2) (g : Cube d → ℝ) : sp (sch v c * g) ≤ sp g := by
  classical
  unfold sp
  calc (wsupp (sch v c * g)).card ≤ ((wsupp g).image (fun w => w + v)).card := by
        apply card_le_card
        intro u hu
        simp only [wsupp, mem_filter, mem_univ, true_and, walsh_sch_mul] at hu
        rw [mem_image]
        refine ⟨u + v, ?_, ?_⟩
        · simp only [wsupp, mem_filter, mem_univ, true_and]
          exact right_ne_zero_of_mul hu
        · rw [add_assoc, add_self_cube, add_zero]
    _ ≤ (wsupp g).card := card_image_le

theorem sp_prod_sch_mul (v : ℕ → Cube d) (c : ℕ → ZMod 2) (n : ℕ) (g : Cube d → ℝ) :
    sp ((∏ j ∈ range n, sch (v j) (c j)) * g) ≤ sp g := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_assoc]
    exact (ih _).trans (sp_sch_mul _ _ _)

/-- Multiplying by a scalar does not increase sparsity. -/
theorem sp_const_mul_le (a : ℝ) (g : Cube d → ℝ) : sp (fun x => a * g x) ≤ sp g := by
  unfold sp
  apply card_le_card
  intro u hu
  simp only [wsupp, mem_filter, mem_univ, true_and, walsh] at hu
  refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro h0
  apply hu
  rw [show (∑ x, a * g x * chi u x) = a * ∑ x, g x * chi u x by
    rw [Finset.mul_sum]; exact sum_congr rfl (fun x _ => by ring)]
  rw [show (∑ x, g x * chi u x) = walsh g u from rfl, h0, mul_zero]

theorem sp_const_mul {a : ℝ} (ha : a ≠ 0) (g : Cube d → ℝ) : sp (fun x => a * g x) = sp g := by
  refine le_antisymm (sp_const_mul_le a g) ?_
  have := sp_const_mul_le a⁻¹ (fun x => a * g x)
  simp only [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
  exact this

/-- Commutative telescoping: `∏_{j<n} e_j - 1 = ∑_{j<n} (∏_{p<j} e_p)(e_j - 1)`. -/
lemma prod_sub_one {R : Type*} [CommRing R] (e : ℕ → R) (n : ℕ) :
    ∏ j ∈ range n, e j - 1 = ∑ j ∈ range n, (∏ p ∈ range j, e p) * (e j - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, sum_range_succ, ← ih]; ring

lemma sch_add_one (v : Cube d) (c : ZMod 2) : sch v (c + 1) = -sch v c := by
  funext x
  simp only [sch, Pi.neg_apply, ← add_assoc, sgn_add]
  simp [sgn]

/-- **Retraction of one character (Lemma 15(a)).** If the error signs `e_j = sch (v j) (c j)`
satisfy `sp (h (1 - e_j)) ≤ 2M`, then for every signed character `χ`,
`sp (h (χ ∏_{j<n} e_j - χ)) ≤ 2 n M`. -/
theorem retract_char (h : Cube d → ℝ) (v : ℕ → Cube d) (c : ℕ → ZMod 2) (n M : ℕ)
    (herr : ∀ j < n, sp (h * (1 - sch (v j) (c j))) ≤ 2 * M) (v0 : Cube d) (c0 : ZMod 2) :
    sp (h * (sch v0 c0 * ∏ j ∈ range n, sch (v j) (c j) - sch v0 c0)) ≤ 2 * n * M := by
  have hid : h * (sch v0 c0 * ∏ j ∈ range n, sch (v j) (c j) - sch v0 c0) =
      ∑ j ∈ range n, (sch v0 (c0 + 1) * ∏ p ∈ range j, sch (v p) (c p)) *
        (h * (1 - sch (v j) (c j))) := by
    rw [show sch v0 c0 * ∏ j ∈ range n, sch (v j) (c j) - sch v0 c0 =
      sch v0 c0 * (∏ j ∈ range n, sch (v j) (c j) - 1) by ring, prod_sub_one, Finset.mul_sum,
      Finset.mul_sum, sch_add_one]
    exact sum_congr rfl (fun j _ => by ring)
  rw [hid]
  refine (sp_sum_le _ _).trans ?_
  calc ∑ j ∈ range n, sp ((sch v0 (c0 + 1) * ∏ p ∈ range j, sch (v p) (c p)) *
        (h * (1 - sch (v j) (c j))))
      ≤ ∑ _j ∈ range n, 2 * M := by
        refine sum_le_sum (fun j hj => ?_)
        rw [mul_assoc]
        exact (sp_sch_mul _ _ _).trans ((sp_prod_sch_mul _ _ _ _).trans
          (herr j (mem_range.mp hj)))
    _ = 2 * n * M := by rw [sum_const, card_range, smul_eq_mul]; ring

/-- **Inconsistent systems (Lemma 15(b)).** If moreover `∏_{j<n} e_j = -1`, then
`sp h ≤ 2 n M`. -/
theorem inconsistent_bound (h : Cube d → ℝ) (v : ℕ → Cube d) (c : ℕ → ZMod 2) (n M : ℕ)
    (herr : ∀ j < n, sp (h * (1 - sch (v j) (c j))) ≤ 2 * M)
    (hneg : ∏ j ∈ range n, sch (v j) (c j) = -1) : sp h ≤ 2 * n * M := by
  have h1 := retract_char h v c n M herr 0 0
  rw [hneg, sch_zero] at h1
  have h2 : h * (1 * -1 - 1) = fun x => (-2 : ℝ) * h x := by
    funext x; simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.one_apply]; ring
  rw [h2, sp_const_mul (by norm_num)] at h1
  exact h1

/-- **Retracted tests (Lemma 15(c)).** If `sp (h T) ≤ M` and `T' = T + ∑_{k<m} a_k D_k` with
`sp (h D_k) ≤ 2 n M` for each `k`, then `sp (h T') ≤ (1 + 2 m n) M`. -/
theorem retract_test (h T : Cube d → ℝ) (m n M : ℕ) (a : ℕ → ℝ) (D : ℕ → Cube d → ℝ)
    (hT : sp (h * T) ≤ M) (hD : ∀ k < m, sp (h * D k) ≤ 2 * n * M) :
    sp (h * (T + ∑ k ∈ range m, fun x => a k * D k x)) ≤ (1 + 2 * m * n) * M := by
  have hid : h * (T + ∑ k ∈ range m, fun x => a k * D k x) =
      h * T + ∑ k ∈ range m, fun x => a k * (h * D k) x := by
    funext x
    simp only [Pi.mul_apply, Pi.add_apply, Finset.sum_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact sum_congr rfl (fun k _ => by ring)
  rw [hid]
  refine (sp_add_le _ _).trans ?_
  have : sp (∑ k ∈ range m, fun x => a k * (h * D k) x) ≤ ∑ _k ∈ range m, 2 * n * M :=
    (sp_sum_le _ _).trans (sum_le_sum (fun k hk =>
      (sp_const_mul_le _ _).trans (hD k (mem_range.mp hk))))
  rw [sum_const, card_range, smul_eq_mul] at this
  nlinarith

/-! ## Counting hash bits -/

/-- **Hash budget (Lemma 16).** For `J ≥ 1` and `2^18 J ≤ b ≤ 2^18 J + 1`,
`12 (10 + 4J + 4 log₂ b) / b < 1/32`. -/
theorem hash_budget {J b : ℝ} (hJ : 1 ≤ J) (hb1 : 2 ^ 18 * J ≤ b) (hb2 : b ≤ 2 ^ 18 * J + 1) :
    12 * (10 + 4 * J + 4 * logb 2 b) / b < 1 / 32 := by
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb1
  have hlog : logb 2 b ≤ 19 + J := by
    have h1 : b ≤ 2 ^ 19 * J := by nlinarith
    have h2 : logb 2 b ≤ logb 2 (2 ^ 19 * J) :=
      logb_le_logb_of_le (by norm_num) hb0 h1
    rw [logb_mul (by positivity) (by positivity)] at h2
    have h3 : logb 2 ((2 : ℝ) ^ 19) = 19 := by
      rw [show ((2 : ℝ) ^ 19) = 2 ^ ((19 : ℕ) : ℝ) by norm_cast, logb_rpow (by norm_num)
        (by norm_num)]
      norm_num
    rw [h3] at h2
    linarith [logb_le_self hJ]
  rw [div_lt_div_iff₀ hb0 (by norm_num)]
  nlinarith

/-- `∑_{j<N} (c + 2(j+1)) / 2^j = 2c + 8 - (2c + 4N + 8) / 2^N`. -/
lemma dyadic_weights_eq (c : ℝ) (N : ℕ) :
    ∑ j ∈ range N, (c + 2 * ((j : ℝ) + 1)) / 2 ^ j =
      2 * c + 8 - (2 * c + 4 * N + 8) / 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, pow_succ]
    push_cast
    field_simp
    ring

/-- The weights of the dyadic count: `∑_{j<N} (c + 2(j+1)) / 2^j ≤ 2c + 8`. -/
theorem dyadic_weights {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    ∑ j ∈ range N, (c + 2 * ((j : ℝ) + 1)) / 2 ^ j ≤ 2 * c + 8 := by
  rw [dyadic_weights_eq]
  have : 0 ≤ (2 * c + 4 * N + 8) / 2 ^ N := by positivity
  linarith

/-! ## Absorptions -/

/-- `log₂(2L) ≤ 13 L^(1/8)` for `L ≥ 1`. -/
lemma logb_two_mul_le {L : ℝ} (hL : 1 ≤ L) : logb 2 (2 * L) ≤ 13 * L ^ ((1 : ℝ) / 8) := by
  have hL0 : 0 < L := by linarith
  have hq : 1 ≤ L ^ ((1 : ℝ) / 8) := one_le_rpow hL (by norm_num)
  have h1 : log L ≤ L ^ ((1 : ℝ) / 8) / (1 / 8) := log_le_rpow_div hL0.le (by norm_num)
  have hl := log_two_gt_d9
  have h2 : logb 2 (2 * L) = 1 + log L / log 2 := by
    rw [logb, log_mul (by norm_num) hL0.ne']
    field_simp
  rw [h2]
  have h3 : log L / log 2 ≤ 12 * L ^ ((1 : ℝ) / 8) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Final absorption (proof of Theorem 4).** Suppose `L, R, g ≥ 1`, `H, B ≥ 1`, `0 ≤ b`,
`b ≤ B g`, `b ≤ 2 B R`, and `L ≤ H b² (R + log₂²(2L))`. Then
`L ≤ max((338 H)^4, 2 H B², H B² (1 + 338 B)) · g² R`. -/
theorem strong_absorb {L R g H B b : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R) (hg : 1 ≤ g) (hH : 1 ≤ H)
    (hB : 1 ≤ B) (hb0 : 0 ≤ b) (hbg : b ≤ B * g) (hbR : b ≤ 2 * B * R)
    (hmain : L ≤ H * b ^ 2 * (R + (logb 2 (2 * L)) ^ 2)) :
    L ≤ max (max ((338 * H) ^ 4) (2 * H * B ^ 2)) (H * B ^ 2 * (1 + 338 * B)) * (g ^ 2 * R) := by
  set q := L ^ ((1 : ℝ) / 8) with hq_def
  have hL0 : 0 ≤ L := by linarith
  have hq1 : 1 ≤ q := one_le_rpow hL (by norm_num)
  have hq8 : q ^ 8 = L := by
    rw [hq_def, ← rpow_natCast, ← rpow_mul hL0]; norm_num
  set p := logb 2 (2 * L)
  have hp0 : 0 ≤ p := logb_nonneg (by norm_num) (by linarith)
  have hp : p ≤ 13 * q := logb_two_mul_le hL
  have hp2 : p ^ 2 ≤ 169 * q ^ 2 := by nlinarith
  have hg2R : 1 ≤ g ^ 2 * R := by nlinarith
  have hbB : b ^ 2 ≤ B ^ 2 * g ^ 2 := by nlinarith
  have hHb : 0 ≤ H * b ^ 2 := by positivity
  rcases le_or_gt b (q ^ 2) with hbq | hbq
  · -- small width
    have hb2 : b ^ 2 ≤ q ^ 4 := by nlinarith
    rcases le_or_gt (338 * H) (q ^ 2) with hthr | hthr
    · have hpart : H * b ^ 2 * p ^ 2 ≤ L / 2 := by
        calc H * b ^ 2 * p ^ 2 ≤ H * q ^ 4 * (169 * q ^ 2) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hb2 (by linarith)) hp2
                (by positivity) (by positivity)
          _ = (338 * H) * q ^ 6 / 2 := by ring
          _ ≤ q ^ 2 * q ^ 6 / 2 := by gcongr
          _ = L / 2 := by rw [← hq8]; ring
      have h1 : L ≤ 2 * H * b ^ 2 * R := by nlinarith
      have h2 : 2 * H * b ^ 2 * R ≤ 2 * H * B ^ 2 * (g ^ 2 * R) := by
        have := mul_le_mul_of_nonneg_left hbB (show 0 ≤ 2 * H by linarith)
        nlinarith
      calc L ≤ 2 * H * B ^ 2 * (g ^ 2 * R) := h1.trans h2
        _ ≤ _ := mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_left _ _)) (by linarith)
    · have h1 : L ≤ (338 * H) ^ 4 := by
        rw [← hq8]
        calc q ^ 8 = (q ^ 2) ^ 4 := by ring
          _ ≤ (338 * H) ^ 4 := by gcongr
      calc L ≤ (338 * H) ^ 4 * 1 := by linarith
        _ ≤ (338 * H) ^ 4 * (g ^ 2 * R) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_left _ _)) (by linarith)
  · -- large width
    have hp2' : p ^ 2 ≤ 338 * B * R := by nlinarith
    have h1 : L ≤ H * b ^ 2 * (R + 338 * B * R) := by
      calc L ≤ H * b ^ 2 * (R + p ^ 2) := hmain
        _ ≤ H * b ^ 2 * (R + 338 * B * R) := by gcongr
    have h2 : H * b ^ 2 * (R + 338 * B * R) ≤ H * B ^ 2 * (1 + 338 * B) * (g ^ 2 * R) := by
      have e : H * b ^ 2 * (R + 338 * B * R) = (H * (1 + 338 * B) * R) * b ^ 2 := by ring
      have e2 : H * B ^ 2 * (1 + 338 * B) * (g ^ 2 * R) = (H * (1 + 338 * B) * R) *
          (B ^ 2 * g ^ 2) := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left hbB (by positivity)
    calc L ≤ H * B ^ 2 * (1 + 338 * B) * (g ^ 2 * R) := h1.trans h2
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- `log₂ L ≤ 3 √L` for `L ≥ 1`. -/
lemma logb_le_three_sqrt {L : ℝ} (hL : 1 ≤ L) : logb 2 L ≤ 3 * sqrt L := by
  have hL0 : 0 < L := by linarith
  have h1 : log L ≤ L ^ ((1 : ℝ) / 2) / (1 / 2) := log_le_rpow_div hL0.le (by norm_num)
  rw [← sqrt_eq_rpow] at h1
  have hl := log_two_gt_d9
  have hs : 0 ≤ sqrt L := sqrt_nonneg L
  rw [logb, div_le_iff₀ (by linarith)]
  nlinarith

/-- **Polynomial support (Corollary 2).** If `L ≥ 1`, `q ≥ 1`, `T, a ≥ 0` and
`L ≤ T (a q + 3 √L)`, then `L ≤ (2 T a + 36 T²) q`. -/
theorem strong_poly {L T a q : ℝ} (hL : 1 ≤ L) (hT : 0 ≤ T) (ha : 0 ≤ a) (hq : 1 ≤ q)
    (h : L ≤ T * (a * q + 3 * sqrt L)) : L ≤ (2 * T * a + 36 * T ^ 2) * q := by
  set σ := sqrt L with hσ
  have hσ2 : σ ^ 2 = L := sq_sqrt (by linarith)
  have hσ0 : 0 ≤ σ := sqrt_nonneg L
  have hTaq : 0 ≤ T * a * q := by positivity
  rcases le_or_gt σ (6 * T) with hs | hs
  · have : L ≤ 36 * T ^ 2 := by rw [← hσ2]; nlinarith
    nlinarith
  · have : 3 * T * σ ≤ L / 2 := by rw [← hσ2]; nlinarith
    nlinarith

end AffineCoverRank
