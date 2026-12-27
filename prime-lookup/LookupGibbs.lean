module

public import LookupEntropy

/-!
# A Gibbs inequality for rows recovered from errors

Under the uniform law on a finite set `Ω`, suppose a label `L y` (with `|Λ|` values) and, on
labels in `T`, the pair (row `V y`, error vector `E y`) determine `y`. Then
`P(T) log|Ω| ≤ H(V) + log|Λ| + |U| P(T) h(θ)` in nats, where `θ` is the error rate on `T`
and `h` the binary entropy. This replaces subadditivity and concavity of entropy in the
paper's parity and transition estimates; the proof is one application of `log x ≤ x - 1`.
-/

@[expose] public section

namespace PrimeLookup

open Finset
open scoped BigOperators Classical

noncomputable section

section Gibbs

variable {Ω R Λ U : Type*} [Fintype Ω]

theorem expect_comp_lawProb (V : Ω → R) (h : R → ℝ) :
    (𝔼 y, h (V y)) = ∑ r ∈ univ.image V, lawProb V r * h r := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_comp, Finset.sum_div]
  refine sum_congr rfl fun r _ => ?_
  simp only [lawProb, nsmul_eq_mul]
  ring

theorem lawProb_sum [Nonempty Ω] (V : Ω → R) : ∑ r ∈ univ.image V, lawProb V r = 1 := by
  have hY' : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold lawProb
  rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_image V univ, card_univ, div_self hY'.ne']

theorem lawProb_pos (V : Ω → R) (y : Ω) : 0 < lawProb V (V y) := by
  have : Nonempty Ω := ⟨y⟩
  exact div_pos (by exact_mod_cast card_pos.mpr ⟨y, by simp⟩) (by exact_mod_cast Fintype.card_pos)

theorem lawProb_le_one (V : Ω → R) (r : R) : lawProb V r ≤ 1 := by
  rcases isEmpty_or_nonempty Ω with h | h
  · simp [lawProb]
  unfold lawProb
  rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
  exact_mod_cast card_le_univ _

/-- Shannon entropy in nats as an expectation. -/
theorem shannon_nat (V : Ω → R) :
    shannon V * Real.log 2 = -𝔼 y, Real.log (lawProb V (V y)) := by
  rw [shannon, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
    expect_comp_lawProb V (fun r => Real.log (lawProb V r)), ← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp only [Real.negMulLog]
  ring

variable [Fintype Λ] [Fintype U]

theorem bool_weights_sum (θ : ℝ) : ∑ e : U → Bool, ∏ u, (if e u then θ else 1 - θ) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : U) (b : Bool) => if b then θ else 1 - θ)]
  simp

theorem fiber_le [Nonempty Ω] (V : Ω → R) (E : Ω → U → Bool) (s : Finset Ω)
    (hinj : Set.InjOn (fun y => (V y, E y)) s) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∑ y ∈ s, lawProb V (V y) * ∏ u, (if E y u then θ else 1 - θ) ≤ 1 := by
  have hF : ∀ z : R × (U → Bool), 0 ≤ lawProb V z.1 * ∏ u, (if z.2 u then θ else 1 - θ) :=
    fun z => mul_nonneg (by unfold lawProb; positivity)
      (prod_nonneg fun u _ => by split <;> linarith)
  calc ∑ y ∈ s, lawProb V (V y) * ∏ u, (if E y u then θ else 1 - θ)
      = ∑ z ∈ s.image (fun y => (V y, E y)),
          lawProb V z.1 * ∏ u, (if z.2 u then θ else 1 - θ) :=
        (sum_image (f := fun z : R × (U → Bool) =>
          lawProb V z.1 * ∏ u, (if z.2 u then θ else 1 - θ)) hinj).symm
    _ ≤ ∑ z ∈ (univ.image V) ×ˢ (univ : Finset (U → Bool)),
          lawProb V z.1 * ∏ u, (if z.2 u then θ else 1 - θ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro z hz
          obtain ⟨y, -, rfl⟩ := mem_image.mp hz
          simp
        · intro z _ _
          exact hF z
    _ = (∑ r ∈ univ.image V, lawProb V r) * ∑ e : U → Bool, ∏ u, (if e u then θ else 1 - θ) := by
        rw [sum_product, sum_mul]
        simp only [← mul_sum]
    _ = 1 := by rw [lawProb_sum, bool_weights_sum, one_mul]

/-- Number of errors in a row. -/
def errCount (E : Ω → U → Bool) (y : Ω) : ℝ := ∑ u, if E y u then 1 else 0

/-- Number of correct entries in a row. -/
def okCount (E : Ω → U → Bool) (y : Ω) : ℝ := ∑ u, if E y u then 0 else 1

omit [Fintype Ω] in
theorem errCount_add_okCount (E : Ω → U → Bool) (y : Ω) :
    errCount E y + okCount E y = Fintype.card U := by
  rw [errCount, okCount, ← sum_add_distrib, Fintype.card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun u _ => ?_
  split <;> norm_num

omit [Fintype Ω] in
theorem errCount_nonneg (E : Ω → U → Bool) (y : Ω) : 0 ≤ errCount E y :=
  sum_nonneg fun u _ => by split <;> norm_num

omit [Fintype Ω] in
theorem okCount_nonneg (E : Ω → U → Bool) (y : Ω) : 0 ≤ okCount E y :=
  sum_nonneg fun u _ => by split <;> norm_num

omit [Fintype Ω] in
theorem one_le_errCount {E : Ω → U → Bool} {y : Ω} {u : U} (h : E y u = true) :
    1 ≤ errCount E y := by
  have := single_le_sum (f := fun u' => if E y u' then (1 : ℝ) else 0)
    (fun u' _ => by split <;> norm_num) (mem_univ u)
  simp only [h, ite_true] at this
  exact this

omit [Fintype Ω] in
theorem one_le_okCount {E : Ω → U → Bool} {y : Ω} {u : U} (h : E y u = false) :
    1 ≤ okCount E y := by
  have := single_le_sum (f := fun u' => if E y u' then (0 : ℝ) else 1)
    (fun u' _ => by split <;> norm_num) (mem_univ u)
  simp only [h, Bool.false_eq_true, ite_false] at this
  exact this

/-- Indicator of the event `L y ∈ T`. -/
def inEvent (L : Ω → Λ) (T : Finset Λ) (y : Ω) : ℝ := if L y ∈ T then 1 else 0

/-- **Gibbs inequality for recovered rows** (nats). With `g = P(L ∈ T)` and `θ` the mean
error rate on that event, `g log|Ω| ≤ H(V) + log|Λ| + |U| g h(θ)`. -/
theorem gibbs_row [Nonempty Ω] (V : Ω → R) (L : Ω → Λ) (T : Finset Λ) (E : Ω → U → Bool)
    (hinj : ∀ y y', L y = L y' → L y ∈ T → V y = V y' → E y = E y' → y = y') :
    (𝔼 y, inEvent L T y) * Real.log (Fintype.card Ω) ≤
      shannon V * Real.log 2 + Real.log (Fintype.card Λ) +
      Fintype.card U * (𝔼 y, inEvent L T y) *
        Real.binEntropy ((𝔼 y, inEvent L T y * errCount E y) /
          (Fintype.card U * 𝔼 y, inEvent L T y)) := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Ω)
  have : Nonempty Λ := ⟨L y₀⟩
  set M : ℝ := (Fintype.card U : ℝ) with hMdef
  set g := 𝔼 y, inEvent L T y with hg
  set er := 𝔼 y, inEvent L T y * errCount E y with her
  set N : ℝ := (Fintype.card Ω : ℝ) with hNdef
  set n : ℝ := (Fintype.card Λ : ℝ) with hndef
  set θ := er / (M * g) with hθ
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have hn : 0 < n := by rw [hndef]; exact_mod_cast Fintype.card_pos
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hind0 : ∀ y, 0 ≤ inEvent L T y := fun y => by unfold inEvent; split <;> norm_num
  have hind1 : ∀ y, inEvent L T y ≤ 1 := fun y => by unfold inEvent; split <;> norm_num
  have hkM : ∀ y, errCount E y ≤ M := fun y => by
    have := errCount_add_okCount E y
    have := okCount_nonneg E y
    linarith
  have hT0 : ∀ y, 0 ≤ inEvent L T y * errCount E y :=
    fun y => mul_nonneg (hind0 y) (errCount_nonneg E y)
  have hg0 : 0 ≤ g := expect_nonneg fun y _ => hind0 y
  have her0 : 0 ≤ er := expect_nonneg fun y _ => hT0 y
  have hpt : ∀ y, inEvent L T y * errCount E y ≤ M * inEvent L T y := fun y => by
    rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hkM y) (hind0 y)
  have herM : er ≤ M * g := by
    rw [hg, mul_expect]
    exact expect_le_expect fun y _ => hpt y
  have hθ0 : 0 ≤ θ := div_nonneg her0 (mul_nonneg hM0 hg0)
  have hθ1 : θ ≤ 1 := by
    rcases (mul_nonneg hM0 hg0).eq_or_lt with h | h
    · rw [hθ, ← h, div_zero]; exact zero_le_one
    · exact (div_le_one h).mpr herM
  have hsingle : ∀ (F : Ω → ℝ), (∀ y, 0 ≤ F y) → ∀ y, F y / N ≤ 𝔼 y', F y' := by
    intro F hF y
    rw [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (single_le_sum (fun y' _ => hF y') (mem_univ y)) hN.le
  have hin1 : ∀ y, L y ∈ T → inEvent L T y = 1 := fun y hy => by simp [inEvent, hy]
  have hin0 : ∀ y, L y ∉ T → inEvent L T y = 0 := fun y hy => by simp [inEvent, hy]
  have hwf : ∀ y, L y ∈ T → ∀ u, 0 < (if E y u then θ else 1 - θ) := by
    intro y hy u
    split
    · rename_i hu
      have h1 := hsingle _ hT0 y
      rw [hin1 y hy, one_mul] at h1
      have her' : 0 < er :=
        lt_of_lt_of_le (div_pos (by linarith [one_le_errCount hu]) hN) h1
      exact div_pos her' (her'.trans_le herM)
    · rename_i hu
      have hu' : E y u = false := by simpa using hu
      have h2 := hsingle (fun y' => M * inEvent L T y' - inEvent L T y' * errCount E y')
        (fun y' => by linarith [hpt y']) y
      have e : (𝔼 y', (M * inEvent L T y' - inEvent L T y' * errCount E y')) = M * g - er := by
        rw [expect_sub_distrib, ← mul_expect]
      rw [e, hin1 y hy, mul_one, one_mul] at h2
      have hok := one_le_okCount hu'
      have hsum := errCount_add_okCount E y
      have hgap : 0 < M * g - er :=
        lt_of_lt_of_le (div_pos (by rw [← hMdef] at hsum; linarith) hN) h2
      have hMg : 0 < M * g := by linarith
      rw [sub_pos, hθ, div_lt_one hMg]
      linarith
  let w : Ω → ℝ := fun y => if L y ∈ T then ∏ u, (if E y u then θ else 1 - θ) else 1 / N
  let q : Ω → ℝ := fun y => lawProb V (V y) * (1 / n) * w y
  have hwpos : ∀ y, 0 < w y := by
    intro y
    simp only [w]
    split
    · rename_i hy
      exact prod_pos fun u _ => hwf y hy u
    · positivity
  have hP : ∀ y, 0 < lawProb V (V y) := lawProb_pos V
  -- total mass at most one
  have hsum : ∑ y, q y ≤ 1 := by
    rw [← sum_fiberwise_of_maps_to (g := L) (t := univ) (fun y _ => mem_univ _)]
    calc ∑ l, ∑ y ∈ univ.filter (fun y => L y = l), q y ≤ ∑ _l : Λ, 1 / n := by
          refine sum_le_sum fun l _ => ?_
          by_cases hl : l ∈ T
          · have hin : Set.InjOn (fun y => (V y, E y)) (univ.filter fun y => L y = l) := by
              intro y hy y' hy' he
              have hy1 : L y = l := by simpa using hy
              have hy2 : L y' = l := by simpa using hy'
              simp only [Prod.mk.injEq] at he
              exact hinj y y' (hy1.trans hy2.symm) (hy1 ▸ hl) he.1 he.2
            have hfib := fiber_le V E _ hin hθ0 hθ1
            calc ∑ y ∈ univ.filter (fun y => L y = l), q y =
                  (1 / n) * ∑ y ∈ univ.filter (fun y => L y = l),
                    lawProb V (V y) * ∏ u, (if E y u then θ else 1 - θ) := by
                  rw [mul_sum]
                  refine sum_congr rfl fun y hy => ?_
                  have hyl : L y = l := (mem_filter.mp hy).2
                  simp only [q, w, hyl, hl, ite_true]
                  ring
              _ ≤ (1 / n) * 1 := mul_le_mul_of_nonneg_left hfib (by positivity)
              _ = 1 / n := mul_one _
          · calc ∑ y ∈ univ.filter (fun y => L y = l), q y ≤
                  ∑ y ∈ univ.filter (fun y => L y = l), (1 / n) * (1 / N) := by
                  refine sum_le_sum fun y hy => ?_
                  have hyl : L y = l := (mem_filter.mp hy).2
                  simp only [q, w, hyl, hl, ite_false]
                  have h1 := lawProb_le_one V (V y)
                  have h2 : 0 < 1 / n * (1 / N) := by positivity
                  calc lawProb V (V y) * (1 / n) * (1 / N) =
                        lawProb V (V y) * (1 / n * (1 / N)) := by ring
                    _ ≤ 1 * (1 / n * (1 / N)) := mul_le_mul_of_nonneg_right h1 h2.le
                    _ = 1 / n * (1 / N) := one_mul _
              _ ≤ ∑ _y : Ω, (1 / n) * (1 / N) :=
                  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
              _ = 1 / n := by
                  rw [sum_const, card_univ, nsmul_eq_mul, ← hNdef]
                  field_simp
      _ = 1 := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← hndef]
          field_simp
  -- Gibbs
  have hqpos : ∀ y, 0 < q y := fun y => mul_pos (mul_pos (hP y) (by positivity)) (hwpos y)
  have hgibbs : (𝔼 y, Real.log (N * q y)) ≤ 0 := by
    calc (𝔼 y, Real.log (N * q y)) ≤ 𝔼 y, (N * q y - 1) :=
          expect_le_expect fun y _ => Real.log_le_sub_one_of_pos (mul_pos hN (hqpos y))
      _ = (∑ y, q y) - 1 := by
          rw [expect_sub_distrib, Fintype.expect_const, ← mul_expect,
            Fintype.expect_eq_sum_div_card, ← hNdef, mul_div_cancel₀ _ hN.ne']
      _ ≤ 0 := by linarith
  have hlogw : ∀ y, Real.log (w y) = (inEvent L T y * errCount E y) * Real.log θ +
      (M * inEvent L T y - inEvent L T y * errCount E y) * Real.log (1 - θ) -
      (1 - inEvent L T y) * Real.log N := by
    intro y
    by_cases hy : L y ∈ T
    · simp only [w, hy, ite_true, hin1 y hy]
      rw [Real.log_prod (fun u _ => (hwf y hy u).ne')]
      have e : ∀ u, Real.log (if E y u then θ else 1 - θ) =
          (if E y u then (1 : ℝ) else 0) * Real.log θ +
            (if E y u then (0 : ℝ) else 1) * Real.log (1 - θ) := by
        intro u; split <;> simp
      rw [sum_congr rfl fun u _ => e u, sum_add_distrib, ← sum_mul, ← sum_mul]
      have h := errCount_add_okCount E y
      rw [← hMdef] at h
      have h1 : (∑ u, if E y u then (1 : ℝ) else 0) = errCount E y := rfl
      have h2 : (∑ u, if E y u then (0 : ℝ) else 1) = okCount E y := rfl
      rw [h1, h2, show okCount E y = M - errCount E y by linarith]
      ring
    · simp only [w, hy, ite_false, hin0 y hy, one_div, Real.log_inv]
      ring
  have hlog : ∀ y, Real.log (N * q y) = Real.log N + Real.log (lawProb V (V y)) -
      Real.log n + Real.log (w y) := by
    intro y
    simp only [q]
    rw [Real.log_mul hN.ne' (hqpos y).ne', Real.log_mul (mul_pos (hP y) (by positivity)).ne'
      (hwpos y).ne', Real.log_mul (hP y).ne' (by positivity), one_div, Real.log_inv]
    ring
  have hE : (𝔼 y, Real.log (N * q y)) = Real.log N - shannon V * Real.log 2 - Real.log n +
      (er * Real.log θ + (M * g - er) * Real.log (1 - θ) - (1 - g) * Real.log N) := by
    simp only [hlog, hlogw]
    simp only [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← expect_mul,
      ← mul_expect]
    rw [shannon_nat]
    ring
  rw [hE] at hgibbs
  have hbin : -(er * Real.log θ) - (M * g - er) * Real.log (1 - θ) =
      M * g * Real.binEntropy θ := by
    rcases (mul_nonneg hM0 hg0).eq_or_lt with h | h
    · have : er = 0 := le_antisymm (h ▸ herM) her0
      rw [← h, this]; ring
    · have her' : er = θ * (M * g) := by rw [hθ, div_mul_cancel₀ _ h.ne']
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
        Real.negMulLog, her']
      ring
  nlinarith [hbin]

end Gibbs

end

end PrimeLookup
