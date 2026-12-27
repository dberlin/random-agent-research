module

public import Thm9_ExactCost

/-!
# Theorem 9: matching bounds for exact communication

When `q > B`, spend `⌈Λ_q⌉ + 3` bits per residual row in the first round of the
correlation construction. The factor eight absorbs rounding in both the class count
and the block count. This makes the block map injective, even at `Λ_q = 0`.
When `q ≤ B`, sending the residual odd set instead costs at most `n Λ_q + 5 B`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-- The capped class count still supplies at least one block per word. -/
theorem fine_blocks_cover {b B t q s : ℕ} (hn : 1 ≤ n0 b B t) (hq : n0 b B t ≤ q)
    (hs : 2 ^ b ≤ q * 2 ^ s) :
    2 ^ b ≤ Nblk b B t q (n0 b B t * (s + 3) + 1) := by
  let n := n0 b B t
  let r := n * (s + 3) + 1
  have hk : 1 ≤ kblk b B t q := (Nat.one_le_div_iff hn).mpr hq
  have hA : Acl b B t r = 2 ^ s * 8 := by
    rw [Acl, show r - 1 = n0 b B t * (s + 3) from rfl, Nat.mul_div_cancel_left _ hn, pow_add]
    norm_num
  have hJ : min (2 ^ b) (2 * n * 2 ^ s) ≤ Jcl b B t r := by
    rw [Jcl_eq b B t r hn, hA]
    refine le_trans (min_le_min_left _ ?_) (le_max_right _ _)
    change 2 * n * 2 ^ s ≤ n * (2 ^ s * 8) / 3
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 3)]
    nlinarith [Nat.zero_le (n * 2 ^ s)]
  have hqk : q ≤ 2 * n * kblk b B t q := by
    have h := Nat.div_add_mod q n
    have hrem := Nat.mod_lt q (show 0 < n from hn)
    have hnk : n ≤ n * (q / n) := Nat.le_mul_of_pos_right _ hk
    change q ≤ 2 * n * (q / n)
    linarith
  change 2 ^ b ≤ Jcl b B t r * kblk b B t q
  rcases le_total (2 ^ b) (2 * n * 2 ^ s) with h | h
  · rw [min_eq_left h] at hJ
    exact le_trans hJ (Nat.le_mul_of_pos_right _ hk)
  · rw [min_eq_right h] at hJ
    calc 2 ^ b ≤ q * 2 ^ s := hs
      _ ≤ 2 * n * kblk b B t q * 2 ^ s := Nat.mul_le_mul_right _ hqk
      _ = 2 * n * 2 ^ s * kblk b B t q := by ring
      _ ≤ Jcl b B t r * kblk b B t q := Nat.mul_le_mul_right _ hJ

/-- The feedback protocol with singleton blocks. Empty slots may be sent as padding. -/
theorem exactFwd_le_feedback {b B t q : ℕ} (hn : 1 ≤ n0 b B t) (hq : B < q) :
    (exactFwd b B t q : ℝ) ≤ (n0 b B t : ℝ) * Lam b B q + 5 * B := by
  let s := ⌈Lam b B q⌉₊
  have hnB : n0 b B t ≤ B := Nat.sub_le _ _
  have hnq := hnB.trans hq.le
  have hqR : (0 : ℝ) < q := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le B) hq
  have hs : 2 ^ b ≤ q * 2 ^ s := by
    have hlog : Real.logb 2 ((2 : ℝ) ^ b) ≤ Real.logb 2 ((q : ℝ) * 2 ^ s) := by
      rw [logb2_pow, Real.logb_mul hqR.ne' (by positivity), logb2_pow]
      exact sub_le_iff_le_add'.mp ((Lam_ge_of_lt (b := b) hq).trans (Nat.le_ceil _))
    rw [Real.logb_le_logb (by norm_num) (by positivity) (by positivity)] at hlog
    exact_mod_cast hlog
  have hcost := exactFwd_le_of_fine b B t q (n0 b B t * (s + 3) + 1) (by omega) hn
    ((Nat.one_le_div_iff hn).mpr hnq) (fine_blocks_cover hn hnq hs)
  have hcostR : (exactFwd b B t q : ℝ) ≤ (n0 b B t : ℝ) * ((s : ℝ) + 3) + 1 := by
    exact_mod_cast hcost
  have hsR : (s : ℝ) ≤ Lam b B q + 1 := (Nat.ceil_lt_add_one (Lam_nonneg b B q)).le
  have hnBR : (n0 b B t : ℝ) ≤ B := by exact_mod_cast hnB
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hn.trans hnB
  linarith [mul_le_mul_of_nonneg_left hsR (Nat.cast_nonneg (α := ℝ) (n0 b B t))]

/-- The odd-set protocol loses only the entropy term `n log₂(B/n)` and rounding. -/
theorem exactFwd_le_short_feedback {b B t q : ℕ} (hn : 1 ≤ n0 b B t)
    (hnM : n0 b B t ≤ 2 ^ b) (hq : q ≤ B) :
    (exactFwd b B t q : ℝ) ≤ (n0 b B t : ℝ) * Lam b B q + 5 * B := by
  have hnB : n0 b B t ≤ B := Nat.sub_le _ _
  have hnR : (0 : ℝ) < n0 b B t := by exact_mod_cast hn
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hn.trans hnB
  have hBpos : (0 : ℝ) < B := by linarith
  have hlog : Real.logb 2 ((2 : ℝ) ^ b / n0 b B t)
      ≤ Lam b B q + Real.logb 2 ((B : ℝ) / n0 b B t) := by
    have hL : Real.logb 2 ((2 : ℝ) ^ b / B) ≤ Lam b B q := by
      rw [Lam, max_eq_left (show (q : ℝ) ≤ B by exact_mod_cast hq)]
      exact le_max_right _ _
    rw [Real.logb_div (by positivity) hBpos.ne'] at hL
    rw [Real.logb_div (by positivity) hnR.ne', Real.logb_div hBpos.ne' hnR.ne']
    linarith
  have hnBR : (n0 b B t : ℝ) ≤ B := by exact_mod_cast hnB
  linarith [exactFwd_le_odd b B t q hn hnM, n_logb_ratio_le hn hnB,
    mul_le_mul_of_nonneg_left hlog hnR.le]

/-- In the large-word regime both the row count and the rounding loss fit the budget. -/
theorem exactFwd_upper {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) {b B t q : ℕ} (hb : 1 ≤ b)
    (hlow : c₀ * 2 ^ b / b ≤ (B : ℝ)) (hhigh : (B : ℝ) ≤ C₀ * 2 ^ b / b) (ht : t < B * b) :
    (exactFwd b B t q : ℝ) - aval b B t * Lam b B q ≤ (bthr c₀ C₀ : ℝ) * B := by
  rcases le_total b (bthr c₀ C₀) with hs | hl
  · have hcost : (exactFwd b B t q : ℝ) ≤ (B : ℝ) * bthr c₀ C₀ := by
      exact_mod_cast (exactFwd_le b B t q).trans (Nat.mul_le_mul_left B hs)
    linarith [mul_nonneg (aval_nonneg hb ht.le) (Lam_nonneg b B q)]
  have hbB := b_le_B hc₀ hb (by rw [bthr] at hl; omega) hlow
  have hB : 1 ≤ B := hb.trans hbB
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hL : Lam b B q ≤ (B : ℝ) := by
    have hm : (1 : ℝ) ≤ max (B : ℝ) q := le_trans (by exact_mod_cast hB) (le_max_left _ _)
    refine max_le hBpos.le ?_
    rw [Real.logb_div (by positivity) (by linarith), logb2_pow]
    have hbBR : (b : ℝ) ≤ B := by exact_mod_cast hbB
    linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hm]
  have hn : 1 ≤ n0 b B t := by
    have h := (Nat.div_lt_iff_lt_mul hb).mpr ht
    rw [n0]; omega
  have hcost : (exactFwd b B t q : ℝ) ≤ (n0 b B t : ℝ) * Lam b B q + 5 * B := by
    rcases le_or_gt q B with hq | hq
    · have hC : C₀ ≤ (b : ℝ) := (Nat.le_ceil C₀).trans (by exact_mod_cast
        (show ⌈C₀⌉₊ ≤ b by rw [bthr] at hl; omega))
      have hBM : (B : ℝ) ≤ 2 ^ b := by
        refine hhigh.trans ?_
        rw [div_le_iff₀ (show (0 : ℝ) < b by exact_mod_cast hb), mul_comm ((2 : ℝ) ^ b)]
        exact mul_le_mul_of_nonneg_right hC (by positivity)
      exact exactFwd_le_short_feedback hn ((show n0 b B t ≤ B from Nat.sub_le _ _).trans
        (by exact_mod_cast hBM)) hq
    · exact exactFwd_le_feedback hn hq
  have h6 : (6 : ℝ) ≤ bthr c₀ C₀ := by exact_mod_cast (show 6 ≤ bthr c₀ C₀ by rw [bthr]; omega)
  linarith [n0_mul_le (q := q) hb ht.le le_rfl, mul_le_mul_of_nonneg_right h6 hBpos.le]

/-- The minimum is attained: the set is nonempty even without feedback or probes. -/
theorem Cstar9_at_exactFwd (b B t q : ℕ) : Cstar9 b B t (exactFwd b B t q) q = 1 := by
  have hmem : exactFwd b B t q ∈ exactSet b B t q := Nat.sInf_mem ⟨_, mem_exactSet b B t q⟩
  obtain ⟨T, enc, dec, hleg, hex⟩ := hmem
  refine le_antisymm (Cstar9_le_one _ _ _ _ _) (le_Cstar9 ⟨T, enc, dec, hleg, ?_⟩)
  have he : ∀ g x, tableSign (runProto (bits x) (dec g) (enc x)) * lookupSign g x = 1 := by
    intro g x
    rw [hex g x, ← sq, ← sq_abs, abs_lookupSign, one_pow]
  simp only [corr9, he, expect_const univ_nonempty, abs_one]

/-- **Theorem 9**, exact prediction with fewer than `B b` probes. -/
theorem theorem9_exactCost : Theorem9ExactCost := by
  intro c₀ C₀ hc₀ hC₀
  refine ⟨max (2 * KU c₀ C₀) (bthr c₀ C₀ : ℝ), ?_⟩
  intro b B t q hb hlow hhigh ht
  refine ⟨one_le_exactFwd ht, ?_⟩
  change |(exactFwd b B t q : ℝ) - aval b B t * Lam b B q| ≤ _
  rw [abs_le]
  constructor
  · have h := upper9 (q := q) (r := exactFwd b B t q) hc₀ hC₀ hb hlow hhigh ht.le
    rw [Cstar9_at_exactFwd, Real.logb_one] at h
    linarith [le_max_right (0 : ℝ) (aval b B t * Lam b B q - exactFwd b B t q),
      mul_le_mul_of_nonneg_right (le_max_left (2 * KU c₀ C₀) (bthr c₀ C₀ : ℝ))
        (Nat.cast_nonneg (α := ℝ) B)]
  · exact (exactFwd_upper hc₀ hb hlow hhigh ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))

end

end SelectiveLookup.ReadPrice
