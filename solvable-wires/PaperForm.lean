import Mathlib
import Headline

/-!
# Theorems 1 and 2 in the form in which the paper states them

* `piBit_upper_exact`: Theorem 1 with all its data: `n` bottom gates, `n` middle gates, output
  `[top residue ≠ 0]`, `1`-local input wires and exactly `n² + 3 n` wires.
* `lower_exact`: Theorem 2 with the parameter `b = ⌈√(2 log₂ n)⌉` of the paper: for
  `n ≥ 2 ^ ((6d+40)²) + 4⌈log₂ m⌉` every circuit has `n² ≤ K(m,d) · P(b)² · wires`.
* `Pslots_le_six`: `P(b) ≤ 12 b 6^b`.
* `lower_sharp`: the asymptotic form of Theorem 2: for every real `C > 2 √2 log₂ 6 = 7.31…`
  there are `c > 0` and `n₀` with `c n² / 2 ^ (C √(log₂ n)) ≤ wires` for `n ≥ n₀`.
* `piBit_lower_sharp`: the same for the function `B`, `m = 6`, `d = 1`.
-/

namespace DepthThree

open Finset

/-! ### Theorem 1 -/

/-- **Theorem 1.**  For every `n` there is a circuit of depth three over `ZMod 6` with `1`-local
input wires, `n` bottom gates, `n` middle gates and output `[top residue ≠ 0]` (offset `0`, not
negated) that computes `B` of the product of `n` letters and has exactly `n² + 3 n` wires. -/
theorem piBit_upper_exact (n : ℕ) :
    ∃ Γ : GCircuit 6 (Fin n → S4), Γ.Local 1 ∧ Γ.nB = n ∧ Γ.nM = n ∧ Γ.offset = 0 ∧
      Γ.negate = false ∧ (∀ w, Γ.out w = piBit (List.ofFn w).prod) ∧
      Γ.wires = n ^ 2 + 3 * n :=
  ⟨piCircuit n, pi_local n, rfl, rfl, rfl, rfl, pi_out, pi_wires n⟩

/-! ### Theorem 2 with `b = ⌈√(2 log₂ n)⌉` -/

/-- The parameter of Theorem 2: `b = ⌈√(2 log₂ n)⌉`. -/
noncomputable def bPaper (n : ℕ) : ℕ := ⌈Real.sqrt (2 * Real.logb 2 n)⌉₊

theorem logb_nonneg_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 ≤ Real.logb 2 n :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)

theorem two_rpow_logb {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ^ Real.logb 2 n = n :=
  Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn)

theorem sq_le_pow_bPaper (n : ℕ) (hn : 1 ≤ n) : n ^ 2 ≤ (2 ^ bPaper n) ^ bPaper n := by
  set L := Real.logb 2 n with hL
  have hL0 : 0 ≤ L := logb_nonneg_of_one_le hn
  have hb : Real.sqrt (2 * L) ≤ (bPaper n : ℝ) := Nat.le_ceil _
  have hb2 : 2 * L ≤ (bPaper n : ℝ) * bPaper n := by
    have h0 : 0 ≤ Real.sqrt (2 * L) := Real.sqrt_nonneg _
    have := mul_le_mul hb hb h0 (h0.trans hb)
    rwa [Real.mul_self_sqrt (by linarith)] at this
  have h2 : ((n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ bPaper n) ^ bPaper n := by
    rw [← pow_mul, ← two_rpow_logb hn, ← Real.rpow_natCast, ← Real.rpow_natCast 2 (_ * _),
      ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    rw [← hL]
    linarith
  exact_mod_cast h2

theorem sqrt_two_le : Real.sqrt 2 ≤ 3 / 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- For `n ≥ 2 ^ ((6d+40)²)` the second hypothesis of Theorem 15 holds with `b = ⌈√(2 log₂ n)⌉`. -/
theorem big_paper (d n : ℕ) (hn : 2 ^ ((6 * d + 40) ^ 2) ≤ n) :
    Pslots (bPaper n) * (Qlen d * (2 * Azero d (bPaper n))) ≤ n := by
  refine (big_le d (bPaper n)).trans ?_
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  set L := Real.logb 2 n with hL
  have hL0 : 0 ≤ L := logb_nonneg_of_one_le hn1
  have hLd : (((6 * d + 40) ^ 2 : ℕ) : ℝ) ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hn1.trans_lt' zero_lt_one),
      Real.rpow_natCast]
    exact_mod_cast hn
  set s := Real.sqrt L with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = L := Real.mul_self_sqrt hL0
  have hsd : (6 * d + 40 : ℝ) ≤ s := by
    rw [hs, Real.le_sqrt (by positivity) hL0]
    push_cast at hLd
    linarith
  have hb : (bPaper n : ℝ) < Real.sqrt (2 * L) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have h2L : Real.sqrt (2 * L) = Real.sqrt 2 * s := Real.sqrt_mul (by norm_num) L
  have hr2 := sqrt_two_le
  have hsq2 : Real.sqrt 2 * s ≤ 3 / 2 * s := mul_le_mul_of_nonneg_right hr2 hs0
  have hexp : ((6 * bPaper n + 3 * d + 10 : ℕ) : ℝ) ≤ L := by
    push_cast
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have : (2 : ℝ) ^ (6 * bPaper n + 3 * d + 10) ≤ n := by
    rw [← two_rpow_logb hn1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  exact_mod_cast this

/-- The threshold of `lower_exact`. -/
def nZero (m d : ℕ) : ℕ := 2 ^ ((6 * d + 40) ^ 2) + 4 * Nat.clog 2 m

/-- **Theorem 2, with the parameter of the paper.**  Let `m ≥ 2` and `d` be given.  For all
`n ≥ 2 ^ ((6d+40)²) + 4⌈log₂ m⌉`, every `f : S4 → Bool` that is not constant on some coset
`g V` of the Klein four-group, and every circuit of depth at most three over `ZMod m` with
`d`-local input wires that computes `f` of the product of `n` letters, the number of wires is at
least `n² / (K(m,d) · P(b)²)` with `b = ⌈√(2 log₂ n)⌉`. -/
theorem lower_exact (m d : ℕ) (hm : 2 ≤ m) : ∀ n ≥ nZero m d, ∀ (f : S4 → Bool) (g k₀ : S4),
    k₀ ∈ V4 → f g ≠ f (g * k₀) → ∀ Γ : GCircuit m (Fin n → S4), Γ.Local d →
      (∀ w, Γ.out w = f (List.ofFn w).prod) →
      n ^ 2 ≤ Kconst m d * Pslots (bPaper n) ^ 2 * Γ.wires := by
  intro n hn f g k₀ hk hne Γ hloc hΓ
  unfold nZero at hn
  have hn1 : 2 ^ ((6 * d + 40) ^ 2) ≤ n := by omega
  have hn3 : 4 * Nat.clog 2 m ≤ n ^ 2 :=
    le_trans (le_trans (Nat.le_add_left _ _) hn) (Nat.le_self_pow two_ne_zero n)
  exact wires_lower hm Γ hloc f g k₀ hk hne hΓ (sq_le_pow_bPaper n (le_trans Nat.one_le_two_pow hn1))
    (big_paper d n hn1) hn3

/-! ### The asymptotic constant `2 √2 log₂ 6` -/

/-- `P(b) ≤ 12 b 6^b` for `b ≥ 1`. -/
theorem Pslots_le_six (b : ℕ) (hb : 1 ≤ b) : Pslots b ≤ 12 * b * 6 ^ b := by
  unfold Pslots
  have h6 : (6 : ℕ) ^ b = 3 ^ b * 2 ^ b := by rw [← mul_pow]; norm_num
  have h3 : 3 ≤ 3 ^ b := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have h2 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  rw [h6]
  generalize 3 ^ b = u at *
  generalize 2 ^ b = t at *
  have e : u * (1 + 2 * b * (1 + 4 * t)) = u + 2 * (b * u) + 8 * (b * u * t) := by ring
  have e2 : 12 * b * (u * t) = 12 * (b * u * t) := by ring
  have h4 : b * u * 2 ≤ b * u * t := Nat.mul_le_mul_left _ h2
  have h5 : u ≤ b * u := Nat.le_mul_of_pos_left u hb
  rw [e, e2]
  omega

theorem bPaper_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ bPaper n := by
  have hL : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
  exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.sqrt_pos.2 (by linarith))).ne'

/-- `x² ≤ 2 / (ε log 2)² · 2 ^ (ε x)` for `x ≥ 0`. -/
theorem sq_le_two_rpow {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ 2 / (ε * Real.log 2) ^ 2 * (2 : ℝ) ^ (ε * x) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < ε * Real.log 2 := mul_pos hε hl
  set y := Real.log 2 * (ε * x) with hy
  have hy0 : 0 ≤ y := by positivity
  have he : (2 : ℝ) ^ (ε * x) = Real.exp y := by
    rw [Real.rpow_def_of_pos (by norm_num)]
  have hq := Real.quadratic_le_exp_of_nonneg hy0
  rw [he, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : y ^ 2 = (ε * Real.log 2) ^ 2 * x ^ 2 := by rw [hy]; ring
  nlinarith

/-- The loss `P(b)²` with `b = ⌈√(2 log₂ n)⌉` is at most `M · 2 ^ (C √(log₂ n))` for every
`C > 2 √2 log₂ 6`. -/
theorem Pslots_sq_le (C : ℝ) (hC : 2 * Real.sqrt 2 * Real.logb 2 6 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 2 ≤ n →
      ((Pslots (bPaper n) : ℕ) : ℝ) ^ 2 ≤ M * (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 n)) := by
  set a := Real.logb 2 6 with ha
  set ε := C - 2 * Real.sqrt 2 * a with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨144 * 36 * (8 / (ε * Real.log 2) ^ 2 + 2), by positivity, ?_⟩
  intro n hn
  set L := Real.logb 2 n with hL
  have hL0 : 0 ≤ L := logb_nonneg_of_one_le (by omega)
  set s := Real.sqrt L with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set b := bPaper n with hbdef
  have hb1 : 1 ≤ b := bPaper_pos hn
  have hbr : (b : ℝ) ≤ Real.sqrt 2 * s + 1 := by
    have h : (b : ℝ) < Real.sqrt (2 * L) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have h2L : Real.sqrt (2 * L) = Real.sqrt 2 * s := Real.sqrt_mul (by norm_num) L
    linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  -- `P(b) ≤ 12 b 6^b`
  have hP : ((Pslots b : ℕ) : ℝ) ≤ 12 * b * (6 : ℝ) ^ b := by
    exact_mod_cast Pslots_le_six b hb1
  -- `(6^b)² ≤ 36 · 2 ^ ((C - ε) s)`
  have h6 : (6 : ℝ) = 2 ^ a := (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
  have ha0 : 0 < a := Real.logb_pos (by norm_num) (by norm_num)
  have h36 : ((6 : ℝ) ^ b) ^ 2 ≤ 36 * (2 : ℝ) ^ ((2 * Real.sqrt 2 * a) * s) := by
    have e1 : ((6 : ℝ) ^ b) ^ 2 = (2 : ℝ) ^ (2 * a * b) := by
      rw [← pow_mul, h6, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      push_cast
      ring_nf
    have e2 : (36 : ℝ) = (2 : ℝ) ^ (2 * a) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), ← h6, Real.rpow_two]
      norm_num
    rw [e1, e2, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  -- `b² ≤ 4 s² + 2`
  have hb2 : (b : ℝ) ^ 2 ≤ 4 * s ^ 2 + 2 := by
    have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : (b : ℝ) ^ 2 ≤ (Real.sqrt 2 * s + 1) ^ 2 := pow_le_pow_left₀ hb0 hbr 2
    nlinarith [sq_nonneg (Real.sqrt 2 * s - 1)]
  -- `4 s² + 2 ≤ (8 / (ε log 2)² + 2) · 2 ^ (ε s)`
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ε * s) := Real.one_le_rpow (by norm_num) (by positivity)
  have hs2 := sq_le_two_rpow hε0 hs0
  have hpoly : 4 * s ^ 2 + 2 ≤ (8 / (ε * Real.log 2) ^ 2 + 2) * (2 : ℝ) ^ (ε * s) := by
    have : 8 / (ε * Real.log 2) ^ 2 * (2 : ℝ) ^ (ε * s) =
        4 * (2 / (ε * Real.log 2) ^ 2 * (2 : ℝ) ^ (ε * s)) := by ring
    nlinarith
  have hsplit : (2 : ℝ) ^ (C * s) = (2 : ℝ) ^ (ε * s) * (2 : ℝ) ^ ((2 * Real.sqrt 2 * a) * s) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    rw [hε]
    ring
  have hP2 : ((Pslots b : ℕ) : ℝ) ^ 2 ≤ 144 * (b : ℝ) ^ 2 * ((6 : ℝ) ^ b) ^ 2 := by
    have h0 : (0 : ℝ) ≤ ((Pslots b : ℕ) : ℝ) := Nat.cast_nonneg _
    have := pow_le_pow_left₀ h0 hP 2
    calc ((Pslots b : ℕ) : ℝ) ^ 2 ≤ (12 * b * (6 : ℝ) ^ b) ^ 2 := this
      _ = 144 * (b : ℝ) ^ 2 * ((6 : ℝ) ^ b) ^ 2 := by ring
  have hX : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 * Real.sqrt 2 * a) * s) := by positivity
  calc ((Pslots b : ℕ) : ℝ) ^ 2 ≤ 144 * (b : ℝ) ^ 2 * ((6 : ℝ) ^ b) ^ 2 := hP2
    _ ≤ 144 * (4 * s ^ 2 + 2) * (36 * (2 : ℝ) ^ ((2 * Real.sqrt 2 * a) * s)) := by
        gcongr
    _ ≤ 144 * ((8 / (ε * Real.log 2) ^ 2 + 2) * (2 : ℝ) ^ (ε * s)) *
          (36 * (2 : ℝ) ^ ((2 * Real.sqrt 2 * a) * s)) := by gcongr
    _ = 144 * 36 * (8 / (ε * Real.log 2) ^ 2 + 2) * (2 : ℝ) ^ (C * s) := by
        rw [hsplit]; ring

/-- **Theorem 2, asymptotic form.**  Let `m ≥ 2`, `d` and a real `C > 2 √2 log₂ 6 = 7.311…` be
given.  There are `c > 0` and `n₀` such that for all `n ≥ n₀` and every `f : S4 → Bool` that is
not constant on some coset of the Klein four-group, every circuit of depth at most three over
`ZMod m` with `d`-local input wires that computes `f` of the product of `n` letters has at least
`c n² / 2 ^ (C √(log₂ n))` wires. -/
theorem lower_sharp (m d : ℕ) (hm : 2 ≤ m) (C : ℝ)
    (hC : 2 * Real.sqrt 2 * Real.logb 2 6 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (f : S4 → Bool) (g k₀ : S4), k₀ ∈ V4 →
      f g ≠ f (g * k₀) → ∀ Γ : GCircuit m (Fin n → S4), Γ.Local d →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 n)) ≤ (Γ.wires : ℝ) := by
  obtain ⟨M, hM, hPM⟩ := Pslots_sq_le C hC
  have hK := Kconst_pos hm d
  have hKr : (0 : ℝ) < Kconst m d := by exact_mod_cast hK
  refine ⟨1 / (Kconst m d * M), by positivity, nZero m d, ?_⟩
  intro n hn f g k₀ hk hne Γ hloc hΓ
  have key := lower_exact m d hm n hn f g k₀ hk hne Γ hloc hΓ
  have hn2 : 2 ≤ n := by
    have : 2 ≤ 2 ^ ((6 * d + 40) ^ 2) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by omega)))
    unfold nZero at hn
    omega
  have hP := hPM n hn2
  have hR : (0 : ℝ) < (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 n)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have keyR : (n : ℝ) ^ 2 ≤ Kconst m d * ((Pslots (bPaper n) : ℕ) : ℝ) ^ 2 * Γ.wires := by
    exact_mod_cast key
  have hW : (0 : ℝ) ≤ Γ.wires := Nat.cast_nonneg _
  have h1 : (n : ℝ) ^ 2 ≤ Kconst m d * M *
      ((2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 n)) * Γ.wires) := by
    calc (n : ℝ) ^ 2 ≤ Kconst m d * ((Pslots (bPaper n) : ℕ) : ℝ) ^ 2 * Γ.wires := keyR
      _ ≤ Kconst m d * (M * (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 n))) * Γ.wires := by
          gcongr
      _ = _ := by ring
  rw [div_le_iff₀ hR, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **Theorem 2 for `B`, `m = 6`, `d = 1`, asymptotic form** (with Theorem 1: Corollary 3). -/
theorem piBit_lower_sharp (C : ℝ) (hC : 2 * Real.sqrt 2 * Real.logb 2 6 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ Γ : GCircuit 6 (Fin n → S4), Γ.Local 1 →
      (∀ w, Γ.out w = piBit (List.ofFn w).prod) →
      c * (n : ℝ) ^ 2 / (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 n)) ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := lower_sharp 6 1 (by norm_num) C hC
  exact ⟨c, hc, n₀, fun n hn Γ hloc hΓ =>
    h n hn piBit 1 vv vv_mem_V4 piBit_vv Γ hloc hΓ⟩

/-- `K(6,1) = 2404`. -/
theorem Kconst_six_one : Kconst 6 1 = 2404 := by decide

end DepthThree

#print axioms DepthThree.piBit_upper_exact
#print axioms DepthThree.lower_exact
#print axioms DepthThree.lower_sharp
#print axioms DepthThree.piBit_lower_sharp
