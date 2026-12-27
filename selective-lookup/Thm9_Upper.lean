module

public import Thm9_Assemble
public import Thm8_Upper

/-!
# Theorem 9: the upper bound

Paper, "Consistency", last paragraph. With `N' = 2^q |𝓕 m|` mask and response pairs the
expected maximum of squares at `m` free rows picks up an extra `D = max(1, q/B)` inside
the per-row factor: `b^{-m}((4+s)^2 + D)^m`. Dividing by `(D/b)^a` the remaining factor
is the `B`-th power of `(D/b)^{s/l} + (4+s)^2 2^{-s} D^{s/l-1}`, which is at most `8 + e^11`:
the first term is at most eight even at negative `s`, and the second is bounded because
`-3 ≤ s ≤ l` and `D ≥ 1`. So `Corr² ≤ exp(O(B)) 2^r (D/b)^a`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-- `D = 4 max(1, q/B)`. -/
def Dval (B q : ℕ) : ℝ := 4 * max 1 ((q : ℝ) / B)

theorem four_le_Dval (B q : ℕ) : (4 : ℝ) ≤ Dval B q := by
  rw [Dval]
  have : (1 : ℝ) ≤ max 1 ((q : ℝ) / B) := le_max_left _ _
  linarith

theorem one_le_Dval (B q : ℕ) : (1 : ℝ) ≤ Dval B q := le_trans (by norm_num) (four_le_Dval B q)

theorem Dval_pos (B q : ℕ) : (0 : ℝ) < Dval B q := by
  have := four_le_Dval B q; linarith

/-- The enlarged degree parameter: the response pairs cost `⌈q/B⌉` more. -/
def coverK9 (b B t q m : ℕ) : ℕ := coverK b B t m + ⌈(q : ℝ) / B⌉₊

theorem one_le_coverK9 (b B t q m : ℕ) : 1 ≤ coverK9 b B t q m := by
  have := coverK_ge_two b B t m
  rw [coverK9]; omega

theorem coverK9_size {b B t q m : ℕ} (hB : 1 ≤ B) {N : ℝ}
    (hN : N ≤ Real.exp ((B : ℝ) * coverK b B t m)) (hN0 : 0 ≤ N) :
    (2 : ℝ) ^ q * N ≤ Real.exp ((B : ℝ) * coverK9 b B t q m) := by
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hq : (q : ℝ) ≤ (B : ℝ) * (⌈(q : ℝ) / B⌉₊ : ℕ) := by
    have h1 : (q : ℝ) / B ≤ (⌈(q : ℝ) / B⌉₊ : ℕ) := Nat.le_ceil _
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  have h2q : (2 : ℝ) ^ q ≤ Real.exp (q : ℝ) := by
    have hlog : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    calc (2 : ℝ) ^ q = Real.exp ((q : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast (2 : ℝ) q, Real.rpow_def_of_pos (by norm_num)]
          ring_nf
      _ ≤ Real.exp (q : ℝ) := by
          refine Real.exp_le_exp.mpr ?_
          have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
          nlinarith
  calc (2 : ℝ) ^ q * N ≤ Real.exp (q : ℝ) * Real.exp ((B : ℝ) * coverK b B t m) :=
        mul_le_mul h2q hN hN0 (Real.exp_pos _).le
    _ = Real.exp ((q : ℝ) + (B : ℝ) * coverK b B t m) := by rw [← Real.exp_add]
    _ ≤ Real.exp ((B : ℝ) * coverK9 b B t q m) := by
        refine Real.exp_le_exp.mpr ?_
        rw [coverK9]
        push_cast
        nlinarith

theorem two_coverK9_le {b B t q m : ℕ} (hB : 1 ≤ B) (hs3 : (-3 : ℝ) ≤ sval b B t m) :
    2 * (coverK9 b B t q m : ℝ) - 1 ≤ 25 * (sval b B t m + 6) ^ 2 + Dval B q := by
  have hBR : (0 : ℝ) < (B : ℝ) := by
    have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  set s : ℝ := sval b B t m with hs
  have hsq9 : (9 : ℝ) ≤ (s + 6) ^ 2 := by rw [hs]; nlinarith [hs3]
  have hKle : (coverK b B t m : ℝ) ≤ 12 * (s + 6) ^ 2 + 3 := by
    have hc : ((⌈12 * (s + 6) ^ 2⌉₊ : ℕ) : ℝ) ≤ 12 * (s + 6) ^ 2 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hcast : ((coverK b B t m : ℕ) : ℝ) = ((⌈12 * (s + 6) ^ 2⌉₊ : ℕ) : ℝ) + 2 := by
      rw [coverK, ← hs]; push_cast; ring
    rw [hcast]; linarith
  have hqn : (0 : ℝ) ≤ (q : ℝ) / B := by positivity
  have hceil : ((⌈(q : ℝ) / B⌉₊ : ℕ) : ℝ) ≤ (q : ℝ) / B + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hqn)
  have hD : 2 * ((q : ℝ) / B + 1) ≤ Dval B q := by
    rw [Dval]
    have h1 : (q : ℝ) / B ≤ max 1 ((q : ℝ) / B) := le_max_right _ _
    have h2 : (1 : ℝ) ≤ max 1 ((q : ℝ) / B) := le_max_left _ _
    linarith
  have hcast : (coverK9 b B t q m : ℝ)
      = (coverK b B t m : ℝ) + ((⌈(q : ℝ) / B⌉₊ : ℕ) : ℝ) := by
    rw [coverK9]; push_cast; ring
  rw [hcast]
  linarith

/-! ### The key ratio bound -/

theorem key_ratio {B m : ℕ} {a s Dd L : ℝ}
    (hB : (1 : ℝ) ≤ B) (hmB : (m : ℝ) ≤ B) (ha : 0 ≤ a) (hs3 : -3 ≤ s)
    (hL : 0 < L) (hid : ((m : ℝ) - a) * L = s * B * Real.log 2)
    (hDd1 : 1 ≤ Dd) (hDdL : Real.log Dd ≤ L) :
    (m : ℝ) * Real.log (25 * (s + 6) ^ 2 + Dd) - (m : ℝ) * L + a * (L - Real.log Dd)
      ≤ 12 * B := by
  set d : ℝ := Real.log Dd with hd
  have hd0 : 0 ≤ d := Real.log_nonneg hDd1
  have hDdpos : (0 : ℝ) < Dd := by linarith
  set X : ℝ := 25 * (s + 6) ^ 2 + Dd with hX
  have hsq : (0 : ℝ) ≤ (s + 6) ^ 2 := sq_nonneg _
  have hXpos : (0 : ℝ) < X := by rw [hX]; nlinarith
  have hXD : Dd ≤ X := by rw [hX]; nlinarith
  set ρ : ℝ := Real.log X - d with hρ
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, hd]
    exact sub_nonneg.mpr (Real.log_le_log hDdpos hXD)
  set τ : ℝ := (L - d) / L with hτ
  have hτ0 : 0 ≤ τ := div_nonneg (by linarith) hL.le
  have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one hL]; linarith
  set σ : ℝ := s * Real.log 2 * τ with hσ
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsl : s * Real.log 2 ≤ L := by nlinarith [hid, hmB, ha, hL, hB]
  -- the first term
  have hexpσ : Real.exp (-σ) ≤ 8 := by
    have h1 : -σ ≤ 3 * Real.log 2 := by
      have hst : (0 : ℝ) ≤ 3 + s * τ := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ s + 3 by linarith) hτ0, hτ1]
      rw [hσ]
      nlinarith [mul_nonneg hlog2.le hst]
    have h8 : Real.exp (3 * Real.log 2) = 8 := by
      rw [show (3 : ℝ) * Real.log 2 = Real.log 8 by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring]
      exact Real.exp_log (by norm_num)
    calc Real.exp (-σ) ≤ Real.exp (3 * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = 8 := h8
  -- the second term
  have hsecond : 25 * (s + 6) ^ 2 / Dd * Real.exp (-σ) ≤ Real.exp 11 := by
    have hkey : s * Real.log 2 - σ ≤ d := by
      have he : s * Real.log 2 - σ = s * Real.log 2 * d / L := by
        rw [hσ, hτ]; field_simp; ring
      rw [he, div_le_iff₀ hL]
      nlinarith [hd0, hsl]
    have hstep : Real.exp (-σ) / Dd ≤ Real.exp (-(s * Real.log 2)) := by
      rw [div_le_iff₀ hDdpos]
      have hre : Real.exp (-(s * Real.log 2)) * Dd = Real.exp (-(s * Real.log 2) + d) := by
        rw [Real.exp_add, hd, Real.exp_log hDdpos]
      rw [hre]
      exact Real.exp_le_exp.mpr (by linarith)
    calc 25 * (s + 6) ^ 2 / Dd * Real.exp (-σ)
        = 25 * (s + 6) ^ 2 * (Real.exp (-σ) / Dd) := by ring
      _ ≤ 25 * (s + 6) ^ 2 * Real.exp (-(s * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ Real.exp 11 := const_bound hs3
  -- combine
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he11 : (12 : ℝ) ≤ Real.exp 11 := by linarith [Real.add_one_le_exp (11 : ℝ)]
  have he12 : Real.exp 11 + 8 ≤ Real.exp 12 := by
    have hsp : Real.exp 12 = Real.exp 11 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (11 : ℝ)]
  have hDdne : Dd ≠ 0 := ne_of_gt hDdpos
  have hLne : L ≠ 0 := ne_of_gt hL
  have hexpρ : Real.exp ρ = 1 + 25 * (s + 6) ^ 2 / Dd := by
    rw [hρ, Real.exp_sub, Real.exp_log hXpos, hd, Real.exp_log hDdpos, hX, add_div,
      div_self hDdne]
    ring
  have hmain : Real.exp (ρ - σ) ≤ Real.exp 12 := by
    have hsplit : Real.exp (ρ - σ) = Real.exp ρ * Real.exp (-σ) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit, hexpρ]
    have hpos : (0 : ℝ) < Real.exp (-σ) := Real.exp_pos _
    calc (1 + 25 * (s + 6) ^ 2 / Dd) * Real.exp (-σ)
        = Real.exp (-σ) + 25 * (s + 6) ^ 2 / Dd * Real.exp (-σ) := by ring
      _ ≤ 8 + Real.exp 11 := by linarith
      _ ≤ Real.exp 12 := by linarith
  have hρσ : ρ - σ ≤ 12 := Real.exp_le_exp.mp hmain
  have hBσ : (B : ℝ) * σ = ((m : ℝ) - a) * (L - d) := by
    have h1 : (B : ℝ) * σ = (s * (B : ℝ) * Real.log 2) * ((L - d) / L) := by
      rw [hσ, hτ]; ring
    rw [h1, ← hid]
    field_simp
  have hPeq : (m : ℝ) * Real.log X - (m : ℝ) * L + a * (L - d) = (m : ℝ) * ρ - (B : ℝ) * σ := by
    rw [hBσ, hρ]; ring
  rw [hPeq]
  nlinarith [hρ0, hmB, hρσ, hB]

/-! ### The term at one row count -/

theorem term_bound9 {b B t q : ℕ} (hb : 2 ≤ b) (hB : 1 ≤ B) (ht : t ≤ B * b) {m : ℕ}
    (hm : m ∈ coverS b B t) (hDb : Dval B q ≤ (b : ℝ)) :
    Real.exp (B : ℝ) * (2 * (coverK9 b B t q m : ℝ) - 1) ^ m * (Real.exp m / (b : ℝ) ^ m)
      ≤ Real.exp (14 * (B : ℝ)) *
        Real.exp (-(aval b B t * Real.log ((b : ℝ) / Dval B q))) := by
  have hmB : m ≤ B := by
    have h1 := (mem_filter.mp hm).1
    have := mem_range.mp h1
    omega
  have hmBR : (m : ℝ) ≤ (B : ℝ) := by exact_mod_cast hmB
  have hs3 : (-3 : ℝ) ≤ sval b B t m := (mem_filter.mp hm).2
  set s : ℝ := sval b B t m with hs
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hL : (0 : ℝ) < Real.log b := Real.log_pos (by linarith)
  set Dd : ℝ := Dval B q with hDd
  have hDd1 : 1 ≤ Dd := one_le_Dval B q
  have hDdpos : (0 : ℝ) < Dd := by linarith
  have hDdL : Real.log Dd ≤ Real.log b := Real.log_le_log hDdpos hDb
  -- nonnegativity of a
  have ha : 0 ≤ aval b B t := by
    rw [aval]
    have h1 : (t : ℝ) ≤ (B : ℝ) * b := by exact_mod_cast ht
    have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
    rw [sub_nonneg, div_le_iff₀ hbpos]
    linarith
  have hid : ((m : ℝ) - aval b B t) * Real.log b = s * (B : ℝ) * Real.log 2 := sval_mul hb hB
  have hkey := key_ratio (B := B) (m := m) (a := aval b B t) (s := s) (Dd := Dd)
    (L := Real.log b) hBR hmBR ha hs3 hL hid hDd1 hDdL
  -- bound the base
  set X : ℝ := 25 * (s + 6) ^ 2 + Dd with hX
  have hXpos : (0 : ℝ) < X := by rw [hX]; nlinarith [sq_nonneg (s + 6)]
  have hbase : 2 * (coverK9 b B t q m : ℝ) - 1 ≤ X := by
    rw [hX, hs, hDd]; exact two_coverK9_le hB hs3
  have hbase0 : (0 : ℝ) ≤ 2 * (coverK9 b B t q m : ℝ) - 1 := by
    have := one_le_coverK9 b B t q m
    have : (1 : ℝ) ≤ (coverK9 b B t q m : ℝ) := by exact_mod_cast this
    linarith
  have hpow : (2 * (coverK9 b B t q m : ℝ) - 1) ^ m ≤ X ^ m :=
    pow_le_pow_left₀ hbase0 hbase m
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hbpow : (b : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log b) := by
    rw [Real.exp_nat_mul, Real.exp_log hbpos]
  have hXpow : X ^ m = Real.exp ((m : ℝ) * Real.log X) := by
    rw [Real.exp_nat_mul, Real.exp_log hXpos]
  have hlogdiv : Real.log ((b : ℝ) / Dd) = Real.log b - Real.log Dd :=
    Real.log_div (by linarith) (by linarith)
  calc Real.exp (B : ℝ) * (2 * (coverK9 b B t q m : ℝ) - 1) ^ m * (Real.exp m / (b : ℝ) ^ m)
      ≤ Real.exp (B : ℝ) * X ^ m * (Real.exp m / (b : ℝ) ^ m) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le) ?_
        positivity
    _ = Real.exp ((B : ℝ) + m + ((m : ℝ) * Real.log X - (m : ℝ) * Real.log b)) := by
        rw [hbpow, hXpow, Real.exp_add, Real.exp_add, Real.exp_sub]
        field_simp
    _ ≤ Real.exp (14 * (B : ℝ) + -(aval b B t * ((Real.log b) - Real.log Dd))) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hkey, hmBR, hBR]
    _ = Real.exp (14 * (B : ℝ)) * Real.exp (-(aval b B t * Real.log ((b : ℝ) / Dd))) := by
        rw [hlogdiv, Real.exp_add]

theorem sum_term_bound9 {b B t q : ℕ} (hb : 2 ≤ b) (hB : 1 ≤ B) (ht : t ≤ B * b)
    (hDb : Dval B q ≤ (b : ℝ)) :
    ∑ m ∈ coverS b B t, Real.exp (B : ℝ) * (2 * (coverK9 b B t q m : ℝ) - 1) ^ m *
        (Real.exp m / (b : ℝ) ^ m)
      ≤ Real.exp (15 * (B : ℝ)) *
        Real.exp (-(aval b B t * Real.log ((b : ℝ) / Dval B q))) := by
  have hcard : ((coverS b B t).card : ℝ) ≤ (B : ℝ) + 1 := by
    have h1 : (coverS b B t).card ≤ (range (B + 1)).card := card_le_card (filter_subset _ _)
    rw [card_range] at h1
    have h2 : ((coverS b B t).card : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hexpB : (B : ℝ) + 1 ≤ Real.exp (B : ℝ) := Real.add_one_le_exp _
  calc ∑ m ∈ coverS b B t, Real.exp (B : ℝ) * (2 * (coverK9 b B t q m : ℝ) - 1) ^ m *
        (Real.exp m / (b : ℝ) ^ m)
      ≤ ∑ _m ∈ coverS b B t, Real.exp (14 * (B : ℝ)) *
          Real.exp (-(aval b B t * Real.log ((b : ℝ) / Dval B q))) :=
        sum_le_sum fun m hm => term_bound9 hb hB ht hm hDb
    _ = ((coverS b B t).card : ℝ) * (Real.exp (14 * (B : ℝ)) *
          Real.exp (-(aval b B t * Real.log ((b : ℝ) / Dval B q)))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (B : ℝ) * (Real.exp (14 * (B : ℝ)) *
          Real.exp (-(aval b B t * Real.log ((b : ℝ) / Dval B q)))) := by
        refine mul_le_mul_of_nonneg_right (hcard.trans hexpB) (by positivity)
    _ = Real.exp (15 * (B : ℝ)) *
          Real.exp (-(aval b B t * Real.log ((b : ℝ) / Dval B q))) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-! ### The correlation bound -/

theorem corr9_sq_le_upper {b B t r q : ℕ} (hb : 4 ≤ b) (hB : 1 ≤ B) (ht : t ≤ B * b)
    (hbB : b ≤ B)
    (hell : 4 * (ellOf b : ℝ) * lval b ≤ (b : ℝ)) (hpw : 4 * lval b ≤ (2 : ℝ) ^ b)
    (hln : ((B : ℝ) * b + 2) ≤ Real.exp (2 * B)) (hDb : Dval B q ≤ (b : ℝ))
    {T : PubTree} {enc : Tuple b B → EncProc} {dec : Table b → DecProc (Pos b B)}
    (hleg : Legal9 b B t r q T enc dec) :
    corr9 enc dec ^ 2 ≤ (2 : ℝ) ^ r * (Real.exp (28 * (B : ℝ)) *
      (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B *
      Real.exp (-(aval b B t * Real.log ((b : ℝ) / Dval B q)))) := by
  obtain ⟨𝓕, hex, hcov, hsize⟩ := exists_cover hb hB ht hell hpw hln
  have hsize9 : ∀ m, (2 : ℝ) ^ q * ((𝓕 m).card : ℝ) ≤
      Real.exp ((B : ℝ) * coverK9 b B t q m) := fun m =>
    coverK9_size hB (hsize m) (Nat.cast_nonneg _)
  have hmain := corr9_sq_le_family (b := b) (B := B) (by omega) hB (coverS b B t) 𝓕 hex hcov
    (coverK9 b B t q) (fun m => one_le_coverK9 b B t q m) (B : ℝ) hsize9 hleg
  have hW := expect_weight0_le (b := b) (B := B) (by omega) hbB
  have hW0 : (0 : ℝ) ≤ 𝔼 x, weight0 b B (ellOf b) (nOf b B) x :=
    expect_nonneg fun x _ => (weight0_pos b B _ _ (by omega) x).le
  have hS := sum_term_bound9 (b := b) (B := B) (t := t) (q := q) (by omega) hB ht hDb
  have hSnn : (0 : ℝ) ≤ ∑ m ∈ coverS b B t, Real.exp (B : ℝ) *
      (2 * (coverK9 b B t q m : ℝ) - 1) ^ m * (Real.exp m / (b : ℝ) ^ m) := by
    refine sum_nonneg fun m _ => ?_
    have h1 := one_le_coverK9 b B t q m
    have h2 : (1 : ℝ) ≤ (coverK9 b B t q m : ℝ) := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ 2 * (coverK9 b B t q m : ℝ) - 1 := by linarith
    positivity
  have hrnn : (0 : ℝ) ≤ (2 : ℝ) ^ r := by positivity
  calc corr9 enc dec ^ 2 ≤ _ := hmain
    _ ≤ (Real.exp (13 * (B : ℝ)) * (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B) *
          ((2 : ℝ) ^ r * (Real.exp (15 * (B : ℝ)) *
            Real.exp (-(aval b B t * Real.log ((b : ℝ) / Dval B q))))) := by
        refine mul_le_mul hW (mul_le_mul_of_nonneg_left hS hrnn) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ r * (Real.exp (28 * (B : ℝ)) *
          (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B *
          Real.exp (-(aval b B t * Real.log ((b : ℝ) / Dval B q)))) := by
        rw [show (28 : ℝ) * (B : ℝ) = 13 * (B : ℝ) + 15 * (B : ℝ) by ring, Real.exp_add]
        ring

theorem Cstar9_le_upper {b B t r q : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hb : 4 ≤ b) (hB : 1 ≤ B) (ht : t ≤ B * b) (hbB : b ≤ B)
    (hell : 4 * (ellOf b : ℝ) * lval b ≤ (b : ℝ)) (hpw : 4 * lval b ≤ (2 : ℝ) ^ b)
    (hln : ((B : ℝ) * b + 2) ≤ Real.exp (2 * B)) (hDb : Dval B q ≤ (b : ℝ))
    (hreg : (B : ℝ) * b ≤ C₀ * 2 ^ b) :
    Cstar9 b B t r q ≤ Real.exp (((r : ℝ) * Real.log 2
      - aval b B t * Real.log ((b : ℝ) / Dval B q)) / 2
      + (14 + Real.log (1 + 3 * C₀)) * B) := by
  set E : ℝ := ((r : ℝ) * Real.log 2 - aval b B t * Real.log ((b : ℝ) / Dval B q)) / 2
      + (14 + Real.log (1 + 3 * C₀)) * B with hE
  have hC : 0 < Real.log (1 + 3 * C₀) := Real.log_pos (by linarith)
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  have hpowb : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hfac : (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B
      ≤ Real.exp ((B : ℝ) * Real.log (1 + 3 * C₀)) := by
    have h1 : 1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b ≤ 1 + 3 * C₀ := by
      have hd : 3 * (b : ℝ) * B / (2 : ℝ) ^ b ≤ 3 * C₀ := by
        rw [div_le_iff₀ hpowb]
        nlinarith [hreg]
      linarith
    have h2 : (0 : ℝ) ≤ 1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b := by positivity
    have h3 : (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B ≤ (1 + 3 * C₀) ^ B :=
      pow_le_pow_left₀ h2 h1 B
    have h4 : (1 + 3 * C₀ : ℝ) ^ B = Real.exp (Real.log (1 + 3 * C₀) * (B : ℕ)) := by
      rw [← Real.rpow_natCast (1 + 3 * C₀) B, Real.rpow_def_of_pos (by linarith)]
    rw [h4] at h3
    refine h3.trans (Real.exp_le_exp.mpr ?_)
    ring_nf
    exact le_rfl
  refine Cstar9_le ?_
  rintro c ⟨T, enc, dec, hleg, rfl⟩
  have hc0 : 0 ≤ corr9 enc dec := corr9_nonneg enc dec
  have hsq := corr9_sq_le_upper hb hB ht hbB hell hpw hln hDb hleg
  have hrexp : (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) r, Real.rpow_def_of_pos (by norm_num)]
    ring_nf
  have hbound : corr9 enc dec ^ 2 ≤ Real.exp (2 * E) := by
    have hstep : corr9 enc dec ^ 2 ≤ Real.exp ((r : ℝ) * Real.log 2) *
        (Real.exp (28 * (B : ℝ)) * Real.exp ((B : ℝ) * Real.log (1 + 3 * C₀)) *
          Real.exp (-(aval b B t * Real.log ((b : ℝ) / Dval B q)))) := by
      refine hsq.trans ?_
      rw [hrexp]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le
    refine hstep.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hE]
    nlinarith [hC, hBnn]
  have hepos : (0 : ℝ) < Real.exp E := Real.exp_pos _
  have hsq2 : Real.exp (2 * E) = Real.exp E ^ 2 := by
    rw [show (2 : ℝ) * E = E + E by ring, Real.exp_add]; ring
  rw [hsq2] at hbound
  nlinarith [hbound, hc0, hepos]

end

end ReadPrice

end SelectiveLookup
