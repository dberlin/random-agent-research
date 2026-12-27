import Mathlib
import Numeric
import HeadlineLocal
import OutputGate.Algebra
import OutputGate.Engine

/-!
# The wire bound for output gates with a polynomial test or an accepting set

`headline_outP`: Theorem 2 (fixed `d`) for circuits whose output gate tests `p(top residue) ≠ 0`
for a polynomial `p` over `ZMod m` of degree at most `Δ`; the constant depends on `m, d, Δ`, the
exponent `alpha` of the logarithm is that of Theorem 2.  The height is chosen with
`n ^ (27 Δ + 16) ≤ 2 ^ pell H < n ^ (3 (27 Δ + 16))` in place of `n ^ 32 ≤ 2 ^ pell H < n ^ 96`.

`headline_outSet`: the same bound for an output gate accepting a set `A` of residues, when some
polynomial of degree at most `Δ` is nonzero exactly on `A` or exactly off `A`.
-/

namespace DepthThree

open Finset Polynomial

/-! ### Numerics -/

/-- The exponent in the choice of the height. -/
def outExp (Δ : ℕ) : ℕ := 27 * Δ + 16

/-- The height: `n ^ E ≤ 2 ^ pell h < n ^ (3 E)`. -/
theorem exists_heightE (n E : ℕ) (hn : 2 ≤ n) (hE : 1 ≤ E) :
    ∃ h, n ^ E ≤ 2 ^ pell h ∧ 2 ^ pell h < n ^ (3 * E) := by
  classical
  have hex : ∃ h, n ^ E ≤ 2 ^ pell h := by
    refine ⟨E * n, ?_⟩
    calc n ^ E ≤ (2 ^ n) ^ E := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le E
      _ = 2 ^ (E * n) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ pell (E * n) := Nat.pow_le_pow_right (by norm_num) (lt_pell _).le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hh : Nat.find hex with _ | h'
  · have h3 : pell 0 = 1 := rfl
    rw [h3]
    calc 2 ^ 1 < 2 ^ (3 * E) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ ≤ n ^ (3 * E) := Nat.pow_le_pow_left hn _
  · have hmin : ¬ n ^ E ≤ 2 ^ pell h' := Nat.find_min hex (by omega)
    push Not at hmin
    calc 2 ^ pell (h' + 1) ≤ 2 ^ (pell h' * 3) :=
          Nat.pow_le_pow_right (by norm_num) (by have := pell_succ_le h'; omega)
      _ = (2 ^ pell h') ^ 3 := by rw [pow_mul]
      _ < (n ^ E) ^ 3 := Nat.pow_lt_pow_left hmin (by norm_num)
      _ = n ^ (3 * E) := by rw [← pow_mul, mul_comm]

theorem eventually_log_sqE (K e : ℕ) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, (K : ℝ) * ((e : ℝ) * Real.logb 2 n) ^ 2 + 2 ≤ (n : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := eventually_log_sq' (K * e ^ 2)
  refine ⟨n₁, fun n hn => ?_⟩
  have h := hn₁ n hn
  have h1 : (K : ℝ) * ((e : ℝ) * Real.logb 2 n) ^ 2 ≤
      ((K * e ^ 2 : ℕ) : ℝ) * (96 * Real.logb 2 n) ^ 2 := by
    push_cast
    have h0 : (0:ℝ) ≤ (K : ℝ) * (e : ℝ) ^ 2 * (Real.logb 2 n) ^ 2 := by positivity
    nlinarith
  linarith

open Real in
/-- `real_bound` of `Numeric.lean` with `96` replaced by `e`. -/
theorem real_boundE (α : ℝ) (hα : α = 1 + 2 * logb (1 + √2) 2) (n h q' W ℓ e : ℕ) (hn2 : 2 ≤ n)
    (he : 1 ≤ e) (hup : 2 ^ pell h < n ^ e) (hnq : n ≤ 64 * (pell h * 2 ^ h * q'))
    (hW : q' ^ 2 * pell h < ℓ * W) (hℓ : 1 ≤ ℓ) :
    1 / (16384 * (e:ℝ) ^ α * ℓ) * (n:ℝ) ^ 2 / (logb 2 n) ^ α ≤ W := by
  have he0 : (0:ℝ) < e := by exact_mod_cast he
  have hk0 : (0:ℝ) < pell h := by exact_mod_cast pell_pos h
  have hL : (pell h : ℝ) < e * logb 2 n := lt_log_of_pow_lt n (pell h) e hn2 hup
  have hLpos : 0 < logb 2 n := by
    by_contra hcon
    push Not at hcon
    have : (e:ℝ) * logb 2 n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he0.le hcon
    linarith
  have hl1 : (1:ℝ) < 1 + √2 := by linarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
  have hβ : 0 < logb (1 + √2) 2 := Real.logb_pos hl1 (by norm_num)
  have hα0 : 0 ≤ α := by rw [hα]; linarith
  have hnat : n ^ 2 ≤ 4096 * (pell h * 4 ^ h) * (ℓ * W) := by
    calc n ^ 2 ≤ (64 * (pell h * 2 ^ h * q')) ^ 2 := Nat.pow_le_pow_left hnq 2
      _ = 4096 * (pell h * 4 ^ h) * (q' ^ 2 * pell h) := by
          rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hW.le
  have hreal : (n:ℝ) ^ 2 ≤ 4096 * ((pell h : ℝ) * 4 ^ h) * ((ℓ : ℝ) * W) := by
    exact_mod_cast hnat
  have h4 : (pell h : ℝ) * 4 ^ h ≤ 4 * (e:ℝ) ^ α * (logb 2 n) ^ α := by
    have a1 := four_pow_le h
    have a2 : (pell h : ℝ) * (pell h : ℝ) ^ (2 * logb (1 + √2) 2) = (pell h : ℝ) ^ α := by
      rw [hα, Real.rpow_add hk0, Real.rpow_one]
    have a3 : (pell h : ℝ) ^ α ≤ (e * logb 2 n) ^ α := Real.rpow_le_rpow hk0.le hL.le hα0
    have a4 : (e * logb 2 n) ^ α = (e:ℝ) ^ α * (logb 2 n) ^ α :=
      Real.mul_rpow he0.le hLpos.le
    calc (pell h : ℝ) * 4 ^ h ≤ pell h * (4 * (pell h : ℝ) ^ (2 * logb (1 + √2) 2)) :=
          mul_le_mul_of_nonneg_left a1 hk0.le
      _ = 4 * (pell h : ℝ) ^ α := by rw [← a2]; ring
      _ ≤ 4 * ((e:ℝ) ^ α * (logb 2 n) ^ α) := by rw [← a4]; linarith
      _ = _ := by ring
  have hD : 0 < (logb 2 n) ^ α := Real.rpow_pos_of_pos hLpos α
  have h96 : 0 < (e:ℝ) ^ α := Real.rpow_pos_of_pos he0 α
  have hℓ' : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hW0 : (0:ℝ) ≤ W := Nat.cast_nonneg _
  rw [div_le_iff₀ hD, one_div, inv_mul_le_iff₀ (by positivity)]
  calc (n:ℝ) ^ 2 ≤ 4096 * ((pell h : ℝ) * 4 ^ h) * ((ℓ : ℝ) * W) := hreal
    _ ≤ 4096 * (4 * (e:ℝ) ^ α * (logb 2 n) ^ α) * ((ℓ : ℝ) * W) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num))
          (by positivity)
    _ = _ := by ring

/-! ### The natural-number form -/

/-- The natural-number form of the bound for input wires reading `d` letters and an output gate
with a polynomial test of degree at most `Δ`. -/
theorem wires_lower_localP {m n : ℕ} (hm : 2 ≤ m) {G : Type} [Group G] {C : Set G}
    (hC : GoodClass G C) (hS : SplitTwo G C) (H d q' Δ : ℕ) (hd : 1 ≤ d) (hmn : m ≤ n)
    (hlow : n ^ (27 * Δ + 16) ≤ 2 ^ pell H) (hkn : pell H ≤ n) (hq : 8 ≤ q') (hqn : q' ≤ n)
    (hc₀ : 4 ^ d * (2 * (pell d * 2 ^ d)) ≤ q')
    (hn : 1 + pell H * 2 ^ H * (2 + 32 * q') ≤ n)
    (f : G → Bool) (hf : ∃ g g', f g ≠ f g') (Γ : GCircuit m (Fin n → G)) (hloc : Γ.Local d)
    (pol : (ZMod m)[X]) (hpol : pol.natDegree ≤ Δ)
    (hΓ : ∀ w, Γ.outP pol w = f (List.ofFn w).prod) :
    q' ^ 2 * pell H < localConst m d * Γ.wires := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = 2 * (pell d * 2 ^ d) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = 4 ^ d := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = Nat.clog 2 m := ⟨_, rfl⟩
  have hcon' : D * (ℓ * (d + 1) + d) * d * Q * Γ.wires ≤ q' ^ 2 * pell H := by
    rw [hQdef, hDdef, hℓdef]; exact hcon
  have hc₀' : D * Q ≤ q' := by rw [hQdef, hDdef]; exact hc₀
  have hQ2 : 2 ≤ Q := by
    rw [hQdef]
    have := Nat.mul_pos (pell_pos d) (Nat.two_pow_pos d)
    omega
  have hD1 : 1 ≤ D := by rw [hDdef]; exact Nat.one_le_pow _ _ (by norm_num)
  have hDsq : 2 ^ d * 2 ^ d = D := by
    rw [hDdef, show (4:ℕ) = 2 * 2 by norm_num, mul_pow]
  obtain ⟨q, hqdef⟩ : ∃ q, q = 8 * q' / Q := ⟨_, rfl⟩
  have hqQ : q * Q ≤ 8 * q' := by rw [hqdef]; exact Nat.div_mul_le_self _ _
  have hqQ' : 8 * q' < q * Q + Q := by
    rw [hqdef]
    have h1 := Nat.div_add_mod (8 * q') Q
    have h2 := Nat.mod_lt (8 * q') (by omega : 0 < Q)
    have e : 8 * q' / Q * Q = Q * (8 * q' / Q) := Nat.mul_comm _ _
    omega
  have hQ4 : Q ≤ 4 * q' := by
    have : Q ≤ D * Q := Nat.le_mul_of_pos_left _ hD1
    omega
  have h4q : 4 * q' ≤ q * Q := by omega
  have h8D : 8 * D ≤ q := by
    rw [hqdef, Nat.le_div_iff_mul_le (by omega : 0 < Q)]
    calc 8 * D * Q = 8 * (D * Q) := by ring
      _ ≤ 8 * q' := Nat.mul_le_mul_left _ hc₀'
  have hlen : 1 + pell H * 2 ^ H * (2 + 2 * (8 * q') + 2 * (q * (2 * (pell d * 2 ^ d)))) ≤ n := by
    rw [← hQdef]
    have h1 : 2 + 2 * (8 * q') + 2 * (q * Q) ≤ 2 + 32 * q' := by omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) 1).trans hn
  have hnum : ∀ L, 8 * q' * L ≤ d * Γ.nIW →
      2 ^ d * (2 ^ d - 1) * (Nat.clog 2 m * ((d + 1) * L) + pell H) + d * L ≤
        (pell H / 4 + 1) * q := by
    intro L hL
    rw [← hℓdef]
    obtain ⟨k, hkdef⟩ : ∃ k, k = pell H := ⟨_, rfl⟩
    rw [← hkdef] at hcon' ⊢
    have hIW : Γ.nIW ≤ Γ.wires := by unfold GCircuit.wires; omega
    have hL' : 8 * q' * L ≤ d * Γ.wires := hL.trans (Nat.mul_le_mul_left _ hIW)
    obtain ⟨B, hBdef⟩ : ∃ B, B = D * (ℓ * (d + 1) + d) := ⟨_, rfl⟩
    rw [← hBdef] at hcon'
    have hA : 2 ^ d * (2 ^ d - 1) * (ℓ * ((d + 1) * L) + k) + d * L ≤ B * L + D * k := by
      have h1 : 2 ^ d * (2 ^ d - 1) ≤ D := by
        rw [← hDsq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h2 : d * L ≤ D * (d * L) := Nat.le_mul_of_pos_left _ hD1
      calc 2 ^ d * (2 ^ d - 1) * (ℓ * ((d + 1) * L) + k) + d * L
          ≤ D * (ℓ * ((d + 1) * L) + k) + D * (d * L) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2
        _ = B * L + D * k := by rw [hBdef]; ring
    have hB1 : B * d * Γ.wires * Q ≤ q' * q * k * Q := by
      calc B * d * Γ.wires * Q = B * d * Q * Γ.wires := by ring
        _ ≤ q' ^ 2 * k := hcon'
        _ ≤ q' * (4 * q') * k := by
            have e : q' * (4 * q') * k = 4 * (q' ^ 2 * k) := by ring
            rw [e]; omega
        _ ≤ q' * (q * Q) * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4q)
        _ = _ := by ring
    have hB2 : B * d * Γ.wires ≤ q' * q * k := Nat.le_of_mul_le_mul_right hB1 (by omega)
    have hB3 : 8 * (B * L) * q' ≤ q * k * q' := by
      calc 8 * (B * L) * q' = B * (8 * q' * L) := by ring
        _ ≤ B * (d * Γ.wires) := Nat.mul_le_mul_left _ hL'
        _ = B * d * Γ.wires := by ring
        _ ≤ q' * q * k := hB2
        _ = _ := by ring
    have hB4 : 8 * (B * L) ≤ q * k := Nat.le_of_mul_le_mul_right hB3 (by omega)
    have hC8 : 8 * (D * k) ≤ q * k := by
      calc 8 * (D * k) = 8 * D * k := by ring
        _ ≤ q * k := Nat.mul_le_mul_right _ h8D
    have hDk : q * k ≤ 4 * ((k / 4 + 1) * q) := by
      calc q * k ≤ q * (4 * (k / 4 + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    exact hA.trans (by omega)
  have hcore := core_localP hm hC hS H d d (8 * q') q (pell H / 4) hd (lt_pell d) (by omega) hlen
    f hf Γ hloc pol hpol hΓ hnum
  have hℓm : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hn2 : 2 ≤ n := hm.trans hmn
  refine no_small (pell H) _ _ (n ^ (5 * Δ + 3)) hcore (smallSets_pos _ _) (smallSets_bound _)
    ?_ ?_
  · have hMW : Γ.nMW ≤ Γ.wires := by unfold GCircuit.wires; omega
    have h1 : m * Γ.nMW ≤ m * (q' ^ 2 * pell H) := by
      calc m * Γ.nMW ≤ m * Γ.wires := Nat.mul_le_mul_left _ hMW
        _ ≤ m * (localConst m d * Γ.wires) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (localConst_pos hm hd))
        _ ≤ _ := Nat.mul_le_mul_left _ hcon
    have h2 : m * (q' ^ 2 * pell H) ≤ n * (n ^ 2 * n) :=
      Nat.mul_le_mul hmn (Nat.mul_le_mul (Nat.pow_le_pow_left hqn 2) hkn)
    have a2 : 2 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn2 4
    have a3 : 2 * n ^ 4 ≤ n * n ^ 4 := Nat.mul_le_mul_right _ hn2
    have h3 : m * Γ.nMW + 3 ≤ n ^ 5 := by
      have e1 : n * (n ^ 2 * n) = n ^ 4 := by ring
      have e2 : n ^ 5 = n * n ^ 4 := by ring
      have := h1.trans h2
      omega
    have h4 : (m * Γ.nMW + 3) ^ Δ ≤ n ^ (5 * Δ) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left h3 Δ
    have hpos : 0 < n ^ (5 * Δ) := Nat.pow_pos (by omega)
    have h5 : 2 * (Nat.clog 2 m * (m * Γ.nMW + 3) ^ Δ) ≤ n * (n * n ^ (5 * Δ)) :=
      Nat.mul_le_mul hn2 (Nat.mul_le_mul (hℓm.trans hmn) h4)
    have h6 : n * (n * n ^ (5 * Δ)) < n ^ (5 * Δ + 3) := by
      have e : n ^ (5 * Δ + 3) = n * (n * (n * n ^ (5 * Δ))) := by ring
      have hp2 : 0 < n * (n * n ^ (5 * Δ)) := by positivity
      have : 2 * (n * (n * n ^ (5 * Δ))) ≤ n * (n * (n * n ^ (5 * Δ))) :=
        Nat.mul_le_mul_right _ hn2
      omega
    exact lt_of_le_of_lt h5 h6
  · calc (n ^ (5 * Δ + 3)) ^ 16 = n ^ (80 * Δ + 48) := by rw [← pow_mul]; ring_nf
      _ ≤ n ^ (3 * (27 * Δ + 16)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (n ^ (27 * Δ + 16)) ^ 3 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ pell H) ^ 3 := Nat.pow_le_pow_left hlow 3
      _ = 8 ^ pell H := by rw [pow_right_comm]; norm_num

/-! ### The headline -/

/-- **Theorem 2 for an output gate with a polynomial test (Section 7, "The output gate").**
For a fixed modulus `m ≥ 2`, a fixed `d ≥ 1` and a fixed degree `Δ` there are `c > 0` and `n₀`
such that for all `n ≥ n₀`, every circuit of depth at most three over `ZMod m` whose input wires
each read at most `d` letters, whose output is `pol(top residue) ≠ 0` (optionally negated) for a
polynomial `pol` over `ZMod m` of degree at most `Δ`, and which computes a nonconstant predicate
of the ordered product of `n` letters of `A₅`, has at least `c · n² / (log₂ n) ^ α` wires, with
the exponent `α = alpha` of Theorem 2.  The constant is
`c = 1 / (16384 · (3 (27 Δ + 16)) ^ α · localConst m d)`. -/
theorem headline_outP (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) (Δ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : alternatingGroup (Fin 5) → Bool,
      (∃ g g', f g ≠ f g') → ∀ pol : (ZMod m)[X], pol.natDegree ≤ Δ →
      ∀ Γ : GCircuit m (Fin n → alternatingGroup (Fin 5)), Γ.Local d →
        (∀ w, Γ.outP pol w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  have hℓ' : 1 ≤ localConst m d := localConst_pos hm hd
  have hℓ'r : (0:ℝ) < (localConst m d : ℕ) := by exact_mod_cast hℓ'
  obtain ⟨e, hedef⟩ : ∃ e : ℕ, e = 3 * (27 * Δ + 16) := ⟨_, rfl⟩
  have he1 : 1 ≤ e := by omega
  have he0 : (0:ℝ) < (e : ℝ) := by exact_mod_cast he1
  have h96 : 0 < (e:ℝ) ^ alpha := Real.rpow_pos_of_pos he0 alpha
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀, c₀ = 4 ^ d * (2 * (pell d * 2 ^ d)) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ := eventually_log_sqE (32 * (c₀ + 8) + 2) e
  refine ⟨1 / (16384 * (e:ℝ) ^ alpha * (localConst m d : ℕ)), by positivity, max n₁ m, ?_⟩
  intro n hn f hf pol hpol Γ hloc hΓ
  have hmn : m ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hm.trans hmn
  obtain ⟨H, hlow, hup⟩ := exists_heightE n (27 * Δ + 16) hn2 (by omega)
  rw [← hedef] at hup
  have hk : (pell H : ℝ) < e * Real.logb 2 n := lt_log_of_pow_lt n (pell H) e hn2 hup
  have hk0 : (0:ℝ) < pell H := by exact_mod_cast pell_pos H
  have hE := hn₁ n ((le_max_left _ _).trans hn)
  have hkn : (32 * (c₀ + 8) + 2) * pell H ^ 2 + 2 ≤ n := by
    have h1 : (pell H : ℝ) ^ 2 ≤ (e * Real.logb 2 n) ^ 2 := pow_le_pow_left₀ hk0.le hk.le 2
    have h2 : ((32 * (c₀ + 8) + 2 : ℕ) : ℝ) * (pell H : ℝ) ^ 2 + 2 ≤ n := by
      have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (32 * (c₀ + 8) + 2))
      linarith
    exact_mod_cast h2
  have hP : pell H * 2 ^ H ≤ pell H ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (two_pow_le_pell H)
  have hPpos : 0 < pell H * 2 ^ H := Nat.mul_pos (pell_pos H) (by positivity)
  have hk1 : pell H ≤ pell H ^ 2 := Nat.le_self_pow (by norm_num) _
  have hK1 : pell H ^ 2 ≤ (32 * (c₀ + 8) + 2) * pell H ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hq_hyp : 32 * (pell H * 2 ^ H) * (c₀ + 8) + 2 * (pell H * 2 ^ H) + 1 ≤ n := by
    calc 32 * (pell H * 2 ^ H) * (c₀ + 8) + 2 * (pell H * 2 ^ H) + 1
        = (32 * (c₀ + 8) + 2) * (pell H * 2 ^ H) + 1 := by ring
      _ ≤ (32 * (c₀ + 8) + 2) * pell H ^ 2 + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hP) 1
      _ ≤ n := by omega
  obtain ⟨q', hq, hc₀q, hnq', hnq, hqn⟩ := exists_q' n (pell H * 2 ^ H) c₀ hPpos hq_hyp
  have hW := wires_lower_localP hm goodClass_A5 splitTwo_A5 H d q' Δ hd hmn hlow (by omega) hq hqn
    (by rw [← hc₀def]; exact hc₀q) hnq' f hf Γ hloc pol hpol hΓ
  exact real_boundE alpha rfl n H q' Γ.wires (localConst m d) e hn2 he1 hup hnq hW hℓ'

/-- **The accepting-set corollary.**  The bound of `headline_outP` for a circuit whose output gate
accepts a set `A ⊆ ZMod m` (`GCircuit.outSet`), whenever some polynomial of degree at most `Δ`
over `ZMod m` is nonzero exactly on `A`, or exactly on the complement of `A`. -/
theorem headline_outSet (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) (Δ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : alternatingGroup (Fin 5) → Bool,
      (∃ g g', f g ≠ f g') → ∀ (A : Set (ZMod m)) [DecidablePred (· ∈ A)],
      (∃ pol : (ZMod m)[X], pol.natDegree ≤ Δ ∧
        ((∀ r, pol.eval r ≠ 0 ↔ r ∈ A) ∨ (∀ r, pol.eval r ≠ 0 ↔ r ∉ A))) →
      ∀ Γ : GCircuit m (Fin n → alternatingGroup (Fin 5)), Γ.Local d →
        (∀ w, Γ.outSet A w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := headline_outP m hm d hd Δ
  refine ⟨c, hc, n₀, ?_⟩
  intro n hn f hf A _ hA Γ hloc hΓ
  obtain ⟨pol, hpol, hA | hA⟩ := hA
  · exact h n hn f hf pol hpol (Γ.setNeg false) (Γ.setNeg_local hloc false)
      (fun w => by rw [← Γ.outSet_eq_outP A pol hA, hΓ])
  · exact h n hn f hf pol hpol (Γ.setNeg true) (Γ.setNeg_local hloc true)
      (fun w => by rw [← Γ.outSet_eq_outP_compl A pol hA, hΓ])

/-- The negated accepting-set output is covered as well (replace `f` by its negation). -/
theorem headline_outSet_not (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) (Δ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : alternatingGroup (Fin 5) → Bool,
      (∃ g g', f g ≠ f g') → ∀ (A : Set (ZMod m)) [DecidablePred (· ∈ A)],
      (∃ pol : (ZMod m)[X], pol.natDegree ≤ Δ ∧
        ((∀ r, pol.eval r ≠ 0 ↔ r ∈ A) ∨ (∀ r, pol.eval r ≠ 0 ↔ r ∉ A))) →
      ∀ Γ : GCircuit m (Fin n → alternatingGroup (Fin 5)), Γ.Local d →
        (∀ w, (!Γ.outSet A w) = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := headline_outSet m hm d hd Δ
  refine ⟨c, hc, n₀, ?_⟩
  intro n hn f hf A _ hA Γ hloc hΓ
  obtain ⟨g, g', hgg⟩ := hf
  refine h n hn (fun g => !f g) ⟨g, g', fun h' => hgg (Bool.not_inj h')⟩ A hA Γ hloc
    (fun w => by rw [← hΓ, Bool.not_not])

end DepthThree
