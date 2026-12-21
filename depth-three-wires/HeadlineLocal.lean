import Mathlib
import Words
import Rectangle
import Numeric
import Headline
import Local
import Kinds
import Restrict
import WordsLocal

/-!
# Nearly quadratic wire bound for input wires reading `d` letters

`headline_local`: for a fixed modulus `m ≥ 2` and a fixed `d ≥ 1`, every circuit of depth at most
three over `ZMod m` whose input wires carry arbitrary functions of at most `d` letters and which
computes a nonconstant predicate of the product of `n` letters of `A₅` has at least
`c · n² / (log₂ n) ^ α` wires.  `headline_hom` transfers the bound to every group receiving a
homomorphism from `A₅`.
-/

namespace DepthThree

open Finset

/-! ### Cells -/

section Cells

variable {G : Type} {h k q : ℕ} [One G]

theorem LCell.eval_of_const {c : LCell G h k q} (hc : c.cls = PKind.const) (r : ℕ)
    (x : Fin k → Bool) (y : Fin h → Fin k → Fin q → Bool) (x' : Fin k → Bool)
    (y' : Fin h → Fin k → Fin q → Bool) : c.eval r x y = c.eval r x' y' := by
  cases c with
  | const g => rfl
  | row i u τ => simp [LCell.cls] at hc
  | bit l i j u => simp [LCell.cls] at hc

theorem LCell.eval_of_row {c : LCell G h k q} {τ : ℕ} (hc : c.cls = PKind.row τ) (r : ℕ)
    (x : Fin k → Bool) (y y' : Fin h → Fin k → Fin q → Bool) : c.eval r x y = c.eval r x y' := by
  cases c with
  | const g => rfl
  | row i u τ' => rfl
  | bit l i j u => simp [LCell.cls] at hc

theorem LCell.eval_of_row_ne {c : LCell G h k q} {τ : ℕ} (hc : c.cls = PKind.row τ) (r : ℕ)
    (hτ : τ ≠ r) (x : Fin k → Bool) (y : Fin h → Fin k → Fin q → Bool) (x' : Fin k → Bool)
    (y' : Fin h → Fin k → Fin q → Bool) : c.eval r x y = c.eval r x' y' := by
  cases c with
  | const g => rfl
  | row i u τ' =>
    simp only [LCell.cls, PKind.row.injEq] at hc
    subst hc
    simp [LCell.eval, hτ]
  | bit l i j u => simp [LCell.cls] at hc

theorem LCell.eval_of_bit {c : LCell G h k q} {l : Fin h} {i : Fin k} {j : Fin q}
    (hc : c.cls = PKind.bit l i j) (r : ℕ) (x : Fin k → Bool)
    (y : Fin h → Fin k → Fin q → Bool) (x' : Fin k → Bool) (y' : Fin h → Fin k → Fin q → Bool)
    (hy : y l i j = y' l i j) : c.eval r x y = c.eval r x' y' := by
  cases c with
  | const g => rfl
  | row i' u τ' => simp [LCell.cls] at hc
  | bit l' i' j' u =>
    simp only [LCell.cls, PKind.bit.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    simp [LCell.eval, hy]

end Cells

/-! ### The finite core -/

/-- Finite core for circuits whose input wires read at most `d` letters. -/
theorem core_local {m n : ℕ} (hm : 2 ≤ m) {G : Type} [Group G] {C : Set G} (hC : GoodClass G C)
    (hS : SplitTwo G C) (H d lv ρ q a : ℕ) (hd : 1 ≤ d) (hlv : d + 1 ≤ pell lv) (hρ : 0 < ρ)
    (hn : 1 + pell H * 2 ^ H * (2 + 2 * ρ + 2 * (q * (2 * (pell lv * 2 ^ lv)))) ≤ n)
    (f : G → Bool) (hf : ∃ g g', f g ≠ f g') (Γ : GCircuit m (Fin n → G)) (hloc : Γ.Local d)
    (hΓ : ∀ w, Γ.out w = f (List.ofFn w).prod)
    (hnum : ∀ L, ρ * L ≤ d * Γ.nIW →
      2 ^ d * (2 ^ d - 1) * (Nat.clog 2 m * ((d + 1) * L) + pell H) + d * L ≤ (a + 1) * q) :
    2 ^ pell H ≤ (smallSets (pell H) a + 1) * (Nat.clog 2 m * (m * Γ.nMW + 2)) := by
  classical
  obtain ⟨g, c, hc, hg, hgc⟩ := exists_separating hC f hf Γ.negate
  obtain ⟨cell, hcell⟩ := exists_skeleton hC hS H (d + 1) lv ρ q n (by omega) hlv hn g c hc
  refine local_core hm Γ hd hρ hloc (fun p => (cell p).cls)
    (fun r x y p => (cell p).eval r x y) ?_ ?_ ?_ ?_ ?_ hnum
  · intro p hp r x y x' y'
    exact LCell.eval_of_const hp r x y x' y'
  · intro p τ hp r x y y'
    exact LCell.eval_of_row hp r x y y'
  · intro p τ hp r hτ x y x' y'
    exact LCell.eval_of_row_ne hp r hτ x y x' y'
  · intro p l i j hp r x y x' y' hy
    exact LCell.eval_of_bit hp r x y x' y' hy
  · intro r hr x y
    show Γ.topRes (fun p => (cell p).eval r x y) ≠ 0 ↔ _
    have hout := hΓ (fun p => (cell p).eval r x y)
    rw [hcell r hr x y] at hout
    unfold GCircuit.out at hout
    by_cases hxy : x = glabel (fun _ _ => true) y
    · rw [ite_eq_left hxy, hgc] at hout
      exact ⟨fun _ => hxy, fun _ => xor_decide_eq_not hout⟩
    · rw [ite_eq_right hxy, mul_one, hg] at hout
      exact ⟨fun h => absurd h (xor_decide_eq_self hout), fun h => absurd h hxy⟩

/-! ### Arithmetic -/

/-- The constant `ℓ'(m, d)` of the bound for input wires reading `d` letters. -/
def localConst (m d : ℕ) : ℕ :=
  4 ^ d * (Nat.clog 2 m * (d + 1) + d) * d * (2 * (pell d * 2 ^ d))

theorem clog_le_localConst (m d : ℕ) (hd : 1 ≤ d) : Nat.clog 2 m ≤ localConst m d := by
  unfold localConst
  have hQ : 0 < 2 * (pell d * 2 ^ d) := by
    have := Nat.mul_pos (pell_pos d) (Nat.two_pow_pos d)
    omega
  have hD : 0 < 4 ^ d := by positivity
  calc Nat.clog 2 m ≤ Nat.clog 2 m * (d + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ Nat.clog 2 m * (d + 1) + d := Nat.le_add_right _ _
    _ ≤ 4 ^ d * (Nat.clog 2 m * (d + 1) + d) := Nat.le_mul_of_pos_left _ hD
    _ ≤ 4 ^ d * (Nat.clog 2 m * (d + 1) + d) * d := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ hQ

theorem localConst_pos {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) : 1 ≤ localConst m d := by
  have h1 : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) hm
  exact h1.trans (clog_le_localConst m d hd)

theorem exists_q' (n P c₀ : ℕ) (hP : 0 < P) (hn : 32 * P * (c₀ + 8) + 2 * P + 1 ≤ n) :
    ∃ q', 8 ≤ q' ∧ c₀ ≤ q' ∧ 1 + P * (2 + 32 * q') ≤ n ∧ n ≤ 64 * (P * q') ∧ q' ≤ n := by
  have hP32 : 0 < 32 * P := by omega
  obtain ⟨q', hq'⟩ : ∃ q', q' = (n - 1 - 2 * P) / (32 * P) := ⟨_, rfl⟩
  refine ⟨q', ?_⟩
  have ha : 32 * P * q' ≤ n - 1 - 2 * P := by rw [hq']; exact Nat.mul_div_le _ _
  have hb : n - 1 - 2 * P < 32 * P * (q' + 1) := by rw [hq']; exact Nat.lt_mul_div_succ _ hP32
  have ha' : 32 * (P * q') ≤ n - 1 - 2 * P := by
    calc 32 * (P * q') = 32 * P * q' := by ring
      _ ≤ _ := ha
  have hb' : n - 1 - 2 * P < 32 * (P * q') + 32 * P := by
    calc n - 1 - 2 * P < 32 * P * (q' + 1) := hb
      _ = _ := by ring
  have hc : c₀ + 8 ≤ q' := by
    rw [hq', Nat.le_div_iff_mul_le hP32]
    have e : (c₀ + 8) * (32 * P) = 32 * P * (c₀ + 8) := by ring
    omega
  have h8P : 8 * P ≤ P * q' := by
    calc 8 * P = P * 8 := by ring
      _ ≤ P * q' := Nat.mul_le_mul_left _ (by omega)
  have hqP : q' ≤ P * q' := Nat.le_mul_of_pos_left _ hP
  have he : P * (2 + 32 * q') = 2 * P + 32 * (P * q') := by ring
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · rw [he]; omega
  · omega
  · omega

theorem eventually_log_sq' (K : ℕ) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, (K : ℝ) * (96 * Real.logb 2 n) ^ 2 + 2 ≤ (n : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : (0:ℝ) < (K : ℝ) + 1 := by positivity
  have hε : 0 < Real.log 2 ^ 2 / (2 * ((K : ℝ) + 1) * 96 ^ 2) := by positivity
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).def hε
  have h' : ∀ᶠ x : ℝ in Filter.atTop, (K : ℝ) * (96 * Real.logb 2 x) ^ 2 + 2 ≤ x := by
    filter_upwards [h, Filter.eventually_ge_atTop (4:ℝ)] with x hx hx4
    have hx0 : 0 ≤ x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg hx0, abs_of_nonneg (by positivity)]
      at hx
    have h3 : (Real.log x / Real.log 2) ^ 2 ≤ x / (2 * ((K : ℝ) + 1) * 96 ^ 2) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc Real.log x ^ 2 ≤ Real.log 2 ^ 2 / (2 * ((K : ℝ) + 1) * 96 ^ 2) * x := hx
        _ = _ := by ring
    have h4 : (K : ℝ) * (96 * Real.logb 2 x) ^ 2 =
        (K : ℝ) * 96 ^ 2 * (Real.log x / Real.log 2) ^ 2 := by
      rw [← Real.log_div_log]; ring
    rw [h4]
    have hsq : 0 ≤ (Real.log x / Real.log 2) ^ 2 := by positivity
    have h5 : (K : ℝ) * 96 ^ 2 * (Real.log x / Real.log 2) ^ 2 ≤ x / 2 := by
      calc (K : ℝ) * 96 ^ 2 * (Real.log x / Real.log 2) ^ 2
          ≤ ((K : ℝ) + 1) * 96 ^ 2 * (Real.log x / Real.log 2) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) hsq
        _ ≤ ((K : ℝ) + 1) * 96 ^ 2 * (x / (2 * ((K : ℝ) + 1) * 96 ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = x / 2 := by
            have := hK.ne'
            field_simp
    linarith
  have h'' := tendsto_natCast_atTop_atTop.eventually h'
  exact Filter.eventually_atTop.1 h''

/-- The natural-number form of the bound for input wires reading `d` letters. -/
theorem wires_lower_local {m n : ℕ} (hm : 2 ≤ m) {G : Type} [Group G] {C : Set G}
    (hC : GoodClass G C) (hS : SplitTwo G C) (H d q' : ℕ) (hd : 1 ≤ d) (hmn : m ≤ n)
    (hlow : n ^ 32 ≤ 2 ^ pell H) (hkn : pell H ≤ n) (hq : 8 ≤ q') (hqn : q' ≤ n)
    (hc₀ : 4 ^ d * (2 * (pell d * 2 ^ d)) ≤ q')
    (hn : 1 + pell H * 2 ^ H * (2 + 32 * q') ≤ n)
    (f : G → Bool) (hf : ∃ g g', f g ≠ f g') (Γ : GCircuit m (Fin n → G)) (hloc : Γ.Local d)
    (hΓ : ∀ w, Γ.out w = f (List.ofFn w).prod) :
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
  have hcore := core_local hm hC hS H d d (8 * q') q (pell H / 4) hd (lt_pell d) (by omega) hlen
    f hf Γ hloc hΓ hnum
  have hℓm : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hn2 : 2 ≤ n := hm.trans hmn
  refine no_small (pell H) _ _ (n ^ 6) hcore (smallSets_pos _ _) (smallSets_bound _) ?_ ?_
  · have hMW : Γ.nMW ≤ Γ.wires := by unfold GCircuit.wires; omega
    have h1 : Nat.clog 2 m * (m * Γ.nMW) ≤ m * (q' ^ 2 * pell H) := by
      calc Nat.clog 2 m * (m * Γ.nMW) = m * (Nat.clog 2 m * Γ.nMW) := by ring
        _ ≤ m * (Nat.clog 2 m * Γ.wires) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hMW)
        _ ≤ m * (localConst m d * Γ.wires) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (clog_le_localConst m d hd))
        _ ≤ _ := Nat.mul_le_mul_left _ hcon
    have h2 : m * (q' ^ 2 * pell H) ≤ n * (n ^ 2 * n) :=
      Nat.mul_le_mul hmn (Nat.mul_le_mul (Nat.pow_le_pow_left hqn 2) hkn)
    have h3 : Nat.clog 2 m * (m * Γ.nMW + 2) ≤ n ^ 4 + 2 * n := by
      calc Nat.clog 2 m * (m * Γ.nMW + 2)
          = Nat.clog 2 m * (m * Γ.nMW) + 2 * Nat.clog 2 m := by ring
        _ ≤ n * (n ^ 2 * n) + 2 * n :=
            Nat.add_le_add (h1.trans h2) (Nat.mul_le_mul_left 2 (hℓm.trans hmn))
        _ = _ := by ring
    have a1 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn2 2
    have a2 : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn2 3
    have a3 : n ^ 6 = n ^ 2 * n ^ 4 := by ring
    have a4 : n ^ 4 = n ^ 3 * n := by ring
    have a5 : 2 ^ 3 * n ≤ n ^ 3 * n := Nat.mul_le_mul_right n a2
    have a6 : 2 ^ 2 * n ^ 4 ≤ n ^ 2 * n ^ 4 := Nat.mul_le_mul_right _ a1
    have a7 : 0 < n := by omega
    rw [a3]
    omega
  · calc (n ^ 6) ^ 16 = (n ^ 32) ^ 3 := by rw [← pow_mul, ← pow_mul]
      _ ≤ (2 ^ pell H) ^ 3 := Nat.pow_le_pow_left hlow 3
      _ = 8 ^ pell H := by rw [pow_right_comm]; norm_num

/-! ### The headline for local input wires -/

/-- **Nearly quadratic wire bound when every input wire carries an arbitrary function of at most
`d` letters.**  For a fixed modulus `m ≥ 2` and a fixed `d ≥ 1` there are `c > 0` and `n₀` such
that for all `n ≥ n₀`, every circuit of depth at most three over `ZMod m` whose input wires each
read at most `d` letters and which computes a nonconstant predicate of the ordered product of
`n` letters of `A₅` has at least `c · n² / (log₂ n) ^ α` wires.  The constant is
`c = 1 / (16384 · 96 ^ α · ℓ')` with
`ℓ' = localConst m d = 4 ^ d (⌈log₂ m⌉ (d + 1) + d) d · 2 pell(d) 2 ^ d`. -/
theorem headline_local (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : alternatingGroup (Fin 5) → Bool,
      (∃ g g', f g ≠ f g') → ∀ Γ : GCircuit m (Fin n → alternatingGroup (Fin 5)), Γ.Local d →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  have hℓ' : 1 ≤ localConst m d := localConst_pos hm hd
  have hℓ'r : (0:ℝ) < (localConst m d : ℕ) := by exact_mod_cast hℓ'
  have h96 : 0 < (96:ℝ) ^ alpha := Real.rpow_pos_of_pos (by norm_num) alpha
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀, c₀ = 4 ^ d * (2 * (pell d * 2 ^ d)) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ := eventually_log_sq' (32 * (c₀ + 8) + 2)
  refine ⟨1 / (16384 * (96:ℝ) ^ alpha * (localConst m d : ℕ)), by positivity, max n₁ m, ?_⟩
  intro n hn f hf Γ hloc hΓ
  have hmn : m ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hm.trans hmn
  obtain ⟨H, hlow, hup⟩ := exists_height n hn2
  have hk : (pell H : ℝ) < 96 * Real.logb 2 n := pell_lt_log n H hn2 hup
  have hk0 : (0:ℝ) < pell H := by exact_mod_cast pell_pos H
  have hE := hn₁ n ((le_max_left _ _).trans hn)
  have hkn : (32 * (c₀ + 8) + 2) * pell H ^ 2 + 2 ≤ n := by
    have h1 : (pell H : ℝ) ^ 2 ≤ (96 * Real.logb 2 n) ^ 2 := pow_le_pow_left₀ hk0.le hk.le 2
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
  have hW := wires_lower_local hm goodClass_A5 splitTwo_A5 H d q' hd hmn hlow (by omega) hq hqn
    (by rw [← hc₀def]; exact hc₀q) hnq' f hf Γ hloc hΓ
  exact real_bound alpha rfl n H q' Γ.wires (localConst m d) hn2 hup hnq hW hℓ'

/-- **The same bound for any group `G` receiving a homomorphism `φ` from `A₅` and any predicate
that is nonconstant on a translate `t · φ(A₅)`.**  The constants are those of
`headline_local`. -/
theorem headline_hom (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Type) [Group G]
      (φ : alternatingGroup (Fin 5) →* G) (t : G) (f : G → Bool),
      (∃ g g', f (t * φ g) ≠ f (t * φ g')) → ∀ Γ : GCircuit m (Fin n → G), Γ.Local d →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := headline_local m hm d hd
  refine ⟨c, hc, max n₀ 1, ?_⟩
  intro n hn G _ φ t f hf Γ hloc hΓ
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  let ψ : Fin (n' + 1) → alternatingGroup (Fin 5) → G :=
    fun p a => if p.1 = 0 then t * φ a else φ a
  have hloc' := GCircuit.comap_local Γ hloc ψ
  have hprod : ∀ w : Fin (n' + 1) → alternatingGroup (Fin 5),
      (List.ofFn (fun p => ψ p (w p))).prod = t * φ (List.ofFn w).prod := by
    intro w
    have e1 : List.ofFn (fun p : Fin (n' + 1) => ψ p (w p)) =
        (t * φ (w 0)) :: List.ofFn (fun i : Fin n' => φ (w i.succ)) := by
      rw [List.ofFn_succ]
      simp [ψ]
    rw [e1, List.prod_cons, List.ofFn_succ (f := w), List.prod_cons, map_mul, map_list_prod,
      List.map_ofFn, mul_assoc]
    rfl
  have hres := h (n' + 1) hn0 (fun a => f (t * φ a)) hf
    (Γ.comap (fun (w : Fin (n' + 1) → alternatingGroup (Fin 5)) p => ψ p (w p))) hloc'
    (fun w => by rw [GCircuit.comap_out, hΓ, hprod])
  rwa [GCircuit.comap_wires] at hres

end DepthThree

#print axioms DepthThree.core_local
#print axioms DepthThree.headline_local
#print axioms DepthThree.headline_hom
