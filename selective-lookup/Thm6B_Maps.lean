module

public import Thm6B_Inst
public import Thm6B_Blk

/-!
# Theorem 6, linear layers: the four maps

With `w = wOf b`, `s = 2^(b - 150w)`:

* `W1_exists` (address, width `2^(b-100w)`, weights `[1, s]`): bias `≤ 2^(-(5w+5))`, and
  `≤ 2^(-(b/5+1))` on weights `≤ 2^(11b/20+1)`.
* `W2_exists` (address, width `2^(b-5w)`, weights `[s, 2^(b-20w)]`): bias `≤ 2^(-(5w+5))`.
* `T1_exists`, `T2_exists` (table, weights `[1, s]` and `[s, 2^(b-2w)]`):
  mean sign `≤ 7/8 + 1/32`.

`genBlk_cost` bounds wires plus widths of a generic block.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6B

open Finset

noncomputable section

theorem geom_lt (e S : ℕ) : (∑ i : Fin S, 2 ^ (e + (i : ℕ))) < 2 ^ (e + S) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ (e + i))]
  induction S with
  | zero => simp
  | succ S ih =>
    rw [sum_range_succ]
    have : 2 ^ (e + (S + 1)) = 2 ^ (e + S) + 2 ^ (e + S) := by rw [← add_assoc, pow_succ]; ring
    omega

theorem genBlk_cost {n a eLo S R : ℕ} (D : GenData n a eLo S R) (ι : Fin n → ℕ)
    (ha : eLo + S + 1 ≤ a) :
    (genBlk D ι).wires + ((genBlk D ι).w1 + (genBlk D ι).w2 + (genBlk D ι).w3) ≤
      16 * n + 2 ^ a * (S * (16 * (a - eLo + 1) + R) + 2 + 16 * (a - eLo + 1)) := by
  have hw := genBlk_wires D ι
  have h2 : (∑ i : Fin S, gG a eLo S i * 2 ^ (a - (eLo + i) - 1)) ≤
      S * (16 * (a - eLo + 1)) * 2 ^ a := by
    calc (∑ i : Fin S, gG a eLo S i * 2 ^ (a - (eLo + i) - 1))
        ≤ ∑ _i : Fin S, 16 * (a - eLo + 1) * 2 ^ a := by
          refine sum_le_sum fun i _ => ?_
          have hi := i.2
          unfold gG gates2
          have e1 : 2 ^ (eLo + (i : ℕ)) * 2 ^ (a - (eLo + i) - 1) * 2 = 2 ^ a := by
            rw [← pow_add, ← pow_succ]
            congr 1
            omega
          have e2 : a - (eLo + i) + 1 ≤ a - eLo + 1 := by omega
          calc 32 * 2 ^ (eLo + (i : ℕ)) * (a - (eLo + i) + 1) * 2 ^ (a - (eLo + i) - 1)
              = 16 * (a - (eLo + i) + 1) * (2 ^ (eLo + (i : ℕ)) * 2 ^ (a - (eLo + i) - 1) * 2) := by
                ring
            _ = 16 * (a - (eLo + i) + 1) * 2 ^ a := by rw [e1]
            _ ≤ 16 * (a - eLo + 1) * 2 ^ a := by gcongr
      _ = S * (16 * (a - eLo + 1)) * 2 ^ a := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hw2 : (genBlk D ι).w2 ≤ 16 * (a - eLo + 1) * 2 ^ a := by
    show (∑ i, gG a eLo S i) ≤ _
    calc (∑ i, gG a eLo S i) ≤ ∑ i : Fin S, 32 * (a - eLo + 1) * 2 ^ (eLo + (i : ℕ)) := by
          refine sum_le_sum fun i _ => ?_
          unfold gG gates2
          have : a - (eLo + i) + 1 ≤ a - eLo + 1 := by omega
          calc 32 * 2 ^ (eLo + (i : ℕ)) * (a - (eLo + i) + 1)
              = 32 * (a - (eLo + i) + 1) * 2 ^ (eLo + (i : ℕ)) := by ring
            _ ≤ 32 * (a - eLo + 1) * 2 ^ (eLo + (i : ℕ)) := by gcongr
      _ = 32 * (a - eLo + 1) * ∑ i : Fin S, 2 ^ (eLo + (i : ℕ)) := by rw [mul_sum]
      _ ≤ 32 * (a - eLo + 1) * 2 ^ (eLo + S) := by
          gcongr
          exact (geom_lt eLo S).le
      _ ≤ 16 * (a - eLo + 1) * 2 ^ a := by
          have : 2 ^ (eLo + S) * 2 ≤ 2 ^ a := by
            rw [← pow_succ]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          calc 32 * (a - eLo + 1) * 2 ^ (eLo + S) = 16 * (a - eLo + 1) * (2 ^ (eLo + S) * 2) := by
                ring
            _ ≤ 16 * (a - eLo + 1) * 2 ^ a := by gcongr
  have hw1 : (genBlk D ι).w1 = 2 ^ a := rfl
  have hw3 : (genBlk D ι).w3 = 2 ^ a := rfl
  rw [hw1, hw3]
  have : 16 * n + (∑ i : Fin S, gG a eLo S i * 2 ^ (a - (eLo + i) - 1)) + 2 ^ a * (R * S) +
      (2 ^ a + 16 * (a - eLo + 1) * 2 ^ a + 2 ^ a) ≤
      16 * n + 2 ^ a * (S * (16 * (a - eLo + 1) + R) + 2 + 16 * (a - eLo + 1)) := by
    have e : 2 ^ a * (S * (16 * (a - eLo + 1) + R) + 2 + 16 * (a - eLo + 1)) =
        S * (16 * (a - eLo + 1)) * 2 ^ a + 2 ^ a * (R * S) +
          (2 ^ a + 16 * (a - eLo + 1) * 2 ^ a + 2 ^ a) := by ring
    omega
  omega

/-- `(7/8)^(6x) ≤ (1/2)^x`. -/
theorem seven_eighths (x : ℕ) : (7 / 8 : ℝ) ^ (6 * x) ≤ (1 / 2) ^ x := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) x

theorem E_eq (a k : ℕ) (h : 2 * k + 1 ≤ a) :
    Real.exp (-(((2 ^ a : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 / 2)) =
      Real.exp (-((2 : ℝ) ^ (a - (2 * k + 1)))) := by
  rw [E_pow a k h]

theorem hA_of (b n m : ℕ) (K : ℝ) (hn : (n : ℝ) ≤ K * 2 ^ b) (hm : m ≤ b) :
    (n : ℝ) + ((2 ^ m : ℕ) : ℝ) ≤ ((K + 1) * 2 ^ (b - m)) * ((2 ^ m : ℕ) : ℝ) := by
  push_cast
  have h1 : (2 : ℝ) ^ (b - m) * 2 ^ m = 2 ^ b := by rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℝ) ^ m ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hm
  calc (n : ℝ) + 2 ^ m ≤ K * 2 ^ b + 2 ^ b := by linarith
    _ = (K + 1) * (2 ^ (b - m) * 2 ^ m) := by rw [h1]; ring
    _ = (K + 1) * 2 ^ (b - m) * 2 ^ m := by ring

/-! ### The first address map -/

theorem W1_exists (C₀ : ℝ) (hC₀ : 0 < C₀) (b nA : ℕ) (hB : Big C₀ b)
    (hn : (nA : ℝ) ≤ C₀ * 2 ^ b) :
    ∃ D : GenData nA (b - 100 * wOf b) 0 (b - 100 * wOf b - 1) (6 * (b / 5 + 2)),
      (∀ X : Fin nA → Bool, 1 ≤ wt X → wt X ≤ 2 ^ (b - 150 * wOf b) →
        |∑ p, tableSign (D.row X p)| ≤ ((2 ^ (b - 100 * wOf b) : ℕ) : ℝ) * (1 / 2) ^ (5 * wOf b + 5)) ∧
      (∀ X : Fin nA → Bool, 1 ≤ wt X → wt X ≤ 2 ^ (11 * b / 20 + 1) →
        |∑ p, tableSign (D.row X p)| ≤ ((2 ^ (b - 100 * wOf b) : ℕ) : ℝ) * (1 / 2) ^ (b / 5 + 1)) := by
  have hb20 := hB.b20
  have hw30 := hB.w30
  have hlo := hB.lo
  set w := wOf b with hwdef
  set a := b - 100 * w with ha
  set kf := b / 5 + 2 with hkf
  set kc := 5 * w + 6 with hkc
  set Tf := 11 * b / 20 + 1 with hTf
  set m := b - 150 * w with hm
  have hkfkc : kc ≤ kf := by omega
  have hTfm : Tf ≤ m := by omega
  let δ : ℕ → ℝ := fun t => if t ≤ 2 ^ Tf then (1 / 2) ^ kf else (1 / 2) ^ kc
  have hδ : ∀ t, 0 ≤ δ t := fun t => by simp only [δ]; split_ifs <;> positivity
  have hpow : 2 ^ Tf ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hTfm
  -- the Hoeffding condition
  have hsum : (∑ t ∈ Icc 1 (2 ^ m), ((nA.choose t : ℕ) : ℝ) *
      (2 * Real.exp (-(((2 ^ a : ℕ) : ℝ) * δ t ^ 2 / 2)))) < 1 := by
    set Ef : ℝ := (2 : ℝ) ^ (a - (2 * kf + 1)) with hEf
    set Ec : ℝ := (2 : ℝ) ^ (a - (2 * kc + 1)) with hEc
    have hterm : ∀ t ∈ Icc 1 (2 ^ m), ((nA.choose t : ℕ) : ℝ) *
        (2 * Real.exp (-(((2 ^ a : ℕ) : ℝ) * δ t ^ 2 / 2))) ≤
        (if t ≤ 2 ^ Tf then ((nA.choose t : ℕ) : ℝ) * (2 * Real.exp (-Ef)) else 0) +
          ((nA.choose t : ℕ) : ℝ) * (2 * Real.exp (-Ec)) := by
      intro t _
      simp only [δ]
      split_ifs with h
      · rw [E_eq a kf (by omega)]
        have : 0 ≤ ((nA.choose t : ℕ) : ℝ) * (2 * Real.exp (-Ec)) := by positivity
        linarith
      · rw [E_eq a kc (by omega), zero_add]
    have h1 : (∑ t ∈ Icc 1 (2 ^ m), (if t ≤ 2 ^ Tf then ((nA.choose t : ℕ) : ℝ) *
        (2 * Real.exp (-Ef)) else 0)) ≤
        (∑ t ∈ range (2 ^ Tf + 1), ((nA.choose t : ℕ) : ℝ)) * (2 * Real.exp (-Ef)) := by
      rw [sum_mul, ← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => by positivity
      rw [mem_filter] at ht
      rw [mem_range]
      omega
    have h2 : (∑ t ∈ Icc 1 (2 ^ m), ((nA.choose t : ℕ) : ℝ) * (2 * Real.exp (-Ec))) ≤
        (∑ t ∈ range (2 ^ m + 1), ((nA.choose t : ℕ) : ℝ)) * (2 * Real.exp (-Ec)) := by
      rw [sum_mul]
      exact sum_Icc_le_range nA 1 (2 ^ m) (fun _ => 2 * Real.exp (-Ec)) fun _ => by positivity
    have hf := tail_le nA (2 ^ Tf) Nat.one_le_two_pow ((C₀ + 1) * 2 ^ (b - Tf)) Ef
      (hA_of b nA Tf C₀ hn (by omega))
      (hE_of C₀ hC₀.le Tf (b - Tf) (a - (2 * kf + 1)) (b / 20 - 100 * w - 7) (by omega) (by
        have h := hB.f2
        have : ((b - Tf : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b Tf
        linarith))
    have hc := tail_le nA (2 ^ m) Nat.one_le_two_pow ((C₀ + 1) * 2 ^ (b - m)) Ec
      (hA_of b nA m C₀ hn (by omega))
      (hE_of C₀ hC₀.le m (b - m) (a - (2 * kc + 1)) (40 * w - 13) (by omega) (by
        have h := hB.f1
        have e : b - m = 150 * w := by omega
        rw [e]
        exact h))
    have hlt := two_exp_neg_two_lt
    calc _ ≤ ∑ t ∈ Icc 1 (2 ^ m), ((if t ≤ 2 ^ Tf then ((nA.choose t : ℕ) : ℝ) *
          (2 * Real.exp (-Ef)) else 0) + ((nA.choose t : ℕ) : ℝ) * (2 * Real.exp (-Ec))) :=
          sum_le_sum hterm
      _ = _ := sum_add_distrib
      _ ≤ _ := add_le_add h1 h2
      _ < 1 := by linarith
  obtain ⟨D, hD⟩ := gen_exists nA a 0 (a - 1) (6 * kf) 1 (2 ^ m) δ hδ le_rfl (by simp)
    (by omega) (by
      rw [zero_add, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)
    (hst1_of b nA m a (50 * w) C₀ hn (by omega) (by omega)
      (hB.g1.trans (pow_le_pow_right₀ (by norm_num) (by omega)))) hsum
  have h78 : (7 / 8 : ℝ) ^ (6 * kf) ≤ (1 / 2) ^ kf := seven_eighths kf
  have hhalf : (1 / 2 : ℝ) ^ kf ≤ (1 / 2) ^ kc := pow_le_pow_of_le_one (by norm_num) (by norm_num)
    hkfkc
  have hv : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨D, fun X h1 h2 => ?_, fun X h1 h2 => ?_⟩
  · refine (hD X h1 h2).trans (mul_le_mul_of_nonneg_left ?_ hv)
    have hδX : δ (wt X) ≤ (1 / 2) ^ kc := by
      simp only [δ]
      split_ifs
      · exact hhalf
      · exact le_rfl
    calc (7 / 8 : ℝ) ^ (6 * kf) + δ (wt X) ≤ (1 / 2) ^ kc + (1 / 2) ^ kc :=
          add_le_add (h78.trans hhalf) hδX
      _ = (1 / 2) ^ (5 * w + 5) := by rw [hkc, pow_succ]; ring
  · refine (hD X h1 (le_trans h2 hpow)).trans (mul_le_mul_of_nonneg_left ?_ hv)
    have hδX : δ (wt X) = (1 / 2) ^ kf := by
      simp only [δ, h2, ↓reduceIte]
    rw [hδX]
    calc (7 / 8 : ℝ) ^ (6 * kf) + (1 / 2) ^ kf ≤ (1 / 2) ^ kf + (1 / 2) ^ kf := by linarith
      _ = (1 / 2) ^ (b / 5 + 1) := by rw [hkf, pow_succ]; ring

/-! ### The second address map -/

theorem W2_exists (C₀ : ℝ) (hC₀ : 0 < C₀) (b nA : ℕ) (hB : Big C₀ b)
    (hn : (nA : ℝ) ≤ C₀ * 2 ^ b) :
    ∃ D : GenData nA (b - 5 * wOf b) (b - 150 * wOf b) (145 * wOf b - 1) (6 * (5 * wOf b + 6)),
      ∀ X : Fin nA → Bool, 2 ^ (b - 150 * wOf b) ≤ wt X → wt X ≤ 2 ^ (b - 20 * wOf b) →
        |∑ p, tableSign (D.row X p)| ≤ ((2 ^ (b - 5 * wOf b) : ℕ) : ℝ) * (1 / 2) ^ (5 * wOf b + 5) := by
  have hb20 := hB.b20
  have hw30 := hB.w30
  set w := wOf b with hwdef
  set a := b - 5 * w with ha
  set kc := 5 * w + 6 with hkc
  set m := b - 20 * w with hm
  have hsum : (∑ t ∈ Icc (2 ^ (b - 150 * w)) (2 ^ m), ((nA.choose t : ℕ) : ℝ) *
      (2 * Real.exp (-(((2 ^ a : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ kc) ^ 2 / 2)))) < 1 := by
    rw [E_eq a kc (by omega)]
    exact hsum_single nA _ (2 ^ m) Nat.one_le_two_pow ((C₀ + 1) * 2 ^ (b - m)) _
      (hA_of b nA m C₀ hn (by omega))
      (hE_of C₀ hC₀.le m (b - m) (a - (2 * kc + 1)) (5 * w - 13) (by omega) (by
        have h := hB.f3
        have e : b - m = 20 * w := by omega
        rw [e]
        exact h))
  obtain ⟨D, hD⟩ := gen_exists nA a (b - 150 * w) (145 * w - 1) (6 * kc) (2 ^ (b - 150 * w))
    (2 ^ m) (fun _ => (1 / 2 : ℝ) ^ kc) (fun _ => by positivity) Nat.one_le_two_pow le_rfl
    (by omega) (by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)
    (hst1_of b nA m a (40 * w) C₀ hn (by omega) (by omega) hB.g1) hsum
  refine ⟨D, fun X h1 h2 => (hD X h1 h2).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  have h78 : (7 / 8 : ℝ) ^ (6 * kc) ≤ (1 / 2) ^ kc := seven_eighths kc
  calc (7 / 8 : ℝ) ^ (6 * kc) + (1 / 2) ^ kc ≤ (1 / 2) ^ kc + (1 / 2) ^ kc := by linarith
    _ = (1 / 2) ^ (5 * w + 5) := by rw [hkc, pow_succ]; ring

/-! ### The table maps -/

theorem T1_exists (C₀ : ℝ) (b : ℕ) (hB : Big C₀ b) :
    ∃ D : GenData (2 ^ b) (b - 100 * wOf b) 0 (b - 100 * wOf b - 1) 1,
      ∀ X : Fin (2 ^ b) → Bool, 1 ≤ wt X → wt X ≤ 2 ^ (b - 150 * wOf b) →
        |∑ p, tableSign (D.row X p)| ≤ ((2 ^ (b - 100 * wOf b) : ℕ) : ℝ) * (7 / 8 + 1 / 32) := by
  have hb20 := hB.b20
  have hw30 := hB.w30
  set w := wOf b with hwdef
  set a := b - 100 * w with ha
  set m := b - 150 * w with hm
  have hn : ((2 ^ b : ℕ) : ℝ) ≤ 1 * 2 ^ b := by push_cast; linarith
  have hsum : (∑ t ∈ Icc 1 (2 ^ m), (((2 ^ b).choose t : ℕ) : ℝ) *
      (2 * Real.exp (-(((2 ^ a : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ 5) ^ 2 / 2)))) < 1 := by
    rw [E_eq a 5 (by omega)]
    exact hsum_single (2 ^ b) _ (2 ^ m) Nat.one_le_two_pow ((1 + 1) * 2 ^ (b - m)) _
      (hA_of b (2 ^ b) m 1 hn (by omega))
      (hE_of 1 zero_le_one m (b - m) (a - (2 * 5 + 1)) (50 * w - 11) (by omega) (by
        have h := hB.f4
        have e : b - m = 150 * w := by omega
        rw [e]
        exact h))
  obtain ⟨D, hD⟩ := gen_exists (2 ^ b) a 0 (a - 1) 1 1 (2 ^ m) (fun _ => (1 / 2 : ℝ) ^ 5)
    (fun _ => by positivity) le_rfl (by simp) (by omega) (by
      rw [zero_add, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)
    (hst1_of b (2 ^ b) m a (2 * w) 1 hn (by omega) (by omega) hB.g2) hsum
  refine ⟨D, fun X h1 h2 => (hD X h1 h2).trans (le_of_eq ?_)⟩
  norm_num

theorem T2_exists (C₀ : ℝ) (b : ℕ) (hB : Big C₀ b) :
    ∃ D : GenData (2 ^ b) (b - wOf b) (b - 150 * wOf b) (149 * wOf b - 1) 1,
      ∀ X : Fin (2 ^ b) → Bool, 2 ^ (b - 150 * wOf b) ≤ wt X → wt X ≤ 2 ^ (b - 2 * wOf b) →
        |∑ p, tableSign (D.row X p)| ≤ ((2 ^ (b - wOf b) : ℕ) : ℝ) * (7 / 8 + 1 / 32) := by
  have hb20 := hB.b20
  have hw30 := hB.w30
  set w := wOf b with hwdef
  set a := b - w with ha
  set m := b - 2 * w with hm
  have hn : ((2 ^ b : ℕ) : ℝ) ≤ 1 * 2 ^ b := by push_cast; linarith
  have hsum : (∑ t ∈ Icc (2 ^ (b - 150 * w)) (2 ^ m), (((2 ^ b).choose t : ℕ) : ℝ) *
      (2 * Real.exp (-(((2 ^ a : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ 5) ^ 2 / 2)))) < 1 := by
    rw [E_eq a 5 (by omega)]
    exact hsum_single (2 ^ b) _ (2 ^ m) Nat.one_le_two_pow ((1 + 1) * 2 ^ (b - m)) _
      (hA_of b (2 ^ b) m 1 hn (by omega))
      (hE_of 1 zero_le_one m (b - m) (a - (2 * 5 + 1)) (w - 11) (by omega) (by
        have h := hB.f5
        have e : b - m = 2 * w := by omega
        rw [e]
        exact h))
  obtain ⟨D, hD⟩ := gen_exists (2 ^ b) a (b - 150 * w) (149 * w - 1) 1 (2 ^ (b - 150 * w))
    (2 ^ m) (fun _ => (1 / 2 : ℝ) ^ 5) (fun _ => by positivity) Nat.one_le_two_pow le_rfl
    (by omega) (by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)
    (hst1_of b (2 ^ b) m a (2 * w) 1 hn (by omega) (by omega) hB.g2) hsum
  refine ⟨D, fun X h1 h2 => (hD X h1 h2).trans (le_of_eq ?_)⟩
  norm_num

end

end Thm6B

end SelectiveLookup
