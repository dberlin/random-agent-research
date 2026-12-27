module

public import Thm6B_Maps
public import Thm6B_Asm

/-!
# Theorem 6: the linear layers (`Thm6.baseExists`)

The net of `Thm6B_Asm` built from the four maps of `Thm6B_Maps` is a good base with
`CR = Cw = 34 C₀ + 44`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6B

open Finset Thm6

noncomputable section

/-! ### Cost bounds -/

theorem F_le1 (S A R K : ℕ) (hS : S ≤ K) (hA : A ≤ K + 1) (hR : R ≤ 2 * K + 12) :
    S * (16 * A + R) + 2 + 16 * A ≤ 34 * (K + 1) ^ 2 := by
  have h1 : S * (16 * A + R) ≤ K * (16 * (K + 1) + (2 * K + 12)) :=
    Nat.mul_le_mul hS (by omega)
  nlinarith

theorem F_le2 (S A R w : ℕ) (hS : S ≤ 149 * (w + 1)) (hA : A ≤ 150 * (w + 1))
    (hR : R ≤ 36 * (w + 1)) :
    S * (16 * A + R) + 2 + 16 * A ≤ 2 ^ 19 * (w + 1) ^ 2 := by
  have h1 : S * (16 * A + R) ≤ 149 * (w + 1) * (16 * (150 * (w + 1)) + 36 * (w + 1)) :=
    Nat.mul_le_mul hS (by omega)
  nlinarith

theorem pow_mul_le (a b c F : ℕ) (hF : F ≤ 2 ^ c) (hab : a + c ≤ b) : 2 ^ a * F ≤ 2 ^ b :=
  calc 2 ^ a * F ≤ 2 ^ a * 2 ^ c := Nat.mul_le_mul_left _ hF
    _ = 2 ^ (a + c) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab

theorem q1_nat (C₀ : ℝ) (b : ℕ) (hB : Big C₀ b) : 2 ^ 19 * (wOf b + 1) ^ 2 ≤ 2 ^ wOf b := by
  have h := hB.q1
  exact_mod_cast h

theorem sq_le (C₀ : ℝ) (b : ℕ) (hB : Big C₀ b) : 34 * (b + 1) ^ 2 ≤ 2 ^ (100 * wOf b) := by
  have hhi := hB.hi
  have hw := hB.w30
  have h1 : b + 1 ≤ 2 ^ (40 * wOf b + 40) := hhi
  have h2 : (b + 1) ^ 2 ≤ 2 ^ (80 * wOf b + 80) := by
    calc (b + 1) ^ 2 ≤ (2 ^ (40 * wOf b + 40)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 2 ^ (80 * wOf b + 80) := by rw [← pow_mul]; ring_nf
  calc 34 * (b + 1) ^ 2 ≤ 2 ^ 6 * 2 ^ (80 * wOf b + 80) := Nat.mul_le_mul (by norm_num) h2
    _ = 2 ^ (80 * wOf b + 86) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (100 * wOf b) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### Counting ones -/

theorem ones_ge (a : ℕ) (f : Fin (2 ^ a) → Bool)
    (h : |∑ p, tableSign (f p)| ≤ ((2 ^ a : ℕ) : ℝ) * (7 / 8 + 1 / 32)) :
    3 / 64 * ((2 ^ a : ℕ) : ℝ) ≤ wt f := by
  rw [sum_tableSign, Fintype.card_fin] at h
  have := (abs_le.mp h).2
  linarith

/-! ### The theorem -/

theorem nA_le (C₀ : ℝ) (b B : ℕ) (hb : 1 ≤ b) (hBb : (B : ℝ) ≤ C₀ * 2 ^ b / b) :
    ((B * b : ℕ) : ℝ) ≤ C₀ * 2 ^ b := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb0] at hBb
  push_cast
  exact hBb

end

end Thm6B

namespace Thm6

open Finset Thm6B

theorem baseExists : BaseExists := by
  intro C₀ hC₀
  obtain ⟨b₀, hb₀⟩ := big_eventually C₀ hC₀
  refine ⟨34 * C₀ + 44, by positivity, 34 * C₀ + 44, by positivity, b₀, fun b hb B hBb => ?_⟩
  have hB := hb₀ b hb
  have hlo := hB.lo
  have hhi := hB.hi
  have hw30 := hB.w30
  have hb20 := hB.b20
  have hb1 : 1 ≤ b := le_trans Nat.one_le_two_pow hlo
  have hn := nA_le C₀ b B hb1 hBb
  obtain ⟨D1, hD1c, hD1f⟩ := W1_exists C₀ hC₀ b (B * b) hB hn
  obtain ⟨D2, hD2⟩ := W2_exists C₀ hC₀ b (B * b) hB hn
  obtain ⟨D3, hD3⟩ := T1_exists C₀ b hB
  obtain ⟨D4, hD4⟩ := T2_exists C₀ b hB
  have e1 : 2 ^ (b - 100 * wOf b) * 2 ^ (100 * wOf b) = 2 ^ b := by rw [← pow_add]; congr 1; omega
  have e4 : 2 ^ (b - wOf b) * 2 ^ wOf b = 2 ^ b := by rw [← pow_add]; congr 1; omega
  -- costs
  have hcost : (cost (bk D1 D2 D3 D4) : ℝ) ≤ 32 * (B * b : ℕ) + 42 * 2 ^ b := by
    have c1 := genBlk_cost D1 (fun c => (c : ℕ)) (by omega)
    have c2 := genBlk_cost D2 (fun c => (c : ℕ)) (by omega)
    have c3 := genBlk_cost D3 (fun k => B * b + (k : ℕ)) (by omega)
    have c4 := genBlk_cost D4 (fun k => B * b + (k : ℕ)) (by omega)
    have hsq := sq_le C₀ b hB
    have hq := q1_nat C₀ b hB
    have f1 : 2 ^ (b - 100 * wOf b) * (((b - 100 * wOf b) - 1) * (16 * ((b - 100 * wOf b) - 0 + 1) + 6 * (b / 5 + 2)) + 2 + 16 * ((b - 100 * wOf b) - 0 + 1))
        ≤ 2 ^ b := by
      rw [← e1]
      exact Nat.mul_le_mul_left _ ((F_le1 _ _ _ b (by omega) (by omega) (by omega)).trans hsq)
    have f3 : 2 ^ (b - 100 * wOf b) * (((b - 100 * wOf b) - 1) * (16 * ((b - 100 * wOf b) - 0 + 1) + 1) + 2 + 16 * ((b - 100 * wOf b) - 0 + 1)) ≤ 2 ^ b := by
      rw [← e1]
      exact Nat.mul_le_mul_left _ ((F_le1 _ _ _ b (by omega) (by omega) (by omega)).trans hsq)
    have f2 : 2 ^ (b - 5 * wOf b) * ((145 * wOf b - 1) * (16 * ((b - 5 * wOf b) - (b - 150 * wOf b) + 1) + 6 * (5 * wOf b + 6)) + 2 +
        16 * ((b - 5 * wOf b) - (b - 150 * wOf b) + 1)) ≤ 2 ^ b := by
      refine pow_mul_le _ _ (5 * wOf b) _ ?_ (by omega)
      refine ((F_le2 _ _ _ (wOf b) (by omega) (by omega) (by omega)).trans hq).trans ?_
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have f4 : 2 ^ (b - wOf b) * ((149 * wOf b - 1) * (16 * ((b - wOf b) - (b - 150 * wOf b) + 1) + 1) + 2 +
        16 * ((b - wOf b) - (b - 150 * wOf b) + 1)) ≤ 2 ^ b := by
      refine pow_mul_le _ _ (wOf b) _ ?_ (by omega)
      exact (F_le2 _ _ _ (wOf b) (by omega) (by omega) (by omega)).trans hq
    have htot : cost (bk D1 D2 D3 D4) ≤ 32 * (B * b) + 42 * 2 ^ b := by
      rw [cost_bk]
      unfold cost
      omega
    exact_mod_cast htot
  have hsw := size_add_wires D1 D2 D3 D4
  have hsw' : ((∑ l ∈ range 4, (net D1 D2 D3 D4).width l : ℕ) : ℝ) + ((net D1 D2 D3 D4).lowWires : ℝ) ≤
      (34 * C₀ + 44) * 2 ^ b := by
    have : ((∑ l ∈ range 4, (net D1 D2 D3 D4).width l : ℕ) : ℝ) + ((net D1 D2 D3 D4).lowWires : ℝ) =
        2 * (((B * b : ℕ) : ℝ) + 2 ^ b) + (cost (bk D1 D2 D3 D4) : ℝ) := by
      rw [← Nat.cast_add, hsw]
      push_cast
      ring
    rw [this]
    linarith
  have hsize0 : (0 : ℝ) ≤ ((net D1 D2 D3 D4).lowWires : ℝ) := Nat.cast_nonneg _
  have hsize1 : (0 : ℝ) ≤ ((∑ l ∈ range 4, (net D1 D2 D3 D4).width l : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hlen1 : (rows1 (b - 100 * wOf b)).length = 2 ^ (b - 100 * wOf b) := by simp [rows1]
  have hlen2 : (rows2 (b - 100 * wOf b) (b - 5 * wOf b)).length = 2 ^ (b - 5 * wOf b) := by simp [rows2]
  refine ⟨(net D1 D2 D3 D4), rows1 (b - 100 * wOf b), rows2 (b - 100 * wOf b) (b - 5 * wOf b), coefs b (b - 100 * wOf b) (b - 5 * wOf b) (b - 100 * wOf b) (b - wOf b) (2 ^ (100 * wOf b)) (2 ^ wOf b), ⟨?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact net_wf D1 D2 D3 D4
  · exact net_typed D1 D2 D3 D4
  · exact rows1_ok D1 D2 D3 D4
  · exact rows2_ok D1 D2 D3 D4
  · exact coefs_ok D1 D2 D3 D4 _ _
  · rw [← List.length_pos_iff, hlen1]; positivity
  · rw [← List.length_pos_iff, hlen2]; positivity
  · rw [hlen1]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [hlen2]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · linarith
  · have h : 0 ≤ (33 * C₀ + 44) * 2 ^ b := by positivity
    linarith
  · -- bias
    intro x hx hxw
    have h1 := one_le_wt_Xa x hx
    have hwt := wt_Xa x
    have heps := rpow_eighth_ge b (wOf b) hb1 hhi
    by_cases hs : wt (Xa x) ≤ 2 ^ (b - 150 * wOf b)
    · apply Net.pairSum_le_left
      rw [rowSum_rows1, hlen1]
      refine (hD1c (Xa x) h1 hs).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right heps (Nat.cast_nonneg _)
    · apply Net.pairSum_le_right
      rw [rowSum_rows2, hlen2]
      have hcap := capH_le b (wOf b) hlo
      refine (hD2 (Xa x) (by omega) (by omega)).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right heps (Nat.cast_nonneg _)
  · -- biasFine
    intro x hx hxw
    have h1 := one_le_wt_Xa x hx
    have hwt := wt_Xa x
    have hle : wt (Xa x) ≤ 2 ^ (11 * b / 20 + 1) := by
      have h := hxw.trans (rpow_055_le b)
      rw [← hwt] at h
      exact_mod_cast h
    apply Net.pairSum_le_left
    rw [rowSum_rows1, hlen1]
    refine (hD1f (Xa x) h1 hle).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (rpow_fifth_ge b) (Nat.cast_nonneg _)
  · -- weight8
    intro y
    rw [coefWeight_eq]
    omega
  · -- weight32
    intro y hy hyw
    have h1 := one_le_wt_Yt y hy
    have hwt := wt_Yt y
    have hle : wt (Yt y) ≤ 2 ^ (b - 2 * wOf b) := by
      have h := hyw.trans (div_rpow005_le b (wOf b) hlo)
      rw [← hwt] at h
      exact_mod_cast h
    rw [coefWeight_eq]
    have hcast : ((8 * tableWeight y + 2 ^ (100 * wOf b) * wt (D3.row (Yt y)) +
        2 ^ wOf b * wt (D4.row (Yt y)) : ℕ) : ℝ) = 8 * (tableWeight y : ℝ) +
        (2 : ℝ) ^ (100 * wOf b) * (wt (D3.row (Yt y)) : ℝ) +
        (2 : ℝ) ^ wOf b * (wt (D4.row (Yt y)) : ℝ) := by push_cast; ring
    rw [hcast]
    have hk : (0 : ℝ) ≤ 8 * (tableWeight y : ℝ) := by positivity
    have h3' : (0 : ℝ) ≤ (2 : ℝ) ^ (100 * wOf b) * (wt (D3.row (Yt y)) : ℝ) := by positivity
    have h4' : (0 : ℝ) ≤ (2 : ℝ) ^ wOf b * (wt (D4.row (Yt y)) : ℝ) := by positivity
    by_cases hs : wt (Yt y) ≤ 2 ^ (b - 150 * wOf b)
    · have h3 := ones_ge _ _ (hD3 (Yt y) h1 hs)
      have e1' : ((2 ^ (b - 100 * wOf b) : ℕ) : ℝ) * (2 : ℝ) ^ (100 * wOf b) = 2 ^ b := by
        exact_mod_cast e1
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (100 * wOf b))
      have h6 : (2 : ℝ) ^ (100 * wOf b) * (3 / 64 * ((2 ^ (b - 100 * wOf b) : ℕ) : ℝ)) =
          3 / 64 * 2 ^ b := by rw [← e1']; ring
      linarith
    · have h3 := ones_ge _ _ (hD4 (Yt y) (by omega) hle)
      have e4' : ((2 ^ (b - wOf b) : ℕ) : ℝ) * (2 : ℝ) ^ wOf b = 2 ^ b := by
        exact_mod_cast e4
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ wOf b)
      have h6 : (2 : ℝ) ^ wOf b * (3 / 64 * ((2 ^ (b - wOf b) : ℕ) : ℝ)) =
          3 / 64 * 2 ^ b := by rw [← e4']; ring
      linarith
  · -- wires
    have : ((net D1 D2 D3 D4).lowWires : ℝ) ≤ (34 * C₀ + 44) * 2 ^ b := by linarith
    exact this
  · -- coefficients
    rw [coefs_length]
    have : 8 * 2 ^ b + 2 ^ (100 * wOf b) * 2 ^ (b - 100 * wOf b) + 2 ^ wOf b * 2 ^ (b - wOf b) = 10 * 2 ^ b := by
      rw [mul_comm (2 ^ (100 * wOf b)), e1, mul_comm (2 ^ wOf b), e4]
      ring
    rw [this]
    push_cast
    have h : 0 ≤ (34 * C₀ + 34) * 2 ^ b := by positivity
    linarith

end Thm6

end SelectiveLookup
