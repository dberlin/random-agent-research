import EntropyMargins

/-! Integer parameters for the two-sided variation argument. All roundings
are made on the restricted law, without using a deletion mask. -/
noncomputable section
namespace GrowingBudget.Entropy
open Real Finset
variable {K : ℝ} {M N : ℕ}

structure Sizes (K : ℝ) (M N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  ℓ : ℕ
  z : ℕ
  y : ℕ
  a_eq : a = ⌊(M:ℝ)/(16*q K^2)⌋₊
  b_eq : b = 2^15 * cap K * a
  c_eq : c = a + ⌊(D K:ℝ) * (8*unitCost K M)⌋₊
  big : q K^2 ≤ a
  low : (M:ℝ) ≤ 32*q K^2*a
  live : a ≤ M
  fair : (a:ℝ) ≤ (q K)⁻¹ * ℓ
  thin : 8*q K*ℓ ≤ M
  small : 8*q K*y ≤ N
  gap : (N:ℝ) / (32*q K) ≤ (y:ℝ)-z
  order : a ≤ b
  upper : b ≤ M
  ratio : b ≤ 2^17 * cap K * a
  red : (a:ℝ) + D K * (8*unitCost K M) < (c:ℝ) + 1
  margins : Margins M a b c (completions a) z

theorem sandwich {u : ℝ} (hu : 2 ≤ u) : u / 2 ≤ (⌊u⌋₊:ℝ) ∧ (⌊u⌋₊:ℝ) ≤ u := by
  exact ⟨by linarith [Nat.lt_floor_add_one u], Nat.floor_le (by linarith)⟩

theorem mass_small {a : ℕ} (hl : (M:ℝ) ≤ q K^3 * a) :
    smallRate K * M ≤ (a:ℝ) / q K^5 := by
  have hq := q_pos K
  unfold smallRate
  rw [← q_pow, show q K^8 = q K^5*q K^3 by ring]
  field_simp
  linarith only [hl]

theorem size_choices (hk : 1 ≤ K) (hM : q K^32 ≤ 2*(M:ℝ)) (hN : 0 < N)
    (hdef : (M:ℝ) - log N / log 2 ≤ smallRate K * M) : Nonempty (Sizes K M N) := by
  have hq := q_pos K
  have hq1 := q_one hk
  have hq2 := q_min hk
  have hH : (1:ℝ) ≤ cap K := by exact_mod_cast cap_pos hk
  have hqge : q K ≤ q K^2 := le_self_pow₀ hq1 (by decide)
  have hm : 32*q K^4 ≤ (M:ℝ) := by
    have h : 64*q K^4 ≤ q K^32 := by
      rw [show q K^32 = q K^28 * q K^4 by ring]
      exact mul_le_mul_of_nonneg_right ((show 64 ≤ q K by linarith).trans
        (le_self_pow₀ hq1 (by decide))) (by positivity)
    linarith
  have hm' : 32*q K^2 ≤ (M:ℝ) := by
    linarith only [hm, pow_le_pow_right₀ hq1 (show 2 ≤ 4 by decide)]
  have hm0 : 0 < M := Nat.cast_pos.mp (by linarith : (0:ℝ) < M)
  let a := ⌊(M:ℝ)/(16*q K^2)⌋₊
  let ℓ := ⌊(M:ℝ)/(8*q K)⌋₊
  let b := 2^15 * cap K * a
  let c := a + ⌊(D K:ℝ) * (8*unitCost K M)⌋₊
  have ha : (M:ℝ) ≤ 32*q K^2*a ∧ 16*q K^2*a ≤ M := by
    obtain ⟨hl,hu⟩ := sandwich (show 2 ≤ (M:ℝ)/(16*q K^2) by field_simp; linarith)
    change (M:ℝ)/(16*q K^2)/2 ≤ a at hl
    change (a:ℝ) ≤ (M:ℝ)/(16*q K^2) at hu
    field_simp at hl hu
    constructor <;> linarith only [hl,hu]
  have ha2 : q K^2 ≤ a := by
    apply le_of_mul_le_mul_left _ (show 0 < 32*q K^2 by positivity)
    linarith only [hm,ha.1]
  have hal : (M:ℝ) ≤ q K^3 * a := by
    apply ha.1.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have ha0 : (2:ℝ)^14 ≤ a := by linarith only [hq2,hqge,ha2]
  have hℓ : (M:ℝ) ≤ 16*q K*ℓ ∧ 8*q K*ℓ ≤ M := by
    obtain ⟨hl,hu⟩ := sandwich (show 2 ≤ (M:ℝ)/(8*q K) by field_simp; linarith)
    change (M:ℝ)/(8*q K)/2 ≤ ℓ at hl
    change (ℓ:ℝ) ≤ (M:ℝ)/(8*q K) at hu
    field_simp at hl hu
    constructor <;> linarith only [hl,hu]
  have hf : (a:ℝ) ≤ (q K)⁻¹ * ℓ := by
    rw [inv_mul_eq_div, le_div_iff₀ hq]
    apply le_of_mul_le_mul_left _ (show 0 < 16*q K by positivity)
    linarith only [ha.2,hℓ.1]
  have hb : 4*b ≤ M := by
    have he : (b:ℝ) = 2^15 * cap K * (a:ℝ) := by norm_num [b]
    have hu : (4:ℝ)*b ≤ M := by
      linarith only [he,ha.2, mul_le_mul_of_nonneg_right (q_large hk) (Nat.cast_nonneg (α := ℝ) a),
        mul_le_mul_of_nonneg_right hqge (Nat.cast_nonneg (α := ℝ) a),
        show 0 ≤ (cap K:ℝ)*a by positivity]
    exact_mod_cast hu
  have hac : (2:ℝ)^30 * cap K * a ≤ M := by
    linarith only [ha.2,mul_le_mul_of_nonneg_right (q_large hk) (Nat.cast_nonneg (α := ℝ) a),
      mul_le_mul_of_nonneg_right hqge (Nat.cast_nonneg (α := ℝ) a),
      show 0 ≤ (cap K:ℝ)*a by positivity]
  have hc : (2:ℝ)^30 * cap K * c ≤ 2*M := by
    have h : (c:ℝ) ≤ a + (D K:ℝ)*(8*unitCost K M) := by
      unfold c; rw [Nat.cast_add]
      exact add_le_add_right (Nat.floor_le (by unfold unitCost; positivity)) _
    linarith only [hac,red_budget hk M,mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^30 * cap K by positivity)]
  have hc' : 4*c ≤ M := by
    have ht : (4:ℝ)*c ≤ M := by
      linarith only [hc,mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) c),
        Nat.cast_nonneg (α := ℝ) c]
    exact_mod_cast ht
  have hloss : 4*(c:ℝ)*b ≤ (a:ℝ)/2048*M := by
    unfold b; push_cast
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) a),
      show 0 ≤ (M:ℝ)*a by positivity]
  have hao : a ≤ b := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (cap_pos hk))
  have hx : (M:ℝ)*log 2 - a ≤ log N := by
    have hu : smallRate K * M ≤ (a:ℝ) := (mass_small hal).trans
      (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hq1))
    have hr : (M:ℝ)-a ≤ log N / log 2 := by linarith
    rw [le_div_iff₀ (by positivity : 0 < log 2)] at hr
    linarith only [hr, mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α := ℝ) a)]
  have hN' : 32*q K ≤ (N:ℝ) := by
    have ht : (M:ℝ) ≥ 32*(a:ℝ) := by
      linarith only [ha.2, mul_le_mul_of_nonneg_right (show 2 ≤ q K^2 by linarith)
        (Nat.cast_nonneg (α := ℝ) a)]
    have he : 32*q K ≤ (a:ℝ) := by nlinarith only [hq2,ha2,hq]
    linarith only [hx,ht,he,ha0,log_le_sub_one_of_pos (by positivity : 0 < (N:ℝ)),
      mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α := ℝ) M)]
  let z := ⌊(N:ℝ)/(16*q K)⌋₊
  let y := ⌊(N:ℝ)/(8*q K)⌋₊
  have hz : (N:ℝ)/(32*q K) ≤ z ∧ (z:ℝ) ≤ N/(16*q K) := by
    rw [show (N:ℝ)/(32*q K) = (N:ℝ)/(16*q K)/2 by ring]
    exact sandwich (by field_simp; linarith)
  have hz0 : 0 < z := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hz.1)
  have hzl : (M:ℝ)*log 2 - a - log (32*q K) ≤ log z := by
    have hl := log_le_log (by positivity) hz.1
    rw [log_div (by positivity) (by positivity)] at hl
    linarith
  have hy : 8*q K*y ≤ N := by
    have h : (y:ℝ) ≤ N/(8*q K) := Nat.floor_le (by positivity)
    field_simp at h
    linarith only [h]
  have hgap : (N:ℝ) / (32*q K) ≤ (y:ℝ)-z := by
    have h : N/(8*q K) < (y:ℝ)+1 := Nat.lt_floor_add_one _
    have hu := hz.2
    field_simp at h hu ⊢
    linarith only [h,hu,hN']
  refine ⟨⟨a,b,c,ℓ,z,y,rfl,rfl,rfl,ha2,ha.1,by omega,hf,hℓ.2,hy,hgap,hao,by omega,?_,?_,
    packing_margins hk ha0 hm0 hal rfl hb hc' hloss hz0 hzl⟩⟩
  · unfold b
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  · unfold c
    rw [Nat.cast_add,add_assoc]
    exact add_lt_add_right (Nat.lt_floor_add_one _) _

end GrowingBudget.Entropy
