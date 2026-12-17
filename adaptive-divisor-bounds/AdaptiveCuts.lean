module
public import AdaptiveThin
@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset GrowingBudget Real
open scoped Classical
variable {m W k T : ℕ}

lemma rate_sq (k : ℕ) : (q k)^(4*k^2) = unitRate k ^ 2 := by
  unfold unitRate; rw [← pow_mul]; congr 1; ring

structure CutBudget (m W k T r w : ℕ) : Prop where
  pos : 0 < r
  fit : m+T ≤ r*w
  total : 2*(r*w)+m ≤ 2*(k*m)
  width : 128*(k:ℝ)*w ≤ m*unitRate k
  count : (W:ℝ)^r*k * (8*((2:ℝ)^m * exp (-(s0 m k / 2048)))) ≤
    (2:ℝ)^m * exp (-s0 m k / 2^16)

lemma m_pos (hk : 8 ≤ k) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2)) : 0 < m := by
  have h : 0 < k := by omega
  exact Nat.cast_pos (α:=ℝ) |>.mp (pos_of_mul_pos_left ((sq_pos_of_pos (by positivity)).trans_le hm)
    (pow_nonneg (q_pos hk).le _))

lemma cut_budget (hk : 8 ≤ k) (ht : T+2*m ≤ k*m) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2))
    (hp : 0 < W) (hW : log W * (k:ℝ)^2 ≤ m*(q k)^(4*k^2)/2^32) :
    ∃ r w, CutBudget m W k T r w := by
  have hmp := m_pos hk hm
  rw [rate_sq] at hm hW
  let u := unitRate k
  have hu : 0 < u := rate_pos hk
  have hu' : u ≤ 1/2^50 := (rate_le hk).trans (q_tiny hk)
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  let r := ⌈256*(k:ℝ)^2/u⌉₊
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hr' : 0 < (r:ℝ) := by positivity
  let w := ⌈((m:ℝ)+T)/r⌉₊
  have h₁ : 256*(k:ℝ)^2 ≤ r*u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have h₂ : (r:ℝ)*u ≤ 257*(k:ℝ)^2 := by
    have hl : (r:ℝ)-1 ≤ 256*(k:ℝ)^2/u := by unfold r; linarith [Nat.ceil_lt_add_one (show 0 ≤ 256*(k:ℝ)^2/u by positivity)]
    nlinarith [(le_div_iff₀ hu).mp hl]
  have bound : 2*(r:ℝ) ≤ m := by
    apply le_of_mul_le_mul_right _ hu
    change (k:ℝ)^2 ≤ m*u^2 at hm
    linarith only [h₂,hm,mul_le_mul_of_nonneg_left hu' (show 0 ≤ (m:ℝ)*u by positivity),show 0 ≤ (m:ℝ)*u by positivity]
  have h₃ : (w:ℝ)-1 ≤ ((m:ℝ)+T)/r := by unfold w; linarith [Nat.ceil_lt_add_one (show 0 ≤ ((m:ℝ)+T)/r by positivity)]
  have total : 2*(r*w)+m ≤ 2*(k*m) := by
    have ht' : (T:ℝ)+2*m ≤ k*m := by exact_mod_cast ht
    exact_mod_cast (show 2*((r:ℝ)*w)+m ≤ k*m*2 by linarith [(le_div_iff₀ hr').mp h₃]).trans_eq (mul_comm _ _)
  refine ⟨r,w,hr,?_,total,?_,?_⟩
  · rw [mul_comm]
    exact_mod_cast (show (m:ℝ)+T ≤ w*r from (div_le_iff₀ hr').mp (Nat.le_ceil _))
  · apply le_of_mul_le_mul_left _ hr'
    have hle : (r:ℝ)*w ≤ k*m := by exact_mod_cast (show r*w ≤ k*m by omega)
    change (r:ℝ)*(128*k*w) ≤ r*(m*u)
    linarith only [mul_le_mul_of_nonneg_left hle hk0.le,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) m),
      mul_nonneg (sq_nonneg (k:ℝ)) (Nat.cast_nonneg (α:=ℝ) m)]
  · have loss : (r:ℝ)*log W ≤ s0 m k / 2^20 := by
      apply le_of_mul_le_mul_right _ hu
      unfold s0
      unfold u at *
      linarith only [mul_le_mul_of_nonneg_right h₂ (log_natCast_nonneg W),hW,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg (unitRate k))]
    have hs : 2^20*(k:ℝ) ≤ s0 m k := by
      unfold s0; apply le_of_mul_le_mul_right _ hu
      unfold u at *
      nlinarith only [hm,mul_le_mul_of_nonneg_left hu' hk0.le,mul_le_mul_of_nonneg_left hk' hk0.le,hk0.le]
    have posW : 0 < (W:ℝ) := by positivity
    rw [show (W:ℝ)^r = exp (r*log W) by rw [exp_nat_mul,exp_log posW],
      show exp (r*log W) * k * (8*((2:ℝ)^m * exp (-(s0 m k/2048)))) =
        (2:ℝ)^m * (exp (r*log W) * (8*k) * exp (-(s0 m k/2048))) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 8*(k:ℝ) ≤ exp (8*k) by linarith [add_one_le_exp (8*k:ℝ)]) (exp_pos _).le) (exp_pos _).le).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
end AdaptiveDivisorBounds
