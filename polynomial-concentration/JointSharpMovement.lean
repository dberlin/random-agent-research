module

public import JointSharpBand
public import JointSharpSingleton

@[expose] public section
noncomputable section
namespace JointSharp
open Finset Layer JumpCharge
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {N k : ℕ} {ε r : ℝ}

theorem local_tail (hn : Fintype.card I = 2*N) (hN : 0 < N) (hk : k ≤ 2*N) :
    rate N k ≤ 384 * Move.weighted (weight N k) (fun x : Cube I =>
      if (Fintype.card I:ℝ) ≤ Move.localSum signs univ x then 1 else 0) := by
  have he := half_band hn hN hk (h := 0) le_rfl
    (f := fun x => if (Fintype.card I:ℝ) ≤ Move.localSum signs univ x then 1 else 0)
    (fun _ => by split <;> norm_num) (fun _ ha hb => by simp [local_zero (ha.antisymm hb).symm])
  have ht : rate N k ≤ 2 := by
    rw [rate,Real.sqrt_le_iff]
    refine ⟨by norm_num,(div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith [show (k:ℝ) ≤ 2*N by exact_mod_cast hk,show (1:ℝ) ≤ N by exact_mod_cast hN]
  have h := rate_pos hN k
  rw [add_zero,one_mul] at he
  rcases le_total 1 (rate N k) with h'|h'
  · rw [min_eq_left h'] at he; linarith
  · rw [min_eq_right h'] at he; linarith

private theorem moves (x : Cube I) (i : I) (hε : 0 < ε) (hx : 0 ≤ signs x)
    (hy : signs x ≤ 2/ε-2) : liveMove signs ε x {i} = 1/2 := by
  rw [live_flip,relativeMove,jump]
  have ht : 0 < max ‖signs x‖ ‖signs (toggle i x)‖ := by
    have h := norm_sub_le (signs x) (signs (toggle i x))
    rw [jump] at h
    linarith [le_max_left ‖signs x‖ ‖signs (toggle i x)‖,le_max_right ‖signs x‖ ‖signs (toggle i x)‖]
  have hu : max ‖signs x‖ ‖signs (toggle i x)‖ ≤ 2/ε := by
    have h := norm_le_norm_sub_add (signs (toggle i x)) (signs x)
    rw [norm_sub_rev,jump,Real.norm_eq_abs (signs x),abs_of_nonneg hx] at h
    rw [Real.norm_eq_abs (signs x),abs_of_nonneg hx]
    exact max_le (by linarith) (by linarith)
  have he : ε * max ‖signs x‖ ‖signs (toggle i x)‖ ≤ 2 := by
    rw [mul_comm]; exact (le_div_iff₀ hε).mp hu
  rw [ite_eq_left (And.intro (mul_pos hε ht) he)]

variable [Nonempty I]

private theorem lift_mask (hn : Fintype.card I = 2*N) (hN : 0 < N) (hk : k ≤ 2*N) (hr : 0 ≤ r)
    {f : Cube I → Finset I → ℝ} (hf : ∀ x H, 0 ≤ f x H)
    (hb : ∀ x, 0 ≤ signs x → signs x ≤ r → 1 ≤ 2 * (∑ H, single x H * f x H)) :
    min 1 ((1+r)*rate N k) ≤ 384 * maskProb (fun x => ‖weight N k x‖^2) single f := by
  have h := half_band hn hN hk hr (f := fun x => 2 * (∑ H, single x H * f x H))
    (fun x => mul_nonneg (by norm_num) (sum_nonneg fun H _ => mul_nonneg (mask.nonneg x H) (hf x H))) hb
  simp only [Move.weighted,Move.size,mul_left_comm _ (2:ℝ),← mul_expect] at h
  refine h.trans_eq ?_
  simp only [maskProb,maskMass]
  ring

theorem movement (hn : Fintype.card I = 2*N) (hN : 0 < N) (hk : k ≤ 2*N)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    min 1 (rate N k / ε) ≤ 384 * maskProb (fun x : Cube I => ‖weight N k x‖^2) single (liveMove signs ε) := by
  have hr : 0 ≤ 2/ε-2 := sub_nonneg.mpr ((le_div_iff₀ hε).mpr (by linarith))
  refine le_trans ?_ (lift_mask hn hN hk hr (f := liveMove signs ε) ?_ ?_)
  · apply min_le_min_left
    have h : 1/ε ≤ 1+(2/ε-2) := by
      have := (le_div_iff₀ hε).mpr (show 1*ε ≤ 1 by linarith)
      rw [show 2/ε = 2*(1/ε) by ring]
      linarith
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h (rate_pos hN k).le)
  · intro x H; exact expect_nonneg fun _ _ => by unfold relativeMove; split <;> norm_num
  intro x hx hy
  rw [average]
  simp only [fun i => moves x i hε hx hy,expect_const univ_nonempty]
  norm_num

theorem capped_cost (hn : Fintype.card I = 2*N) (hN : 0 < N) (hk : k ≤ 2*N)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    min 1 (rate N k / ε) ≤ 768 * maskProb (fun x : Cube I => ‖weight N k x‖^2) single
      (fun x H => Move.liveCost signs ε H x) := by
  refine (movement hn hN hk hε hε').trans ?_
  rw [show (768:ℝ) = 384*2 by norm_num,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [maskProb,maskProb,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (expect_nonneg fun _ _ => sq_nonneg _)
  rw [maskMass,maskMass,mul_expect]
  apply expect_le_expect
  intro x _
  rw [mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro H _
  rw [mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mask.nonneg x H)
  rw [Move.liveCost,mul_expect]
  exact expect_le_expect fun _ _ => Move.move_le_cost _ _ hε

theorem modal_restriction (hn : Fintype.card I = 2*N) (hN : 0 < N) (hk : k ≤ 2*N) (hr : 0 ≤ r) :
    min 1 ((1+r)*rate N k) ≤ 384 * maskProb (fun x : Cube I => ‖weight N k x‖^2) single
      (modal shifted r) := by
  apply lift_mask hn hN hk hr
  · intro x H; unfold modal; split <;> norm_num
  exact fun _ => modal_half

end JointSharp
#check JointSharp.local_tail
#check JointSharp.movement
#check JointSharp.capped_cost
#check JointSharp.modal_restriction
#print axioms JointSharp.local_tail
#print axioms JointSharp.movement
#print axioms JointSharp.capped_cost
#print axioms JointSharp.modal_restriction
