module

public import LayerTrace
public import Move

@[expose] public section
noncomputable section
namespace JointSharp
open Finset Layer JumpCharge
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Push forward the uniform law on sites, independently of the start. -/
def single (_x : Cube I) (H : Finset I) := ∑ i : I, if H = {i} then 1/(Fintype.card I:ℝ) else 0

theorem average (x : Cube I) (f : Finset I → ℝ) :
    (∑ H, single x H * f H) = 𝔼 i, f {i} := by
  simp only [single,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true,← mul_sum,expect_eq_sum_div_card,card_univ,
    div_eq_inv_mul,mul_one]

theorem marginal (x : Cube I) (i : I) :
    (∑ H, if i ∈ H then single x H else 0) = 1/(Fintype.card I:ℝ) := by
  simpa [mul_ite,expect_eq_sum_div_card] using average x (fun H => if i ∈ H then 1 else 0)

theorem mask [Nonempty I] : Move.Mask (single (I := I)) (1/(Fintype.card I:ℝ)) where
  nonneg _ _ := sum_nonneg fun _ _ => by split <;> positivity
  total x := by simpa [expect_const univ_nonempty] using average x (fun _ => 1)
  outside _ _ _ := rfl
  site x i := (marginal x i).le

theorem toggle_signs (x : Cube I) (i : I) :
    signs (toggle i x) = signs x - 2*walsh {i} x := by
  have h (j : I) : walsh {j} (toggle i x) = walsh {j} x - (if j = i then 2*walsh {i} x else 0) := by
    by_cases he : j = i
    · subst j; cases hx : x i <;> norm_num [walsh,toggle,hx]
    simp [walsh,toggle,he]
  simp only [signs,h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]

theorem jump (x : Cube I) (i : I) : ‖signs x - signs (toggle i x)‖ = 2 := by
  rw [toggle_signs,sub_sub_cancel]
  cases hx : x i <;> norm_num [walsh,hx]

theorem at_zero {x : Cube I} (hx : signs x = 0) (i : I) : detector signs i x = 1 := by
  rw [detector,D,jump,hx,norm_zero]
  have he := jump x i
  rw [hx,zero_sub,norm_neg] at he
  rw [he]; norm_num

theorem local_zero {x : Cube I} (hx : signs x = 0) :
    Move.localSum signs univ x = Fintype.card I := by
  simp [Move.localSum,at_zero hx]

theorem resample_one (x : Cube I) (i : I) (f : Cube I → ℝ) :
    (𝔼 z, f (overwrite x {i} z)) = (f x + f (toggle i x))/2 := by
  have h (z : Cube I) : f (overwrite x {i} z) + f (overwrite x {i} (toggle i z)) =
      f x + f (toggle i x) := by
    by_cases hz : z i = x i
    · have ha : overwrite x {i} z = x := by
        funext j; by_cases hj : j = i <;> simp [overwrite,hj,hz]
      have hb : overwrite x {i} (toggle i z) = toggle i x := by
        funext j; by_cases hj : j = i <;> simp [overwrite,toggle,hj,hz]
      rw [ha,hb]
    · have he : z i = !x i := by cases ha : z i <;> cases hb : x i <;> simp_all
      have ha : overwrite x {i} z = toggle i x := by
        funext j; by_cases hj : j = i <;> simp [overwrite,toggle,hj,he]
      have hb : overwrite x {i} (toggle i z) = x := by
        funext j; by_cases hj : j = i <;> simp [overwrite,toggle,hj,he]
      rw [ha,hb,add_comm]
  have he := congrArg (fun g : Cube I → ℝ => 𝔼 z, g z) (funext h)
  rw [expect_add_distrib,expect_const univ_nonempty,
    expect_toggle i (fun z => f (overwrite x {i} z))] at he
  linarith only [he]

theorem live_flip (x : Cube I) (i : I) (ε : ℝ) :
    liveMove signs ε x {i} = relativeMove ε (signs x) (signs (toggle i x))/2 := by
  unfold liveMove
  rw [resample_one x i (fun y => relativeMove ε (signs x) (signs y)),relativeMove_self,zero_add]

def shifted (x : Cube I) := signs x + 1

theorem shifted_poly (I : Type*) [Fintype I] [DecidableEq I] :
    Poly univ 1 (shifted (I := I)) := (signs_poly I).add (.const _ _ _)

theorem mean (x : Cube I) (i : I) : liveMean shifted x {i} = signs x + 1 - walsh {i} x := by
  have he := resample_one x i shifted
  rw [expect_eq_sum_div_card,card_univ,div_eq_inv_mul] at he
  rw [liveMean,smul_eq_mul,he,shifted,shifted,toggle_signs]; ring

theorem sigma (x : Cube I) (i : I) : liveSigma shifted x {i} = 1 := by
  rw [liveSigma,resample_one x i (fun y => ‖shifted y - liveMean shifted x {i}‖^2),mean,
    shifted,shifted,toggle_signs]
  have h₁ : signs x+1-(signs x+1-walsh {i} x) = walsh {i} x := by ring
  have h₂ : signs x-2*walsh {i} x+1-(signs x+1-walsh {i} x) = -walsh {i} x := by ring
  rw [h₁,h₂,norm_neg]
  cases hx : x i <;> norm_num [walsh,hx]

theorem modal_half [Nonempty I] {x : Cube I} {r : ℝ} (hx : 0 ≤ signs x) (hr : signs x ≤ r) :
    1 ≤ 2 * (∑ H, single x H * modal shifted r x H) := by
  have he (i : I) : walsh {i} x + 1 ≤ 2 * modal shifted r x {i} := by
    rw [modal,mean,sigma]
    cases hi : x i
    · norm_num [walsh,hi,Real.norm_eq_abs,abs_of_nonneg hx,hr]
    · simp only [walsh,prod_singleton,hi,ite_true]; split <;> norm_num
  have h := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,← mul_sum] at h
  rw [average,expect_eq_sum_div_card,card_univ,← mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold signs at hx
  linarith only [h,hx]

end JointSharp
#check JointSharp.mask
#check JointSharp.local_zero
#check JointSharp.live_flip
#check JointSharp.modal_half
#print axioms JointSharp.mask
#print axioms JointSharp.local_zero
#print axioms JointSharp.live_flip
#print axioms JointSharp.modal_half
