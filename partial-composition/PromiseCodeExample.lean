module

public import PromiseCodeInner
public import PromiseCodeSharp

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset
open scoped Classical

/-- Sharp examples on genuine promise-only degree. The outer degree d may
be prescribed independently once it dominates the parity group count up
to an absolute constant. No bound on off-promise inputs is used. -/
theorem examples {k d : ℕ} (two : 2 ≤ k) (large : k^2 ≤ d) :
    ∃ (I B : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype B)
        (f : Promise (Cube I)) (g : Promise (Cube B)),
      udeg (ordinary I) f (1/3) = d ∧
      k^3 ≤ udeg (ordinary B) g (1/3) ∧ udeg (ordinary B) g (1/3) ≤ 200*k^3 ∧
      udeg (blocks fun _ : I => B) (composition f (fun _ => g)) (1/3) ≤ 1228*d*k := by
  have kp : 0 < k := by omega
  have big : 2 ≤ k^2 := by nlinarith
  have fit : 64*(2*(100*k^2)) ≤ (128*k)^2 := by nlinarith [Nat.zero_le (k^2)]
  obtain ⟨η,p,decoder⟩ := sharp_decoder (d:=d) (by omega) (by positivity) fit
  obtain ⟨B,fin,g,⟨H⟩,lo,hi⟩ := Inner.construct kp big p
  obtain ⟨I,finI,ne,f,e,cap⟩ := decoder H
  refine ⟨I,B,finI,ne,fin,f,g,e,by rwa [pow_succ],hi.trans_eq (by ring),cap.trans ?_⟩
  calc
    _ = 200*k^2*k + 1028*d*k := by ring
    _ ≤ 200*d*k + 1028*d*k := add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ large)) le_rfl
    _ = _ := by ring

/-- No positive constant can give the multiplicative lower bound, even for
one repeated inner promise and comparable outer and inner degrees. -/
theorem no_product (C : ℕ) :
    ∃ (I B : Type) (_ : Fintype I) (_ : Fintype B)
        (f : Promise (Cube I)) (g : Promise (Cube B)),
      C * udeg (blocks fun _ : I => B) (composition f (fun _ => g)) (1/3) <
        udeg (ordinary I) f (1/3) * udeg (ordinary B) g (1/3) := by
  let k := 1228*C+2
  have two : 2 ≤ k := by unfold k; omega
  have kp : 0 < k := by omega
  have large : k^2 ≤ k^3 := by rw [pow_succ k 2]; exact Nat.le_mul_of_pos_right _ kp
  obtain ⟨I,B,finI,_,finB,f,g,e,lo,_,cap⟩ := examples two large
  refine ⟨I,B,finI,finB,f,g,?_⟩
  rw [e]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left C cap)
  rw [show C * (1228*k^3*k) = k^3 * ((1228*C)*k) by ring]
  have less : 1228*C < k^2 := by unfold k; nlinarith
  exact Nat.mul_lt_mul_of_pos_left ((Nat.mul_lt_mul_of_pos_right less kp).trans_le
    (show k^2*k ≤ _ by simpa only [pow_succ] using lo)) (by positivity)

end PartialComposition.Unbounded.PromiseCode
