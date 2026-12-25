module
public import ExactRails

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset Unbounded
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

def allBits (B : Type) : Promise (Cube B) :=
  fun x => some (decide (∀ j, x j = true))

theorem allBits_precision {δ : ℝ} (lo : 0 ≤ δ) (hi : δ * 2 ^ Fintype.card B < 2) :
    udeg (ordinary B) (allBits B) δ = Fintype.card B := by
  refine le_antisymm (udeg_le (close_label _ _ lo)) ?_
  by_contra! small
  obtain ⟨p,hp,ep⟩ := udeg_spec (ordinary B) (allBits B) lo
  let color (x : Cube B) := decide ((∑ i, (x i).toNat) % 2 = 0)
  have cancel := local_orthogonal color (ordinary B).coord (by
    intro S size
    rw [← card_univ] at size
    obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card size
    let flip (x : Cube B) : Cube B := fun j => if j = i then !(x j) else x j
    have inv : Function.Involutive flip := by
      intro x; funext j; by_cases h : j = i <;> simp [flip,h]
    refine ⟨⟨flip,flip,inv,inv⟩,fun x => ⟨?_,?_⟩⟩
    · change color (flip x) = !(color x)
      have rest : (∑ j ∈ univ.erase i, (flip x j).toNat) = ∑ j ∈ univ.erase i, (x j).toNat := by
        apply sum_congr rfl
        intro j hj
        simp [flip,(mem_erase.mp hj).1]
      unfold color
      rw [← add_sum_erase _ (fun j => (flip x j).toNat) hi,
          ← add_sum_erase _ (fun j => (x j).toNat) hi, rest]
      apply Bool.eq_iff_iff.mpr
      cases h : x i <;> simp [flip,h] <;> omega
    · intro j hj
      have ne : j ≠ i := fun e => out (e ▸ hj)
      change sgn (flip x j) = sgn (x j)
      simp [flip,ne]) (hp.add (Deg.constant 1)) small
  let y (x : Cube B) := sgn (decide (∀ j, x j = true))
  let t : Cube B := fun _ => true
  apply hi.not_ge
  calc
    2 = |∑ x, sgn (color x) * (y x + 1)| := by
      rw [sum_eq_single t]
      · have ht : ∀ j, t j = true := fun _ => rfl
        rw [abs_mul, abs_sgn]
        norm_num [y,ht,sgn]
      · intro x _ ne
        have h : ¬ ∀ j, x j = true := fun he => ne (funext he)
        simp [y,h,sgn]
      · simp
    _ = |(∑ x, sgn (color x) * (p x + 1)) - ∑ x, sgn (color x) * (y x + 1)| := by
      rw [cancel, zero_sub, abs_neg]
    _ ≤ ∑ _ : Cube B, δ := by
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro x _
      rw [← mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_sgn, one_mul]
      exact ep x _ (by simp [allBits])
    _ = δ * 2 ^ Fintype.card B := by
      simp [nsmul_eq_mul, Cube, mul_comm]

omit [Fintype B] in
theorem andLift_degree (f : Promise (Cube A)) (ε : ℝ) :
    udeg (ordinary (A × B)) (andLift B f) ε =
      udeg (blocks fun _ : A => B) (composition f fun _ => allBits B) ε := by
  let J := fun _ : A => B
  let g : (i : A) → Promise (Cube (J i)) := fun _ => allBits B
  have eq (x : Blocks J) : composition f g x = andLift B f (fun ij => x ij.1 ij.2) :=
    by
      unfold andLift
      apply Spectral.complete_value
      intro i
      rfl
  unfold udeg
  apply congrArg sInf
  ext d
  constructor
  · rintro ⟨p,hp,ep⟩
    have deg := hp.subst (y:=(blocks J).coord) (a:=1) (fun x ij => x ij.1 ij.2)
      (fun ij => Deg.var (x:=(blocks J).coord) ⟨ij.1,ij.2⟩)
    rw [mul_one] at deg
    exact ⟨_,deg,fun x b hx => ep _ b ((eq x).symm.trans hx)⟩
  · rintro ⟨p,hp,ep⟩
    refine ⟨_,joint_deg hp,fun x b hx => ep (fun i j => x (i,j)) b ?_⟩
    rw [eq]; exact hx

theorem andLift_exact [Nonempty B] (f : Promise (Cube A)) (nf : Nonconstant f) :
    Nonconstant (andLift B f) ∧ udeg (ordinary (A × B)) (andLift B f) 0 =
      udeg (ordinary A) f 0 * Fintype.card B := by
  constructor
  · intro b
    obtain ⟨x,hx⟩ := nf b
    exact ⟨fun ij => x ij.1, by simpa [andLift] using hx⟩
  have ng : Nonconstant (allBits B) := by
    intro b
    exact ⟨fun _ => b, by simp [allBits]⟩
  rw [andLift_degree, exact_composition f (allBits B) nf ng, allBits_precision le_rfl (by norm_num)]

#check allBits
#print axioms allBits
#check allBits_precision
#print axioms allBits_precision
#check andLift_degree
#print axioms andLift_degree
#check andLift_exact
#print axioms andLift_exact
end
end PartialComposition.Secret.Linear
