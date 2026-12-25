module
public import ExactRails

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset Unbounded
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

private def allBits (B : Type) : Promise (Cube B) :=
  fun x => some (decide (∀ j, x j = true))

private theorem allBits_degree : udeg (ordinary B) (allBits B) 0 = Fintype.card B := by
  refine le_antisymm (udeg_le (close_label _ _ le_rfl)) ?_
  by_contra! small
  obtain ⟨p,hp,ep⟩ := udeg_spec (ordinary B) (allBits B) (le_refl (0 : ℝ))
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
  have val (x : Cube B) : p x = sgn (decide (∀ j, x j = true)) :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (ep x _ (by simp [allBits])))
  let t : Cube B := fun _ => true
  rw [sum_eq_single t] at cancel
  · have ht : ∀ j, t j = true := fun _ => rfl
    rw [val t, decide_eq_true ht] at cancel
    cases h : color t <;> norm_num [h,sgn] at cancel
  · intro x _ ne
    have h : ¬ ∀ j, x j = true := fun he => ne (funext he)
    simp [val,h,sgn]
  · simp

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
  let J := fun _ : A => B
  let g : (i : A) → Promise (Cube (J i)) := fun _ => allBits B
  have eq (x : Blocks J) : composition f g x = andLift B f (fun ij => x ij.1 ij.2) :=
    by
      unfold andLift
      apply Spectral.complete_value
      intro i
      rfl
  rw [← allBits_degree (B:=B), ← exact_composition f (allBits B) nf ng]
  apply le_antisymm
  · obtain ⟨p,hp,ep⟩ := udeg_spec (blocks J) (composition f g) (le_refl (0 : ℝ))
    refine udeg_le ⟨joint_deg hp,fun x b hx => ep (fun i j => x (i,j)) b ?_⟩
    rw [eq]; exact hx
  · obtain ⟨p,hp,ep⟩ := udeg_spec (ordinary (A × B)) (andLift B f) (le_refl (0 : ℝ))
    have d := hp.subst (y:=(blocks J).coord) (a:=1) (fun x ij => x ij.1 ij.2)
      (fun ij => Deg.var (x:=(blocks J).coord) ⟨ij.1,ij.2⟩)
    rw [mul_one] at d
    refine udeg_le ⟨d,fun x b hx => ep _ b ?_⟩
    exact (eq x).symm.trans hx

#check andLift_exact
#print axioms andLift_exact
end
end PartialComposition.Secret.Linear
