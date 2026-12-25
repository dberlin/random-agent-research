module
public import HarmonicLower
@[expose] public section
namespace PartialComposition.Unbounded
open Finset
open scoped Classical
noncomputable section

private theorem bounded_card {I : Type} [Fintype I] (f : Promise (Cube I)) :
    bdeg f ≤ Fintype.card I := by
  obtain ⟨p,_,bound,good⟩ := optimal (ordinary I) f
  exact minimum (p:=p) ⟨exactDegree _ p,bound,good⟩

/-- No totality or global boundedness hypothesis. The loss in either direction
is at most an absolute constant times the reciprocal density. -/
theorem linear_outer (K : ℕ) : ∃ C : ℕ, 0 < C ∧
    ∀ (I B : Type) [Fintype I] [Fintype B] (f : Promise (Cube I)) (g : Promise (Cube B)),
    Fintype.card I ≤ K * udeg (ordinary I) f (1/3) →
    udeg (ordinary I) f (1/3) * udeg (ordinary B) g (1/3) ≤
      C * udeg (blocks fun _ : I => B) (composition f fun _ => g) (1/3) ∧
    udeg (blocks fun _ : I => B) (composition f fun _ => g) (1/3) ≤
      C * (udeg (ordinary I) f (1/3) * udeg (ordinary B) g (1/3)) := by
  obtain ⟨U,_,upper⟩ := unbounded_upper
  refine ⟨848640*K+1+U*K,by positivity,?_⟩
  intro I B _ _ f g dense
  set a := udeg (ordinary I) f (1/3)
  set b := udeg (ordinary B) g (1/3)
  set D := udeg (blocks fun _ : I => B) (composition f fun _ => g) (1/3)
  constructor
  · rcases Nat.eq_zero_or_pos a with ha|ha
    · rw [ha,zero_mul]; exact Nat.zero_le _
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      a * (a * b) = a^2 * b := by ring
      _ ≤ 848640 * D * Fintype.card I := quadratic_outer f g
      _ ≤ 848640 * D * (K*a) := Nat.mul_le_mul_left _ dense
      _ = a * (848640*K * D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  · apply (upper I (fun _ => B) f (fun _ => g)).trans
    calc
      _ ≤ U * (K * a) * b := Nat.mul_le_mul (Nat.mul_le_mul_left U ((bounded_card f).trans dense))
          (Finset.sup_le fun _ _ => le_rfl)
      _ = U * K * (a * b) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)

#check linear_outer
#print axioms linear_outer
end
end PartialComposition.Unbounded
