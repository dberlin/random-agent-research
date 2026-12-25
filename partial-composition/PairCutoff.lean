module
public import TopEndpoint

@[expose] public section
namespace PartialComposition.Secret.Linear.Pairs
open Finset ParityPrice
open scoped Classical
noncomputable section
variable {J B : Type} [Fintype J] [DecidableEq J]

/-- The paired problem and pinned approximation have exactly the same
    feasible degree/error pairs, not just the same top-degree obstruction. -/
theorem paired_iff (c : Cube J → Bool)
    (flip : ∀ (y : Cube J) (i : J), c (fun j => if j = i then !(y j) else y j) = !(c y))
    (d : ℕ) (ε : ℝ) : paired B c d ε ↔ pinned J B d ε := by
  refine ⟨?_, lift c⟩
  rintro ⟨p,deg,err⟩
  refine pin c flip (fun y x => p (put y x)) ?_ ?_ (fun x ok y => err y x ok)
  · intro y
    have coord (a : (J × Bool) × B) :
        Deg (ordinary (J × B)).coord 1 (fun x => (ordinary _).coord a (put y x)) := by
      change Deg _ 1 (fun x => sgn (put y x a))
      by_cases e : a.1.2 = y a.1.1
      · simp only [put,ite_eq_left e]; exact Deg.constant _
      · simp only [put,ite_eq_right e]; exact Deg.var (x:=(ordinary (J × B)).coord) (a.1.1,a.2)
    have pull := deg.subst (put y) coord
    rwa [mul_one] at pull
  · intro x i full y
    apply congrArg p
    funext a
    by_cases h : a.1.1 = i
    · simp [put,h,full]
    · simp [put,h]

/-- Sharp cutoff on complementary AND pairs only. At equality a degree
    below the number of free bits already suffices. -/
theorem cutoff [Fintype B] [Nonempty J] [Nonempty B] (c : Cube J → Bool)
    (flip : ∀ (y : Cube J) (i : J), c (fun j => if j = i then !(y j) else y j) = !(c y))
    (ε : ℝ) : paired B c (Fintype.card J * Fintype.card B - 1) ε ↔
      1 ≤ ε * ((2:ℝ)^Fintype.card B - 1)^Fintype.card J := by
  rw [paired_iff c flip]
  exact ⟨fun h => necessary h (Nat.sub_lt (by positivity) (by decide)),attainable⟩

#check paired_iff
#print axioms paired_iff
#check cutoff
#print axioms cutoff
end
end PartialComposition.Secret.Linear.Pairs
