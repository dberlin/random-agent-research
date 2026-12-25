module
public import CubeDegree

@[expose] public section
namespace PartialComposition.Secret.Linear.Pairs
open Finset
open scoped Classical
noncomputable section
variable {J B : Type}

/-- One full rail per pair. The bits on the opposite rail are `x`. -/
def put (y : Cube J) (x : Cube (J × B)) : Cube ((J × Bool) × B) :=
  fun a => if a.1.2 = y a.1.1 then true else x (a.1.1,a.2)

def broken (x : Cube (J × B)) := ∀ i, ¬ ∀ b, x (i,b) = true

def paired (B : Type) (c : Cube J → Bool) (d : ℕ) (ε : ℝ) : Prop :=
  ∃ p, Deg (ordinary ((J × Bool) × B)).coord d p ∧
    ∀ y x, broken x → |p (put y x) - sgn (c y)| ≤ ε

/-- A pinned polynomial must vanish exactly, not just approximately,
    whenever there is an all-ones block. -/
def pinned (J B : Type) (d : ℕ) (ε : ℝ) : Prop :=
  ∃ q, Deg (ordinary (J × B)).coord d q ∧ (∀ x, broken x → |q x - 1| ≤ ε) ∧
    ∀ x, ¬ broken x → q x = 0

private def other (y : Cube J) (a : Cube ((J × Bool) × B)) : Cube (J × B) :=
  fun ib => a ((ib.1,!(y ib.1)),ib.2)

/-- Sum over choices of the rail to inspect. Exactly one summand survives
    on a legal assignment, so the inverse has no loss in degree or error. -/
theorem lift [Fintype J] {d : ℕ} {ε : ℝ} (c : Cube J → Bool) (h : pinned J B d ε) :
    paired B c d ε := by
  obtain ⟨q,dq,near,zero⟩ := h
  let f (y : Cube J) (a : Cube ((J × Bool) × B)) := sgn (c y) * q (other y a)
  refine ⟨_, Deg.sum univ f ?_, ?_⟩
  · intro y _
    have pull := dq.subst (y:=(ordinary ((J × Bool) × B)).coord) (a:=1) (other y)
      (fun ib => Deg.var (x:=(ordinary ((J × Bool) × B)).coord) ((ib.1,!(y ib.1)),ib.2))
    rw [mul_one] at pull
    exact pull.smul _
  intro y x good
  change |(∑ z, f z (put y x)) - sgn (c y)| ≤ ε
  rw [sum_eq_single y]
  · have eq : other y (put y x) = x := by funext a; simp [other,put]
    unfold f
    rw [eq,← mul_sub_one,abs_mul,abs_sgn,one_mul]
    exact near _ good
  · intro z _ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have full : ¬ broken (other z (put y x)) := by
      intro bad
      apply bad i
      intro b
      have e : (!(z i)) = y i := (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ hi
      simp [other,put,e]
    simp [f,zero _ full]
  · simp

#check lift
#print axioms lift
end
end PartialComposition.Secret.Linear.Pairs
