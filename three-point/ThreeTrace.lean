module
public import ThreeGeometry

@[expose] public section
namespace ThreePoint
open scoped Classical
noncomputable section
variable {I : Type}

/-- All three nonconstant truth columns, including intermediate wires, up to sign. -/
def HasType (L : List (Gate I)) (x y z : Point I) : Prop :=
  ∃ f, Avail L f ∧ f x ≠ f y ∧ f y = f z

def Rich (L : List (Gate I)) (x y z : Point I) : Prop :=
  HasType L x y z ∧ HasType L y z x ∧ HasType L z x y

def varying (x y z : Point I) (L : List (Gate I)) : ℕ :=
  (L.filter fun g => decide (¬ (g.val x = g.val y ∧ g.val y = g.val z))).length

/-- No direct use of either sign of the indicated primary. -/
def Avoids (i : I) (L : List (Gate I)) : Prop :=
  ∀ g ∈ L, ¬ Signed g.left (input i) ∧ ¬ Signed g.right (input i)

def Single (L : List (Gate I)) (i : I) : Prop :=
  ∃ P g Q, L = P ++ g :: Q ∧ Avoids i P ∧ Avoids i Q ∧
    ((Signed g.left (input i) ∧ ¬ Signed g.right (input i)) ∨
     (Signed g.right (input i) ∧ ¬ Signed g.left (input i)))

/-- The trace is transported by identifying corresponding accepting rows. -/
theorem rich_transfer {J : Type} {L : List (Gate I)} {M : List (Gate J)}
    {x y z : Point I} {a b c : Point J} (h : Rich L x y z)
    (sim : ∀ f, Avail L f → ∃ g, Avail M g ∧ g a = f x ∧ g b = f y ∧ g c = f z) :
    Rich M a b c := by
  obtain ⟨⟨f,hf,u,v⟩,⟨g,hg,r,s⟩,⟨k,hk,p,q⟩⟩ := h
  obtain ⟨f',af,fx,fy,fz⟩ := sim f hf
  obtain ⟨g',ag,gx,gy,gz⟩ := sim g hg
  obtain ⟨k',ak,kx,ky,kz⟩ := sim k hk
  exact ⟨⟨f',af,by rwa [fx,fy],by rwa [fy,fz]⟩,
    ⟨g',ag,by rwa [gy,gz],by rwa [gz,gx]⟩,⟨k',ak,by rwa [kz,kx],by rwa [kx,ky]⟩⟩

#check Single
#print axioms rich_transfer
end
end ThreePoint
