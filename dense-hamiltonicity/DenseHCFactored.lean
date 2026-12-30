module

public import DenseHCLayout

@[expose] public section

namespace DenseHC.Layout
open Sum Masks

abbrev Wires (M T R B : Type) := (Unit ⊕ B) ⊕ Arm M T R ⊕ Arm M T R

variable {I M T R B : Type} (l : Layout I B M T R)

def zero : Wires M T R B := inl (inl ())
def word (h : B) : Wires M T R B := inl (inr h)
def larm (j : Arm M T R) : Wires M T R B := inr (inl j)
def rarm (j : Arm M T R) : Wires M T R B := inr (inr j)

def Okay (x : Wires M T R B → Bool) : Prop :=
  (x zero = false ∧ l.Read x larm zero word) ∧ l.Read x rarm zero word ∧
    ∃ f, x (larm (inl f)) = true ∧ x (rarm (inl f)) = false

def outputs : Packing.Side (M × R) ⊕ Packing.Side (M × R) → Wires M T R B × Bool :=
  Sum.elim (output larm) (output rarm)

theorem different_iff {x : Wires M T R B → Bool} {i j : I} {z : B → Bool}
    (hl : l.Represents x larm z i) (hr : l.Represents x rarm z j) :
    (∃ f, x (larm (inl f)) = true ∧ x (rarm (inl f)) = false) ↔ i ≠ j := by
  rw [←l.flag_diff i j]
  apply exists_congr
  intro f
  rw [←hl.1,←hr.1]
  cases x (rarm (inl f)) <;> simp

noncomputable def write (i j : I) (z : B → Bool) : Wires M T R B → Bool :=
  Sum.elim (Sum.elim (fun _ => false) z) (Sum.elim (l.writeArm i z) (l.writeArm j z))

theorem left_written (i j : I) (z : B → Bool) : l.Represents (l.write i j z) larm z i := by
  refine ⟨(l.written i z).1,?_⟩
  rintro (v|v)
  · exact (l.written i z).2 (inl v)
  · exact (l.written i z).2 (inr v)

theorem right_written (i j : I) (z : B → Bool) : l.Represents (l.write i j z) rarm z j := by
  refine ⟨(l.written j z).1,?_⟩
  rintro (v|v)
  · exact (l.written j z).2 (inl v)
  · exact (l.written j z).2 (inr v)

theorem write_ok {i j : I} (h : i ≠ j) (z : B → Bool) : l.Okay (l.write i j z) := by
  have hl : l.Represents (l.write i j z) larm z i := l.left_written i j z
  have hr : l.Represents (l.write i j z) rarm z j := l.right_written i j z
  exact ⟨⟨rfl,(l.read_iff (l.write i j z) larm (zero := zero) rfl word).mpr ⟨i,hl⟩⟩,
    (l.read_iff (l.write i j z) rarm (zero := zero) rfl word).mpr ⟨j,hr⟩,(l.different_iff hl hr).mpr h⟩

def testGraph (y : I × B → Bool) := beside (l.pack.enter y) (l.pack.enter y)

theorem testGraph_sub (y : I × B → Bool) : ∀ u v,
    l.testGraph y u v → beside l.pack.ret l.pack.ret u v := by
  rintro (u|u) (v|v) h
  · exact l.pack.enter_sub y u v h
  · exact False.elim h
  · exact False.elim h
  · exact l.pack.enter_sub y u v h

theorem test_both (y : I × B → Bool) {x : Wires M T R B → Bool} {i j : I} {z : B → Bool}
    (hl : l.Represents x larm z i) (hr : l.Represents x rarm z j) :
    Routing (l.testGraph y) (fun s => Lit x (outputs s)) ↔
      (fun h => y (i,h)) = z ∧ (fun h => y (j,h)) = z := by
  have ha : (fun s => Lit x (outputs s)) = Sum.elim (l.pack.select i z) (l.pack.select j z) := by
    funext s
    cases s with
    | inl v => exact propext (hl.2 v)
    | inr v => exact propext (hr.2 v)
  rw [ha]
  unfold testGraph
  rw [routing_beside,Packing.routing_test,Packing.routing_test,Packing.test_iff,Packing.test_iff]

theorem test_iff (y : I × B → Bool) :
    (∃ x, l.Okay x ∧ Routing (l.testGraph y) (fun s => Lit x (outputs s))) ↔ ¬ Distinct y := by
  constructor
  · rintro ⟨x,⟨⟨hz,hl⟩,hr,hd⟩,hw⟩ h
    obtain ⟨i,hi⟩ := (l.read_iff x larm hz word).mp hl
    obtain ⟨j,hj⟩ := (l.read_iff x rarm hz word).mp hr
    obtain ⟨h1,h2⟩ := (l.test_both y hi hj).mp hw
    exact (l.different_iff hi hj).mp hd (h (h1.trans h2.symm))
  · intro h
    by_contra hn
    apply h
    intro i j he
    by_contra ne
    let z := fun b => y (i,b)
    have hl : l.Represents (l.write i j z) larm z i := l.left_written i j z
    have hr : l.Represents (l.write i j z) rarm z j := l.right_written i j z
    exact hn ⟨_,l.write_ok ne z,(l.test_both y hl hr).mpr ⟨rfl,he.symm⟩⟩

variable [Fintype M] [Fintype T] [Fintype R] [Fintype B]

def budget (M T R B : Type) [Fintype M] [Fintype T] [Fintype R] [Fintype B] :=
  let d := decodeCost M T R B
  (Fintype.card Unit + Fintype.card Unit + (d+d)) + ((d+d) + diffCost (Flag M T))

theorem encoded : Encoded l.Okay (budget M T R B) := by
  have h : Encoded (fun x : Wires M T R B → Bool => x zero = false)
      (Fintype.card Unit + Fintype.card Unit) := by
    apply (Encoded.raw (fun _ : Unit => ()) (fun _ => ((zero : Wires M T R B),false))).congr
    intro x
    constructor
    · intro h
      exact (h ()).exists.choose_spec.2
    · exact fun hx _ => ⟨(),⟨Subsingleton.elim _ _,hx⟩,fun _ _ => Subsingleton.elim _ _⟩
  exact (h.combine (l.read_encoded larm zero word)).combine
    ((l.read_encoded rarm zero word).combine (different (fun f => larm (inl f)) (fun f => rarm (inl f))))

end DenseHC.Layout
