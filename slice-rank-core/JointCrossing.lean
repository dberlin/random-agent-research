module

public import JointKeys

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m H : ℕ} {V K : Type} [Fintype V]
  {I : Finset (Fin m)} {idx : Fin m → V → ℕ}

/-- Split the low axes according to the generator's fixed and free coordinates.
The multiplier sees only the free coordinates of the high setting. -/
def crossing (p : Initial idx I H) (b : V) (D : Finset (Fin m)) (g : Table (Fin m) V K) :
    Crossing K (Row I V) (Fin (p.h+1) → Fin H) where
  R := {a : {a // a ∈ I} // a.val ∉ D} → V
  S := {a : {a // a ∈ I} // a.val ∈ D} → V
  B := Col I V
  join := (Equiv.prodComm _ _).trans
    (Equiv.piEquivPiSubtypeProd (fun a : {a // a ∈ I} => a.val ∈ D) (fun _ => V)).symm
  setting y a := if a.val ∈ D then p.place y a else b
  weight y r := g (combine I (fun a => if h : a.val ∉ D then r ⟨a,h⟩ else b) (p.place y))

theorem crossing_physical (p : Initial idx I H) (b : V) (D : Finset (Fin m))
    (g : Table (Fin m) V K) : ∃ S, Physical (crossing p b D g) S := by
  refine ⟨I ∩ D, inter_subset_left, ?_⟩
  intro r s r' s' a
  have join (u : (crossing p b D g).R) (v : (crossing p b D g).S) :
      (crossing p b D g).join (u,v) a =
        if h : a.val ∈ D then v ⟨a,h⟩ else u ⟨a,h⟩ := rfl
  by_cases ha : a.val ∈ D <;> simp [join, a.property, ha]

theorem crossing_omit (p : Initial idx I H) (b : V) (D : Finset (Fin m))
    (g : Table (Fin m) V K) (hn : ¬Local I D) :
    ∃ i, ∀ y a, (crossing p b D g).setting (Function.update y i a) =
      (crossing p b D g).setting y := by
  obtain ⟨j,hj⟩ := not_forall.mp hn
  obtain ⟨hjI,hjD⟩ := not_imp.mp hj
  obtain ⟨i,hi⟩ := p.vary ⟨j,hjI⟩
  refine ⟨i, ?_⟩
  intro y a
  funext k
  by_cases hk : k.val ∈ D
  · have ne : k ≠ ⟨j,hjI⟩ := by rintro rfl; exact hjD hk
    simp [crossing, hk, hi y a k ne]
  · simp [crossing, hk]

theorem crossing_term [Field K] {D : Finset (Fin m)} (p : Initial idx I H) (b : V)
    (g u : Table (Fin m) V K) (hg : On (univ \ D) g) (hu : On D u) :
    ∃ w, ∀ y x, (crossing p b D g).term w y x =
      g (combine I x (p.place y)) * u (combine I x (p.place y)) := by
  refine ⟨fun z s => u (combine I (fun a => if h : a.val ∈ D then s ⟨a,h⟩ else b) z), ?_⟩
  intro y x
  unfold Crossing.term
  apply congrArg₂ (· * ·)
  · apply hg
    intro a ha
    have hd := (mem_sdiff.mp ha).2
    by_cases hi : a ∈ I <;> simp [crossing, combine, stitch, hi, hd]
    rfl
  · apply hu
    intro a ha
    by_cases hi : a ∈ I <;> simp [crossing, combine, stitch, hi, ha]
    rfl

#check crossing
#check crossing_physical
#print axioms crossing_physical
#check crossing_omit
#print axioms crossing_omit
#check crossing_term
#print axioms crossing_term

end SliceCore.Block.Joint
