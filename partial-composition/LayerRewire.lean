module

public import LayerOrder

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Ordering
open Finset
open scoped Classical
variable {n : ℕ} (e : Equiv.Perm (Fin n)) {J : Fin n → Type}

def undo (y : Blocks (domains e J)) : Blocks J :=
  Equiv.piCongrLeft (fun i => Cube (J i)) e y

lemma undo_apply (y : Blocks (domains e J)) (i : Fin n) : undo e y (e i) = y i :=
  Equiv.piCongrLeft_apply_apply (fun i => Cube (J i)) e y i

lemma roundtrip (y : Blocks (domains e J)) : rewire e (undo e y) = y :=
  funext (undo_apply e y)

lemma rewire_bit (a : Sigma (domains e J)) : Deg (blocks J).coord 1
    (fun x => (blocks (domains e J)).coord a (rewire e x)) :=
  Deg.var (x:=(blocks J).coord) ⟨e a.1,a.2⟩

lemma undo_bit (a : Sigma J) : Deg (blocks (domains e J)).coord 1
    (fun y => (blocks J).coord a (undo e y)) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,rfl⟩ := e.surjective i
  change Deg _ 1 (fun y => sgn (undo e y (e k) j))
  simp only [undo_apply]
  exact Deg.var (x:=(blocks (domains e J)).coord) ⟨k,j⟩

variable [∀ i, Fintype (J i)]

lemma congruent {F : Promise (Blocks J)} {G : Promise (Blocks (domains e J))}
    (same : ∀ x, G (rewire e x) = F x) :
    degree (blocks (domains e J)) G = degree (blocks J) F := by
  apply le_antisymm
  · obtain ⟨p,d,u,v⟩ := optimal (blocks J) F
    have h := d.subst (undo (J:=J) e) (undo_bit e)
    rw [mul_one] at h
    exact minimum (p := fun y => p (undo e y))
      ⟨h,fun y => u _,fun y b hy => v _ _ (by rw [← same,roundtrip,hy])⟩
  obtain ⟨p,d,u,v⟩ := optimal (blocks (domains e J)) G
  have h := d.subst (rewire (J:=J) e) (rewire_bit e)
  rw [mul_one] at h
  exact minimum (p := fun x => p (rewire e x))
    ⟨h,fun x => u _,fun x b hx => v _ _ ((same x).trans hx)⟩

private lemma pair_layered (a c : ℕ) (b : Bool) : Layered (twoLayers n a c b) := by
  intro x y h
  simp only [twoLayers,h]

/-- Every ordinary two-layer slice, not just its upper estimate, can
    be read in the original index order. -/
theorem same_pairs (f : Promise (Cube (Fin n))) (g : ∀ i, Promise (Cube (J i))) :
    pairDegree f (inputs e g) = pairDegree f g := by
  unfold pairDegree
  apply Finset.sup_congr rfl
  intro z _
  exact congruent e (ordinary e g (pair_layered z.1 z.2.1 z.2.2))

end PartialComposition.Weighted.Ordering
