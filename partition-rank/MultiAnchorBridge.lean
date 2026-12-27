module

public import MultiAnchorModel

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset

variable {F W : Type*} [Field F] [Fintype W] [DecidableEq W] {m : ℕ}

def singlePair (T : Array (Fin m) W F) : Tensor (fun _ : Unit => m) W F :=
  fun p => T (p.1 ()) (p.2 ())

/-- On a normalized one-pair slice the arbitrary-box definition agrees
with the maximal rectangle definition in `AnchorBasis`. -/
theorem single_iff (T : Array (Fin m) W F) : Anchored T ↔ T none none = 1 ∧ Full (singlePair T) := by
  constructor
  · intro h
    refine ⟨h.one,by simp [singlePair,base,h.one],?_⟩
    apply Nat.find_min' _
    rw [boxes_iff]
    intro z
    obtain ⟨a,b,c,d,e⟩ := h.boxes (z ())
    apply Presents.of_index (fun l : W => ⟨fun _ => a l,fun _ => b l,c l,d l⟩)
    intro p hp u v
    simpa [Term.eval,singlePair] using e _ _ (hp ()).1 (hp ()).2 u v
  rintro ⟨one,h⟩
  refine ⟨one,?_⟩
  intro z
  have box := (boxes_iff _).mp (disjoint_spec (singlePair T)) (fun _ => z)
  rw [h.eq] at box
  obtain ⟨w,e⟩ := box
  let q := Fintype.equivFin W
  refine ⟨fun l => (w (q l)).a (),fun l => (w (q l)).b (),fun l => (w (q l)).c,
    fun l => (w (q l)).d,?_⟩
  intro x y hx hy u v
  have eq := e (fun _ => x,fun _ => y) (fun _ => ⟨hx,hy⟩) u v
  rw [← Equiv.sum_comp q] at eq
  simpa [Term.eval,singlePair] using eq

omit [DecidableEq W] [Fintype W] in
theorem single_essential (T : Array (Fin m) W F) (t : ℕ) :
    Presents (singlePair T) clear t ↔ ∃ U, Price U t ∧ ∀ x y, Spec x y → U x y = T x y := by
  constructor
  · rintro ⟨w,e⟩
    let U : Array (Fin m) W F := fun x y => Matrix.of fun u v =>
      ∑ l, (w l).a () x * (w l).b () y * (w l).c u * (w l).d v
    refine ⟨U,⟨fun l => (w l).a (),fun l => (w l).b (),fun l => (w l).c,fun l => (w l).d,
      fun _ _ _ _ => rfl⟩,?_⟩
    intro x y h; ext u v
    simpa [Term.eval,singlePair,U] using (e (fun _ => x,fun _ => y) (fun _ => h) u v).symm
  rintro ⟨U,⟨a,b,c,d,e⟩,h⟩
  refine ⟨fun l => ⟨fun _ => a l,fun _ => b l,c l,d l⟩,?_⟩
  intro p hp u v
  simp [singlePair,← h _ _ (hp ()),e,Term.eval]

end Anchor.Multi
end
