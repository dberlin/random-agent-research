module

public import MultiAnchorFrame

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Finset Matrix

variable {I W F : Type*} {n : I → ℕ} [Field F] [Fintype W] [DecidableEq W] [DecidableEq I]
    {s : Finset I} {i : I} {T : Tensor n W F} {P : Matrix W W F}

/-- Once pair `i` has been read in a fixed orientation, every one of its
joint spectral masks remains diagonal for every cut of the other pairs. -/
theorem Ready.split (hi : i ∉ s) (h : Ready T (insert i s) P) (z : Fin (n i) → Bool) :
    ∃ (B : Frame W F) (S : Finset W) (f : W → Fin (n i) → F), P = mask B S ∧
      (∀ x y, Side z true x → Side z false y → axis T i x y = B.op (fun l => value f x l * value f y l)) ∧
      ∀ q : Pat S f, Ready T s (mask B (part S f q)) := by
  let cut := fun a : Cut n => Function.update a i z
  let a : Cut n := fun _ _ => false
  obtain ⟨B,S,e,d⟩ := h (cut a)
  obtain ⟨f,hf⟩ := d i (mem_insert_self _ _)
  simp only [cut,Function.update_self] at hf
  refine ⟨B,S,f,e,hf,?_⟩
  intro q b
  obtain ⟨B',S',e',d'⟩ := h (cut b)
  obtain ⟨f',hf'⟩ := d' i (mem_insert_self _ _)
  simp only [cut,Function.update_self] at hf'
  refine ⟨B',S'.filter (fun l => f' l = q.val),?_,?_⟩
  · unfold part
    refine mask_refine B B' S S' f f' (e.symm.trans e') ?_ q.val
    intro j
    cases hj : z j
    · simpa only [value,one_mul] using (hf none (some j) trivial hj).symm.trans
        (hf' none (some j) trivial hj)
    · simpa only [value,mul_one] using (hf (some j) none hj trivial).symm.trans
        (hf' (some j) none hj trivial)
  · intro j hj
    have ne : j ≠ i := fun h => hi (h ▸ hj)
    simpa only [cut,Function.update_of_ne ne] using d' j (mem_insert_of_mem hj)

end Anchor.Multi
end
