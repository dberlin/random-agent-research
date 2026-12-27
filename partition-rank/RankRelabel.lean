module

public import RankDiagonal

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness

variable {I J E X F R : Type*} [Field F] [Zero R] {m : ℕ}
variable {T : (I → X) → F} {A B : I → Set X}

theorem Cost.relabel (h : Cost T m) (e : I ≃ J) : Cost (fun x => T (x ∘ e)) m := by
  induction h with
  | zero => exact Cost.zero
  | @term S f g hl hr hf hg =>
    obtain ⟨a,ha⟩ := hl
    obtain ⟨b,hb⟩ := hr
    refine Cost.term (S := e.symm ⁻¹' S) (f := fun x => f (x ∘ e)) (g := fun x => g (x ∘ e))
      ⟨e a,by simpa using ha⟩ ⟨e b,by simpa using hb⟩ ?_ ?_
    · intro x y eq; exact hf _ _ fun i hi => eq (e i) (by simpa using hi)
    · intro x y eq; exact hg _ _ fun i hi => eq (e i) (by simpa using hi)
  | add _ _ ih ig => exact ih.add ig
  | mono _ le ih => exact ih.mono le

theorem Fits.relabel (h : Fits T A m) (e : I ≃ J) :
    Fits (fun x => T (x ∘ e)) (A ∘ e.symm) m := by
  obtain ⟨U,hu,eq⟩ := h
  refine ⟨_,hu.relabel e,fun x hx => eq _ ?_⟩
  intro i; simpa using hx (e i)

theorem Completes.unlabel {l r : E → I} (e : I ≃ J)
    (h : Completes (e ∘ l) (e ∘ r) (fun x => T (x ∘ e)) m) : Completes l r T m := by
  obtain ⟨U,hu,eq⟩ := h
  refine ⟨_,hu.relabel e.symm,fun x hx => ?_⟩
  have hv : Valid (e ∘ l) (e ∘ r) (x ∘ e.symm) := fun a => by simpa using hx a
  rw [eq _ hv]; simp [Function.comp_def]

def pad (A : I → Set X) (T : (I → X) → R) (x : I → X) := if Accepts A x then T x else 0

theorem Cost.pad (h : Cost T m) (A : I → Set X) : Cost (PartitionRank.pad A T) m := by
  induction h with
  | zero =>
    rw [show PartitionRank.pad A (0 : (I → X) → F) = 0 by ext; simp [PartitionRank.pad]]
    exact Cost.zero
  | @term S f g hl hr hf hg =>
    let P (H : Set I) (x : I → X) := ∀ i ∈ H, x i ∈ A i
    let v (H : Set I) (u : (I → X) → F) (x : I → X) := if P H x then u x else 0
    have on (H : Set I) (u : (I → X) → F) (hu : On H u) : On H (v H u) := by
      intro x y eq
      have iff : P H x ↔ P H y := by
        constructor <;> intro h i hi <;> simpa only [eq i hi] using h i hi
      simp only [v,iff,hu x y eq]
    have e : PartitionRank.pad A (fun x => f x * g x) = fun x => v S f x * v Sᶜ g x := by
      funext x
      have iff : Accepts A x ↔ P S x ∧ P Sᶜ x := by
        refine ⟨fun hx => ⟨fun i _ => hx i,fun i _ => hx i⟩,fun h i => ?_⟩
        by_cases hi : i ∈ S
        · exact h.1 i hi
        · exact h.2 i hi
      by_cases a : P S x <;> by_cases b : P Sᶜ x <;> simp [PartitionRank.pad,v,iff,a,b]
    rw [e]
    exact Cost.term hl hr (on _ _ hf) (on _ _ hg)
  | @add U V m n _ _ ih ig =>
    rw [show PartitionRank.pad A (U+V) = PartitionRank.pad A U + PartitionRank.pad A V by
      ext x; by_cases h : Accepts A x <;> simp [PartitionRank.pad,h]]
    exact ih.add ig
  | mono _ le ih => exact ih.mono le

theorem Fits.pad (h : Fits T (fun i => A i ∩ B i) m) : Fits (PartitionRank.pad A T) B m := by
  obtain ⟨U,hu,eq⟩ := h
  refine ⟨_,hu.pad A,fun x hx => ?_⟩
  unfold PartitionRank.pad
  split
  next ha => exact eq _ (fun i => ⟨ha i,hx i⟩)
  next => rfl

theorem Fits.map {K : Type*} [Field K] (h : Fits T A m) (φ : F →+* K) :
    Fits (φ ∘ T) A m := by
  obtain ⟨U,hu,eq⟩ := h
  exact ⟨_,hu.map φ,fun x hx => congrArg φ (eq x hx)⟩

theorem label_pair [Fintype I] [Fintype J] (h : Fintype.card I = Fintype.card J)
    {i j : I} {a b : J} (hi : i ≠ j) (ha : a ≠ b) : ∃ e : I ≃ J, e i = a ∧ e j = b := by
  let f := Fintype.equivOfCardEq h
  let g := f.trans (Equiv.swap (f i) a)
  have gi : g i = a := by simp [g]
  have ne : a ≠ g j := by rw [← gi]; exact g.injective.ne hi
  refine ⟨g.trans (Equiv.swap (g j) b),?_,by simp⟩
  simp only [Equiv.trans_apply,gi,Equiv.swap_apply_of_ne_of_ne ne ha]

end PartitionRank
end
