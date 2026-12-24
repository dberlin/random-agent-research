module

public import Band

@[expose] public section
namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section

variable {I K B : Type} [DecidableEq I] [DecidableEq K] [DecidableEq B]
  {f : Word I → Bool} {S x y z : Word I} {m n : ℕ}

/-- A physical segment uses only sites still at their original values. -/
def Segment (f : Word I → Bool) (S x y : Word I) (m : ℕ) : Prop :=
  ∃ q : List I, q.Nodup ∧ (∀ i ∈ q, x i = S i) ∧ walk x q = y ∧ m ≤ changes f x q

namespace Segment

theorem trans (h : Segment f S x y m) (g : Segment f S y z n) : Segment f S x z (m+n) := by
  obtain ⟨p,hp,fp,rfl,a⟩ := h
  obtain ⟨q,hq,fq,rfl,b⟩ := g
  have dis : p.Disjoint q := by
    intro i hi hj
    have eq := fq i hj
    rw [walk_at x hp,ite_eq_left hi,fp i hi] at eq
    cases h : S i <;> simp [h] at eq
  refine ⟨p ++ q,List.nodup_append.mpr ⟨hp,hq,?_⟩,?_,walk_append ..,?_⟩
  · rintro i hi _ hj rfl; exact dis hi hj
  · intro i hi
    rcases List.mem_append.mp hi with hit | hit
    · exact fp i hit
    · have eq := fq i hit
      rwa [walk_at x hp,ite_eq_right (fun h => dis h hit)] at eq
  · rw [changes_append]; exact Nat.add_le_add a b

theorem finish [Fintype I] (h : Segment f S S y m) : m ≤ W f S := by
  obtain ⟨p,hp,_,_,a⟩ := h
  exact a.trans (prefix_le f S hp)

theorem free [Fintype I] (fresh : ∀ i, x i ≠ y i → x i = S i) : Segment f S x y 0 :=
  ⟨route x y,route_unique ..,fun i hi => fresh i (route_mem.mp hi),route_walk ..,Nat.zero_le _⟩

/-- Carry a segment into a larger physical cube. Neither the original word
nor the unused exterior has to coincide with the current word off the image. -/
theorem lift (F : Word K → Bool) (T : Word K) (e : I ↪ K) (pack : Word I → Word K)
    (orig : ∀ i, T (e i) = S i) (read : ∀ v i, pack v (e i) = v i)
    (step : ∀ v i, flip (pack v) (e i) = pack (flip v i))
    (h : Segment (F ∘ pack) S x y m) : Segment F T (pack x) (pack y) m := by
  obtain ⟨p,hp,fresh,rfl,paid⟩ := h
  have execute (v : Word I) (q : List I) :
      walk (pack v) (q.map e) = pack (walk v q) ∧
      changes F (pack v) (q.map e) = changes (F ∘ pack) v q := by
    induction q generalizing v with
    | nil => exact ⟨rfl,rfl⟩
    | cons i q ih => simp only [List.map_cons,walk_cons,changes,step,Function.comp_apply,(ih (flip v i)).1,(ih (flip v i)).2,and_self]
  refine ⟨p.map e,hp.map e.injective,?_,(execute x p).1,by rwa [(execute x p).2]⟩
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  rw [read,orig,fresh i hi]

/-- Install the packet in its actual coordinates with the other buffers
frozen. Some of those buffers may already have been complemented. -/
theorem ambient {E : Type} (F : Word K → Bool) (w : I ⊕ E ≃ K) (u v : Word E)
    (h : Segment (fun z => F (Sum.elim z v ∘ w.symm)) S x y m) :
    Segment F (Sum.elim S u ∘ w.symm) (Sum.elim x v ∘ w.symm) (Sum.elim y v ∘ w.symm) m := by
  let e : I ↪ K := ⟨fun i => w (.inl i),w.injective.comp Sum.inl_injective⟩
  refine lift F (Sum.elim S u ∘ w.symm) e (fun z => Sum.elim z v ∘ w.symm)
    (fun i => by simp [e]) (fun z i => by simp [e]) ?_ h
  intro z i; funext j; obtain ⟨a,rfl⟩ := w.surjective j
  cases a <;> simp [e,flip]

/-- Keep the buffer fixed throughout the active flips. -/
private lemma fixed (F : Word (I ⊕ B) → Bool) (S : Word I) (b t : Word B)
    (h : Segment (fun v => F (Sum.elim v t)) S x y m) :
    Segment F (Sum.elim S b) (Sum.elim x t) (Sum.elim y t) m := by
  refine lift F (Sum.elim S b) (⟨Sum.inl,Sum.inl_injective⟩ : I ↪ I ⊕ B)
    (fun v => Sum.elim v t) (fun _ => rfl) (fun _ _ => rfl) ?_ h
  intro v i; funext j
  change flip (Sum.elim v t) (.inl i) j = _
  cases j <;> simp [flip]

/-- Move to the selected setting and then to the complement. The two buffer
routes consume disjoint sites, regardless of the selected setting. -/
theorem packet [Fintype I] [Fintype B] (F : Word (I ⊕ B) → Bool) (S : Word I) (b t : Word B)
    (h : Segment (fun v => F (Sum.elim v t)) S x y m) :
    Segment F (Sum.elim S b) (Sum.elim x b) (Sum.elim y (antipode b)) m := by
  have front : Segment F (Sum.elim S b) (Sum.elim x b) (Sum.elim x t) 0 := by
    apply free; intro i; cases i <;> simp
  have back : Segment F (Sum.elim S b) (Sum.elim y t) (Sum.elim y (antipode b)) 0 := by
    apply free; intro i
    cases i with
    | inl i => simp
    | inr i => cases ht : t i <;> cases hb : b i <;> simp [antipode,ht,hb]
  simpa only [zero_add,add_zero] using (front.trans (fixed F S b t h)).trans back

/-- On failure perform the same active flips without using a sampled tag.
The endpoint and the sites still available to subsequent packets are unchanged. -/
theorem fallback [Fintype I] [Fintype B] (F : Word (I ⊕ B) → Bool) (S : Word I) (b : Word B)
    (h : Segment f S x y m) :
    Segment F (Sum.elim S b) (Sum.elim x b) (Sum.elim y (antipode b)) 0 := by
  obtain ⟨q,nd,fresh,eq,_⟩ := h
  exact packet F S b b ⟨q,nd,fresh,eq,Nat.zero_le _⟩

end Segment
end
end GeodesicConsensus
