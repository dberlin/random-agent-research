module
public import CornerProducts

@[expose] public section
noncomputable section
namespace SliceCore.Corner
open Classical Module Submodule Filter

variable {K E T : Type} [Field K] [AddCommGroup E] [Module K E] {n : ℕ}

private theorem finite_generators (w : T → E) (u : Set T)
    [FiniteDimensional K (span K (Set.range w))] :
    ∃ A : Finset T, ↑A ⊆ u ∧ span K (w '' (A : Set T)) = span K (w '' u) := by
  let := Submodule.finiteDimensional_of_le (span_mono (R := K) (Set.image_subset_range w u))
  obtain ⟨B,hB,hspan⟩ := (fg_span_iff_fg_span_finset_subset (R := K) (w '' u)).mp
    (Module.Finite.iff_fg.mp inferInstance)
  choose t ht he using fun b : B => hB b.property
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact ht b
  have eq : w '' (↑(Finset.univ.image t) : Set T) = (B : Set E) := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
      rw [he b]
      exact b.property
    intro hx
    exact ⟨t ⟨x,hx⟩,Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩,he ⟨x,hx⟩⟩
  rw [eq,hspan]

/-- Any partial transversal of the previously chosen finite groups excludes
only a proper subspace. One generic restriction avoids all of them at once. -/
theorem finite_groups (f : Filter T) (v : T → Fin n → K) (hav : Avoids f v)
    (w : T → E) [FiniteDimensional K (span K (Set.range w))] (s : Set T)
    (stable : ∀ u ∈ f, span K (w '' (s ∩ u)) = span K (w '' s)) (k : ℕ) (hk : k ≤ n) :
    ∃ G : Fin k → Finset T,
      (∀ i, ↑(G i) ⊆ s ∧ span K (w '' (G i : Set T)) = span K (w '' s)) ∧
      ∀ a : Fin k → T, (∀ i, a i ∈ G i) → LinearIndependent K (v ∘ a) := by
  induction k with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun _ _ => linearIndependent_empty_type⟩
  | succ k ih =>
    obtain ⟨G,hG,ind⟩ := ih (by omega)
    let P (a : ∀ i, ↥(G i)) := span K (Set.range fun i => v (a i))
    let u := {t | ∀ a, v t ∉ P a}
    have hu : u ∈ f := by
      apply eventually_all.mpr
      intro a
      apply hav
      have bound : finrank K (P a) ≤ k := (finrank_range_le_card _).trans (Fintype.card_fin _).le
      intro e
      rw [e,finrank_top,finrank_pi,Fintype.card_fin] at bound
      omega
    obtain ⟨A,hA,eq⟩ := finite_generators (K := K) w (s ∩ u)
    refine ⟨Fin.cons A G, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hA.trans Set.inter_subset_left,eq.trans (stable u hu)⟩
      | succ i => simpa using hG i
    intro a ha
    have tail (i : Fin k) : a i.succ ∈ G i := by simpa using ha i.succ
    have fresh := (hA (show a 0 ∈ A from ha 0)).2 (fun i => ⟨_,tail i⟩)
    have hi := (ind (fun i => a i.succ) tail).finCons (x := v (a 0)) fresh
    convert hi using 1
    ext i
    cases i using Fin.cases <;> simp

#check finite_groups
#print axioms finite_groups
end SliceCore.Corner
