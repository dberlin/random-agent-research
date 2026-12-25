module

public import SlackProtectProfile

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Submodule
variable {I E : Type} [Field E] {X : I → Type} {s : I} {l : ℕ}
  {R : Set (Pattern I)} {T : (∀ i, X i) → E}

private theorem exhaustive (P : Pattern I) (B : Finset I) (hb : B ∈ P.parts)
    (S : Finset (Finset I)) (sub : S ⊆ P.parts)
    (cover : ∀ i ∉ B, ∃ C ∈ S, i ∈ C) : P.parts = insert B S := by
  refine Finset.Subset.antisymm ?_ (Finset.insert_subset hb sub)
  intro C hC
  obtain ⟨i,hi⟩ := P.nonempty _ hC
  by_cases h : i ∈ B
  · exact Finset.mem_insert.mpr (.inl ((P.unique i).unique ⟨hC,hi⟩ ⟨hb,h⟩))
  obtain ⟨D,hD,hd⟩ := cover i h
  exact Finset.mem_insert.mpr (.inr (((P.unique i).unique ⟨hC,hi⟩ ⟨sub hD,hd⟩).symm ▸ hD))

private theorem miss (P : Pattern I) {B C : Finset I} (hb : B ∈ P.parts)
    (hc : C ∈ P.parts) (ne : C ≠ B) (i : I) (hi : i ∈ C) : i ∉ B :=
  fun h => ne ((P.unique i).unique ⟨hc,hi⟩ ⟨hb,h⟩)

variable [Fintype I]

private theorem single_shape (P : Pattern I) (p : I) (hb : Finset.univ.erase p ∈ P.parts) :
    P.parts = {{p}, Finset.univ.erase p} := by
  obtain ⟨C,⟨hc,hp⟩,_⟩ := P.unique p
  have ne : C ≠ Finset.univ.erase p := by rintro rfl; simp at hp
  have eq : C = {p} := by
    ext i
    exact ⟨fun h => by simpa using miss P hb hc ne i h,
      fun h => (Finset.mem_singleton.mp h).symm ▸ hp⟩
  subst C
  rw [Finset.pair_comm]
  apply exhaustive P _ hb _ (by simpa using hc)
  intro i hi
  exact ⟨_, Finset.mem_singleton_self _, by simpa using hi⟩

private theorem pair_shape (P : Pattern I) (p q : I)
    (hb : (Finset.univ.erase p).erase q ∈ P.parts) : PairShape p q P := by
  obtain ⟨C,⟨hc,hp⟩,_⟩ := P.unique p
  obtain ⟨D,⟨hd,hq⟩,_⟩ := P.unique q
  have Csub (i) (hi : i ∈ C) : i = p ∨ i = q := by
    have h := miss P hb hc (by rintro rfl; simp at hp) i hi
    simp at h
    grind
  have Dsub (i) (hi : i ∈ D) : i = p ∨ i = q := by
    have h := miss P hb hd (by rintro rfl; simp at hq) i hi
    simp at h
    grind
  by_cases h : C = D
  · subst D
    have eq : C = {p,q} := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨Csub i, by rintro (rfl | rfl) <;> assumption⟩
    subst C
    left
    rw [Finset.pair_comm]
    apply exhaustive P _ hb _ (by simpa using hc)
    intro i hi
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    simp at hi ⊢
    grind
  · have eq : C = {p} := by
      ext i
      exact ⟨fun m => Finset.mem_singleton.mpr ((Csub i m).resolve_right
        (by rintro rfl; exact miss P hd hc h i m hq)), fun m => (Finset.mem_singleton.mp m).symm ▸ hp⟩
    have eq' : D = {q} := by
      ext i
      exact ⟨fun m => Finset.mem_singleton.mpr ((Dsub i m).resolve_left
        (by rintro rfl; exact miss P hc hd (Ne.symm h) i m hp)), fun m => (Finset.mem_singleton.mp m).symm ▸ hq⟩
    subst C D
    right
    rw [exhaustive P _ hb {{p},{q}} (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)) (by
      intro i hi
      by_cases e : i = p
      · exact ⟨{p}, by simp, by simp [e]⟩
      · exact ⟨{q}, by simp, by simpa [e] using hi⟩)]
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

variable (d : Supplied R T l) (B : Fin l → Finset I) (hb : ∀ j, B j ∈ (d.pat j).parts ∧ s ∈ B j)

/-- The system of a supplied realization at a chosen output axis. -/
def suppliedRows : RowSystem X E s l where
  block := B
  contains j := (hb j).2
  gen j x := ∏ C ∈ (d.pat j).parts.erase (B j), d.f j C x
  dep := by
    intro j x y e
    apply Finset.prod_congr rfl
    intro C hc
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hc
    exact d.dep j C mem x y fun i hi => e i (miss _ (hb j).1 mem ne i hi)

private theorem single_eq (p : I) (sp : s ≠ p) (x₀ : ∀ i, X i) :
    span E (Set.range (d.singles p x₀)) = (suppliedRows d B hb).singles p x₀ := by
  have ne : ({p} : Finset I) ≠ Finset.univ.erase p := by
    intro h
    exact Finset.notMem_erase p _ (h ▸ Finset.mem_singleton_self _)
  have eq (j) (h : B j = Finset.univ.erase p)
      (sh : (d.pat j).parts = {{p}, Finset.univ.erase p}) :
      singleGen p (d.f j) x₀ = fun a => (suppliedRows d B hb).gen j (Function.update x₀ p a) := by
    funext a
    simp [singleGen,suppliedRows,h,sh,Finset.erase_insert_of_ne ne]
  unfold RowSystem.singles
  apply congrArg (span E)
  ext u
  constructor
  · rintro ⟨⟨j,h⟩,rfl⟩
    unfold Supplied.single at h
    have m : Finset.univ.erase p ∈ (d.pat j).parts := by simp [h]
    have hB := ((d.pat j).unique s).unique (hb j) ⟨m,by simp [sp]⟩
    exact ⟨j,hB,eq j hB h⟩
  · rintro ⟨j,h,rfl⟩
    change B j = _ at h
    have sh := single_shape (d.pat j) p (h ▸ (hb j).1)
    exact ⟨⟨j,sh⟩,eq j h sh⟩

variable [Nonempty I] [∀ i, Fintype (X i)]

theorem supplied_qualifies (hr : R.Nonempty) (e : ℕ) (near : l ≤ rank hr T + e) :
    (suppliedRows d B hb).Qualifies e := by
  refine ⟨R, fun j p h => ⟨d.pat j, d.ok j, single_shape _ p (h ▸ (hb j).1)⟩, ?_⟩
  intro p q ne sp sq x₀
  obtain ⟨P,Q,hP,hQ,ker,price⟩ := d.quotient_tests ne sp sq x₀ hr e near
  have count := Fintype.card_le_of_injective (fun j : Subtype (d.pair p q) => j.val) Subtype.val_injective
  refine ⟨P,Q,_,inferInstance,d.pairs p q x₀, by simpa using count, ?_, hP.trans ?_, hQ.trans ?_,ker,price⟩
  · unfold RowSystem.pairs
    apply congrArg (span E)
    ext u
    constructor
    · rintro ⟨⟨j,h⟩, rfl⟩
      have m : (Finset.univ.erase p).erase q ∈ (d.pat j).parts := by
        rcases h with h | h <;> simp [h]
      have eq := ((d.pat j).unique s).unique (hb j) ⟨m,by simp [sp,sq]⟩
      exact ⟨j,eq,by funext a b; simp only [Supplied.pairs,pairGen,suppliedRows,eq]⟩
    · rintro ⟨j,h,rfl⟩
      change B j = _ at h
      exact ⟨⟨j,pair_shape _ p q (h ▸ (hb j).1)⟩,by funext a b; simp only [Supplied.pairs,pairGen,suppliedRows,h]⟩
  · exact single_eq d B hb p sp x₀
  · exact single_eq d B hb q sq x₀

#check supplied_qualifies
#print axioms supplied_qualifies
end SliceCore.Block.Rectangular.Slack
