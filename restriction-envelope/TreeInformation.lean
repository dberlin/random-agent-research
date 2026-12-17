import TreeMarginals

/-! The noise comparison uses only chain rules and conditional subadditivity.
Each observation contains the frozen coordinates, so their union does too
provided the collection is nonempty. -/
noncomputable section
namespace RestrictionEnvelope.Tree
open Finset Real
open scoped Classical
variable {Ω α β ι κ σ : Type} [Fintype Ω]

private theorem condition_refine (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → σ) (hp : ∀ x, 0 ≤ p x) (hz : ∀ x y, X x = X y → Z x = Z y) :
    conditionalEntropy p Y X ≤ conditionalEntropy p Y Z := by
  have eq : conditionalEntropy p Y X = conditionalEntropy p Y (fun x => (Z x,X x)) :=
    conditionalEntropy_equiv p _ _ _ _ (by simp) (by simp only [Prod.mk.injEq]; exact fun x y => ⟨fun h => ⟨hz x y h,h⟩,And.right⟩)
  rw [eq]
  exact conditionalEntropy_coarsen p Y (fun x => (Z x,X x)) Prod.fst hp

private theorem difference (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → σ) (hz : ∀ x y, X x = X y → Z x = Z y) :
    conditionalEntropy p Z Y = conditionalEntropy p Y Z - conditionalEntropy p X Z +
      (conditionalEntropy p X Y - conditionalEntropy p Y X) := by
  have eq : entropy p (fun x => (Z x,X x)) = entropy p X :=
    conditionalEntropy_equiv p _ _ _ _ (by simp only [Prod.mk.injEq]; exact fun x y => ⟨And.right,fun h => ⟨hz x y h,h⟩⟩) (by simp)
  have swap (L : Ω → σ) : entropy p L + conditionalEntropy p Y L =
      entropy p Y + conditionalEntropy p L Y := by
    rw [← entropy_chain,← entropy_chain]
    exact conditionalEntropy_equiv p _ _ _ _ (by simp [and_comm]) (by simp)
  have xy : entropy p X + conditionalEntropy p Y X = entropy p Y + conditionalEntropy p X Y := by
    rw [← entropy_chain,← entropy_chain]
    exact conditionalEntropy_equiv p _ _ _ _ (by simp [and_comm]) (by simp)
  rw [entropy_chain] at eq
  linarith only [eq,swap Z,xy]

/-- Subadditivity costs at most one reverse-minus-forward correction per piece.
The exact number of corrections is the number of pieces minus one. -/
theorem information (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β)
    (Z : κ → Ω → σ) (C : Finset κ) (hp : ∀ x, 0 ≤ p x) (hc : C.Nonempty)
    (hz : ∀ i x y, X x = X y → Z i x = Z i y) {s : ℝ}
    (hs : 0 ≤ s) (hr : conditionalEntropy p X Y - conditionalEntropy p Y X ≤ s) :
    conditionalEntropy p Y X ≤ conditionalEntropy p X (labelTuple Z C) +
      ∑ i ∈ C, (conditionalEntropy p Y (Z i) - conditionalEntropy p X (Z i) + s) := by
  let W := labelTuple Z C
  have hw : ∀ x y, X x = X y → W x = W y := fun x y h =>
    (labelTuple_eq_iff Z C x y).mpr fun i _ => hz i x y h
  have h := conditionalEntropy_tuple_le_sum p Z Y hp C
  rw [difference p X Y _ hw] at h
  simp_rw [fun i => difference p X Y (Z i) (hz i)] at h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h ⊢
  have h1 : (1:ℝ) ≤ C.card := by exact_mod_cast card_pos.mpr hc
  have h2 := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h1)
  linarith only [h,h2,condition_refine p X Y W hp hw,hs]

private theorem first_entropy [Fintype β] (p : Ω × β → ℝ) (w : Ω → ℝ)
    (hp : ∀ x, ∑ y, p (x,y) = w x) (X : Ω → α) (Z : Ω → σ) :
    conditionalEntropy p (fun z => X z.1) (fun z => Z z.1) = conditionalEntropy w X Z := by
  have mass {δ : Type} (f : Ω → δ) (a : δ) :
      fibreMass p (fun z => f z.1) a = fibreMass w f a := by
    unfold fibreMass
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    by_cases h : f x = a <;> simp [h,hp]
  unfold conditionalEntropy
  rw [Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro x _
  simp only [mass Z, mass (fun x => (Z x,X x)),← sum_mul,hp]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (w : Ω → ℝ) (X : Ω → ι → Bool) (L : κ → Ω → α)

/-- One fixed live set; the channel depends on the full input word, not on
which representative of its probability fibre was sampled. -/
theorem merge_at (C : Finset (Finset κ)) (F : Finset ι)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (hl : ∀ i x y, X x = X y → L i x = L i y) (hc : C.Nonempty)
    {γ η : ℝ} (hg : 0 < γ) (hg' : γ < 1) (he : 0 < η) (he' : η ≤ 1)
    (hh : γ*η ≤ 1/2)
    (slack : ∀ v n : ℝ, 0 ≤ v → 0 ≤ n → 0 ≤ v*γ*(-logTwo (γ*η)) + 2*γ*η*n - v*binary γ) :
    let v := volume w (allowed w X L C F)
    v*binary γ ≤ residualEntropy w X (labelTuple L (C.biUnion id)) F +
      ∑ I ∈ C, (liveMarginals w X (labelTuple L I) F - residualEntropy w X (labelTuple L I) F +
        (γ*v*logTwo 3 + (v*γ*(-logTwo (γ*η)) + 2*γ*η*F.card - v*binary γ))) := by
  let J := allowed w X L C F
  let p := outputLaw w X J γ
  let O := fun (I : Finset κ) (z : Ω × (ι → Bool)) => observation X (labelTuple L I) F z.1
  let Z := fun (I : Finset κ) (z : Ω × (ι → Bool)) =>
    (⟨I,O I z⟩ : Σ I : Finset κ, (↥I → α) × (ι → Bool))
  have zeq (I : Finset κ) (a b : Ω × (ι → Bool)) : Z I a = Z I b ↔ O I a = O I b := by
    simp [Z]
  have cond {β : Type} (B : Ω × (ι → Bool) → β) (I : Finset κ) :
      conditionalEntropy p B (Z I) = conditionalEntropy p B (O I) :=
    conditionalEntropy_equiv _ _ _ _ _ (by simp) (zeq I)
  have zob (I : Finset κ) (x y : Ω) (h : X x = X y) :
      observation X (labelTuple L I) F x = observation X (labelTuple L I) F y := by
    simp only [observation,Prod.mk.injEq,labelTuple_eq_iff,h,and_true]
    exact fun i _ => hl i x y h
  have hJ : ∀ x y, X x = X y → J x = J y := by
    intro x y h
    ext i
    unfold J allowed
    rw [mem_filter,mem_filter]
    simp only [Own,posterior,fun I => zob I x y h]
  have hsub : ∀ x, J x ⊆ F := fun _ => filter_subset _ _
  have hv : 0 ≤ volume w J := sum_nonneg fun x _ => mul_nonneg (hw x) (by positivity)
  have hf := outputLaw_forward w X J hw hg hg' hJ
  have hr := outputLaw_reverse w X J F hw hs hg hg' hsub he he' hh
  have h := information p (fun z => X z.1) Prod.snd Z C
    (outputLaw_nonneg w X J hw hg.le hg'.le) hc (fun I x y h => (zeq I x y).mpr (zob I x.1 y.1 h))
    (slack _ _ hv (Nat.cast_nonneg F.card)) (sub_le_sub hr hf.ge)
  have first (I : Finset κ) : conditionalEntropy p (fun z => X z.1) (Z I) =
      residualEntropy w X (labelTuple L I) F := by
    rw [cond]
    exact first_entropy p w (outputLaw_sum w X J γ) X (observation X (labelTuple L I) F)
  have obs : conditionalEntropy p (fun z => X z.1) (labelTuple Z C) =
      conditionalEntropy p (fun z => X z.1) (Z (C.biUnion id)) := by
    apply conditionalEntropy_equiv _ _ _ _ _ (by simp)
    intro a b
    simp only [labelTuple_eq_iff,zeq,O,observation,Prod.mk.injEq,mem_biUnion,id_eq]
    constructor
    · intro hab
      obtain ⟨I,hI⟩ := hc
      refine ⟨?_,(hab I hI).2⟩
      rintro i ⟨K,hK,hi⟩
      exact (hab K hK).1 i hi
    · intro hab I hI
      exact ⟨fun i hi => hab.1 i ⟨I,hI,hi⟩,hab.2⟩
  change conditionalEntropy (outputLaw w X J γ) Prod.snd (fun z => X z.1) ≤ _ at h
  rw [hf,obs,first] at h
  refine h.trans (add_le_add le_rfl (sum_le_sum ?_))
  intro I hI
  have hnot : ∀ x, ∀ i ∈ J x, ¬ Own w X (labelTuple L I) F x i :=
    fun x i hi => (mem_filter.mp hi).2 I hI
  have bit := output_entropy_le w X (labelTuple L I) F J hw hsub hnot hg hg'
  rw [first,cond]
  dsimp only [p,O,J] at *
  linarith only [bit]

#print axioms merge_at
end RestrictionEnvelope.Tree
