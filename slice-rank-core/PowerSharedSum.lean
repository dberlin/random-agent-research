module

public import PowerShared

/-! Shared singleton directions are closed under addition and memberwise
selection from a finite family. Only the partners see the selected tag. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Shared
open Classical Finset PivotSchedule

variable {I R F : Type} [Field F] {X : I → Type} {m n : ℕ}
  {T U : R → (∀ i, X i) → F}

theorem indexed {J : Type} [Fintype J] (T : R → (∀ i, X i) → F)
    (slot : J → I) (f : ∀ j, X (slot j) → F)
    (rest : ∀ r, ∃ g : J → (∀ i, X i) → F,
      (∀ j x y, (∀ i, i ≠ slot j → x i = y i) → g j x = g j y) ∧
      ∀ x, T r x = ∑ j, f j (x (slot j)) * g j x) :
    Shared T (Fintype.card J) := by
  let e := (Fintype.equivFin J).symm
  refine ⟨fun j => slot (e j),fun j => f (e j),fun r => ?_⟩
  obtain ⟨g,away,eq⟩ := rest r
  refine ⟨fun j => g (e j),fun j => away (e j),fun x => ?_⟩
  exact (eq x).trans (e.sum_comp (fun j => f j (x (slot j)) * g j x)).symm

theorem add (t : Shared T n) (u : Shared U m) : Shared (T+U) (n+m) := by
  obtain ⟨s,f,first⟩ := t
  obtain ⟨b,g,second⟩ := u
  let slot := Sum.elim s b
  let factor : ∀ j, X (slot j) → F := fun j => match j with
    | .inl a => f a
    | .inr a => g a
  have h := indexed (T+U) slot factor (fun r => by
    obtain ⟨v,hv,ev⟩ := first r
    obtain ⟨w,hw,ew⟩ := second r
    refine ⟨Sum.elim v w,?_,?_⟩
    · rintro (a|a)
      · exact hv a
      · exact hw a
    · intro x
      rw [Pi.add_apply,Pi.add_apply,ev,ew,Fintype.sum_sum_type]
      rfl)
  simpa only [Fintype.card_sum,Fintype.card_fin] using h

theorem select {K : Type} [Fintype K] (D : K → R → (∀ i, X i) → F) (tag : R → K)
    (price : K → ℕ) (cost : ∀ k, Shared (D k) (price k)) :
    Shared (fun r => D (tag r) r) (∑ k, price k) := by
  choose s f h using cost
  let slot := fun j : Σ k, Fin (price k) => s j.1 j.2
  have u := indexed (fun r => D (tag r) r) slot (fun j => f j.1 j.2) (fun r => by
    choose g away eq using fun k => h k r
    let partner := fun (j : Σ k, Fin (price k)) x => if j.1 = tag r then g j.1 j.2 x else 0
    refine ⟨partner,?_,?_⟩
    · intro j x y same
      simp only [partner,away j.1 j.2 x y same]
    · intro x
      rw [Fintype.sum_sigma,sum_eq_single (tag r)]
      · simpa only [partner,slot,ite_true] using eq (tag r) x
      · intro k _ ne
        simp [partner,ne]
      · exact fun hn => (hn (mem_univ _)).elim)
  simpa only [Fintype.card_sigma,Fintype.card_fin] using u

variable [Fintype I] [∀ i, Fintype (X i)]

theorem correction {Y : I → Type} (r : ∀ i, Y i → X i) (P : ∀ i, Finset (X i))
    (c : ∀ i, Y i → P i → F) (T : R → (∀ i, X i) → F) :
    Shared (fun p => (fun y : ∀ i, Y i => T p (fun i => r i (y i))) -
      act (fun i => correct (r i) (P i) (c i)) (T p)) (∑ i, (P i).card) := by
  have h := indexed (fun p => (fun y : ∀ i, Y i => T p (fun i => r i (y i))) -
      act (fun i => correct (r i) (P i) (c i)) (T p))
    (fun j : Σ i, ↥(P i) => j.1) (fun j v => c j.1 v j.2) (fun p => by
      obtain ⟨B,away,eq⟩ := correction_slices r P c (T p)
      refine ⟨fun j => B j.1 j.2,fun j => away j.1 j.2,fun y => ?_⟩
      rw [Fintype.sum_sigma]
      exact eq y)
  simpa only [Fintype.card_sigma,Fintype.card_coe] using h

#print axioms indexed
#print axioms add
#print axioms select
#print axioms correction
end SliceCore.TensorTransport.Power.Shared
