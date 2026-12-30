module

public import DenseHCJoinPromise

@[expose] public section

namespace DenseHC.Join
open Sum
variable {H U W : Type}

private theorem live [Fintype W] (D : W → Prop) (r : W → Prop) (lt : count D < count r) :
    ∃ v, ¬D v ∧ r v := by
  classical
  by_contra! h
  let f : {i // r i} → {i // D i} := fun i => ⟨i.val,Classical.byContradiction fun he => h _ he i.property⟩
  have hinj : Function.Injective f := by
    intro i j e
    have eq := congrArg Subtype.val e
    exact Subtype.ext eq
  have le : count r ≤ count D := by
    simpa only [count,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hinj
  exact (Nat.not_le_of_gt lt) le

variable [Fintype H] [Fintype U]

private theorem enough {D : V H U → Prop} (hd : count D < Fintype.card (Big H U))
    (f : Big H U → V H U) (hf : Function.Injective f) : ∃ t, ¬D (f t) := by
  classical
  by_contra! h
  let g : Big H U → {i // D i} := fun t => ⟨f t,h t⟩
  have hinj : Function.Injective g := fun _ _ e => hf (congrArg Subtype.val e)
  have le : Fintype.card (Big H U) ≤ count D := by
    simpa only [count,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective g hinj
  exact (Nat.not_le_of_gt hd) le

private theorem intact {D : V H U → Prop} (hd : count D < Fintype.card (Big H U))
    (all : ∀ s, D (low s)) (v : V H U) (ne : ∀ s, v ≠ low s) : ¬D v := by
  let f : Big H U → V H U := Sum.elim low (fun _ => v)
  have hf : Function.Injective f := by
    rintro (i|⟨⟩) (j|⟨⟩) he
    · exact congrArg inl (inl.inj (inr.inj he))
    · exact False.elim (ne i he.symm)
    · exact False.elim (ne j he)
    · rfl
  obtain ⟨s|⟨⟩,hs⟩ := enough hd f hf
  · exact False.elim (hs (all s))
  · exact hs

private theorem core [Nonempty H] {D P : V H U → Prop} {G R : DGraph H}
    (hr : ∀ i, ¬R i i) (hd : count D < Fintype.card (Big H U))
    (step : ∀ i j, ¬D i → ¬D j → complete R G i j → (P i ↔ P j))
    {t u : Big H U} (ht : ¬D (high t)) (hu : ¬D (high u)) : P (high t) ↔ P (high u) := by
  classical
  by_cases hs : ∃ s, ¬D (low s)
  · obtain ⟨s,h⟩ := hs
    exact (step _ _ ht h trivial).trans (step _ _ h hu trivial)
  push Not at hs
  have a := intact hd hs (high Pad.tip) (by intro s; simp [high,low])
  have reach (v : Big H U) (hv : ¬D (high v)) : P (high v) ↔ P (high Pad.tip) := by
    obtain ⟨i⟩ := ‹Nonempty H›
    have ex : ∃ k, ¬missing R v k := by
      rcases v with (k|k)|k
      · exact ⟨k,hr k⟩
      · exact ⟨i,id⟩
      · exact ⟨i,id⟩
    obtain ⟨k,hk⟩ := ex
    have b := intact hd hs (old k) (by intro s; simp [old,low])
    exact (step _ _ hv b hk).trans (step _ _ b a id)
  exact (reach t ht).trans (reach u hu).symm

theorem connected [Nonempty H] {G R : DGraph H} (hr : Sym R) (hg : Sym G)
    (simpleR : ∀ i, ¬R i i) (compatible : Compatible R G) (deg : SameDegrees G R) :
    Connected (Fintype.card (Big H U)) (complete (U := U) R G) := by
  classical
  intro D hd P step
  have move (i j) (hi : ¬D i) (hj : ¬D j) (e : complete R G i j) : P i ↔ P j :=
    ⟨step i j hi hj e,step j i hj hi (symm hr hg _ _ e)⟩
  obtain ⟨t,ht⟩ := enough hd high (by intro i j e; exact inr.inj (inr.inj e))
  have core' (u : Big H U) (hu : ¬D (high u)) := core simpleR hd move hu ht
  have reach (v : V H U) (hv : ¬D v) : P v ↔ P (high t) := by
    rcases v with i|(s|u)
    · by_cases hi : missing R t i
      · have lt : count D < count (complete R G (old (U := U) i)) := by
          rw [out_count deg]
          exact hd
        obtain ⟨j|(s|u),hj,e⟩ := live D _ lt
        · have nj : ¬missing R t j := fun h => independent compatible t i j hi h e
          exact (move _ _ hv hj e).trans (move _ _ hj ht nj)
        · exact False.elim e
        · exact (move _ _ hv hj e).trans (core' u hj)
      · exact move _ _ hv ht hi
    · exact move _ _ hv ht trivial
    · exact core' u hv
  exact fun i hi h j hj => (reach j hj).mpr ((reach i hi).mp h)

end DenseHC.Join
