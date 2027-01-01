module

public import PlanarCrossing

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open Real Set

/-- The first crossing is strictly to the left of the second. The
witness is a fixed intercept between them, so this relation is open. -/
def Before (A B C D : FanMass) := {h : ℝ | ∃ t, ¬ Low A B h t ∧ ¬ High C D h t}

variable {A B C D : FanMass} (f : Crossing A B) (g : Crossing C D)
include f g

lemma before_open : IsOpen (Before A B C D) := by
  have he : Before A B C D = ⋃ t : ℝ,
      {h | Low A B h t}ᶜ ∩ {h | High C D h t}ᶜ := by
    ext h; simp only [Before,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_compl_iff]
  rw [he]
  apply isOpen_iUnion
  intro t
  have ht : Continuous (fun h : ℝ => (h,t)) := by fun_prop
  exact (f.lowClosed.preimage ht).isOpen_compl.inter (g.highClosed.preimage ht).isOpen_compl

lemma before_endpoint {h : ℝ} (ha : 1/3 < A h 0 π) (hd : 1/3 < D h 0 π)
    (hc : B h 0 π = 1/3 ∨ C h 0 π = 1/3) : h ∈ Before A B C D := by
  rcases hc with e | e
  · obtain ⟨t,ht⟩ := g.farLeft h hd
    exact ⟨t,f.no_low ha e t,ht⟩
  · obtain ⟨t,ht⟩ := f.farRight h ha
    exact ⟨t,ht,g.no_high e hd t⟩

lemma after_endpoint_impossible {h : ℝ} (ha : 1/3 < A h 0 π) (hd : 1/3 < D h 0 π)
    (hc : B h 0 π = 1/3 ∨ C h 0 π = 1/3) : h ∉ Before C D A B := by
  rintro ⟨t,hl,hh⟩
  rcases hc with e | e
  · exact (f.total ha.le t).elim (f.no_low ha e t) hh
  · exact (g.total e.ge t).elim hl (g.no_high e hd t)

lemma before_root {h t s : ℝ} (ha : 1/3 < A h 0 π) (hb : 1/3 < B h 0 π)
    (hc : 1/3 < C h 0 π) (hd : 1/3 < D h 0 π)
    (ht : Low A B h t ∧ High A B h t) (hs : Low C D h s ∧ High C D h s) :
    h ∈ Before A B C D ↔ t < s := by
  constructor
  · rintro ⟨u,h₁,h₂⟩
    have htu := f.ordered ha hb ht.1 ((f.total ha.le u).resolve_left h₁)
    have hus := g.ordered hc hd ((g.total hc.le u).resolve_right h₂) hs.2
    exact lt_of_lt_of_le (htu.lt_of_ne (fun e => h₁ (e ▸ ht.1))) hus
  · intro hts
    obtain ⟨u,htu,hus⟩ := exists_between hts
    exact ⟨u,fun e => htu.not_ge (f.ordered ha hb e ht.2),
      fun e => hus.not_ge (g.ordered hc hd hs.1 e)⟩

/-- The endpoint signs are exactly the four one-third side conditions.
No chosen roots or continuity of a choice function are required. -/
theorem simultaneous_crossing {l r : ℝ} (hlr : l < r)
    (hl : 1/3 < A l 0 π ∧ 1/3 < D l 0 π ∧ (B l 0 π = 1/3 ∨ C l 0 π = 1/3))
    (hr : 1/3 < C r 0 π ∧ 1/3 < B r 0 π ∧ (D r 0 π = 1/3 ∨ A r 0 π = 1/3))
    (hi : ∀ h ∈ Ioo l r, 1/3 < A h 0 π ∧ 1/3 < B h 0 π ∧ 1/3 < C h 0 π ∧ 1/3 < D h 0 π) :
    ∃ h ∈ Ioo l r, ∃ t, ∃ u ∈ Icc (0:ℝ) π, ∃ v ∈ Icc (0:ℝ) π,
      A h t u = 1/3 ∧ B h t u = 1/3 ∧ C h t v = 1/3 ∧ D h t v = 1/3 := by
  have h₁ := before_endpoint f g hl.1 hl.2.1 hl.2.2
  have h₂ := before_endpoint g f hr.1 hr.2.1 hr.2.2
  by_contra hn
  have hs : Icc l r ⊆ Before A B C D ∪ Before C D A B := by
    intro h hh
    rcases hh.1.eq_or_lt with e | e
    · exact Or.inl (e ▸ h₁)
    rcases hh.2.eq_or_lt with e' | e'
    · exact Or.inr (e' ▸ h₂)
    have hu : h ∈ Ioo l r := ⟨e,e'⟩
    obtain ⟨ha,hb,hc,hd⟩ := hi h hu
    obtain ⟨t,ht⟩ := f.root ha hb
    obtain ⟨s,hss⟩ := g.root hc hd
    rcases lt_trichotomy t s with ht' | ht' | ht'
    · exact Or.inl ((before_root f g ha hb hc hd ht hss).mpr ht')
    · subst s
      obtain ⟨u,hu',hA,hB⟩ := f.meet ht.1 ht.2
      obtain ⟨v,hv',hC,hD⟩ := g.meet hss.1 hss.2
      exact (hn ⟨h,hu,t,u,hu',v,hv',hA,hB,hC,hD⟩).elim
    · exact Or.inr ((before_root g f hc hd ha hb hss ht).mpr ht')
  obtain ⟨h,hh,hu,hv⟩ := isPreconnected_Icc _ _ (before_open f g) (before_open g f) hs
    ⟨l,left_mem_Icc.mpr hlr.le,h₁⟩ ⟨r,right_mem_Icc.mpr hlr.le,h₂⟩
  rcases hh.1.eq_or_lt with e | e
  · subst h; exact after_endpoint_impossible f g hl.1 hl.2.1 hl.2.2 hv
  rcases hh.2.eq_or_lt with e' | e'
  · subst h; exact after_endpoint_impossible g f hr.1 hr.2.1 hr.2.2 hu
  obtain ⟨ha,hb,hc,hd⟩ := hi h ⟨e,e'⟩
  obtain ⟨t,ht⟩ := f.root ha hb
  obtain ⟨s,hss⟩ := g.root hc hd
  exact ((before_root f g ha hb hc hd ht hss).mp hu).not_ge
    ((before_root g f hc hd ha hb hss ht).mp hv).le

end PachSelection.OppositeThirds
