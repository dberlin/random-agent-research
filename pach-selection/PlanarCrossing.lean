module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open Real Set

/-- Arguments are height, horizontal intercept, and angular opening.
The two sectors grow with the opening but move oppositely with intercept. -/
abbrev FanMass := ℝ → ℝ → ℝ → ℝ

def Low (A B : FanMass) (h t : ℝ) :=
  ∃ u ∈ Icc (0:ℝ) π, A h t u ≤ 1/3 ∧ 1/3 ≤ B h t u

def High (A B : FanMass) (h t : ℝ) := Low B A h t

structure Crossing (A B : FanMass) : Prop where
  lowClosed : IsClosed {z : ℝ × ℝ | Low A B z.1 z.2}
  highClosed : IsClosed {z : ℝ × ℝ | High A B z.1 z.2}
  zeroA : ∀ h t, A h t 0 = 0
  zeroB : ∀ h t, B h t 0 = 0
  endA : ∀ h t, A h t π = A h 0 π
  endB : ∀ h t, B h t π = B h 0 π
  incA : ∀ h t, StrictMonoOn (A h t) (Icc 0 π)
  incB : ∀ h t, StrictMonoOn (B h t) (Icc 0 π)
  moveA : ∀ h u, u ∈ Ioo (0:ℝ) π → StrictMono (fun t => A h t u)
  moveB : ∀ h u, u ∈ Ioo (0:ℝ) π → StrictAnti (fun t => B h t u)
  cutA : ∀ h t, 1/3 ≤ A h 0 π → ∃ u ∈ Icc (0:ℝ) π, A h t u = 1/3
  farLeft : ∀ h, 1/3 < B h 0 π → ∃ t, ¬ High A B h t
  farRight : ∀ h, 1/3 < A h 0 π → ∃ t, ¬ Low A B h t

namespace Crossing
variable {A B : FanMass} (f : Crossing A B)
include f

lemma total {h : ℝ} (ha : 1/3 ≤ A h 0 π) (t : ℝ) : Low A B h t ∨ High A B h t := by
  obtain ⟨u,hu,he⟩ := f.cutA h t ha
  rcases le_total (1/3) (B h t u) with h | h
  · exact Or.inl ⟨u,hu,he.le,h⟩
  · exact Or.inr ⟨u,hu,h,he.ge⟩

lemma meet {h t : ℝ} (lo : Low A B h t) (hi : High A B h t) :
    ∃ u ∈ Icc (0:ℝ) π, A h t u = 1/3 ∧ B h t u = 1/3 := by
  obtain ⟨u,hu,h₁,h₂⟩ := lo
  obtain ⟨v,hv,h₃,h₄⟩ := hi
  rcases lt_trichotomy u v with e | e | e
  · exact ((f.incB h t hu hv e).not_ge (h₃.trans h₂)).elim
  · subst v; exact ⟨u,hu,h₁.antisymm h₄,h₃.antisymm h₂⟩
  · exact ((f.incA h t hv hu e).not_ge (h₁.trans h₄)).elim

lemma no_low {h : ℝ} (ha : 1/3 < A h 0 π) (hb : B h 0 π = 1/3) (t : ℝ) : ¬Low A B h t := by
  rintro ⟨u,hu,h₁,h₂⟩
  rcases hu.2.eq_or_lt with e | e
  · rw [e,f.endA] at h₁; exact ha.not_ge h₁
  · have he := f.incB h t hu (right_mem_Icc.mpr pi_pos.le) e
    rw [f.endB,hb] at he; exact he.not_ge h₂

lemma no_high {h : ℝ} (ha : A h 0 π = 1/3) (hb : 1/3 < B h 0 π) (t : ℝ) : ¬High A B h t := by
  rintro ⟨u,hu,h₁,h₂⟩
  rcases hu.2.eq_or_lt with e | e
  · rw [e,f.endB] at h₁; exact hb.not_ge h₁
  · have he := f.incA h t hu (right_mem_Icc.mpr pi_pos.le) e
    rw [f.endA,ha] at he; exact he.not_ge h₂

lemma ordered {h t s : ℝ} (ha : 1/3 < A h 0 π) (hb : 1/3 < B h 0 π)
    (lo : Low A B h t) (hi : High A B h s) : t ≤ s := by
  by_contra! hst
  obtain ⟨u,hu,h₁,h₂⟩ := lo
  obtain ⟨v,hv,h₃,h₄⟩ := hi
  have hu' : u ∈ Ioo (0:ℝ) π := by
    refine ⟨hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_⟩
    · intro e; rw [← e,f.zeroB] at h₂; norm_num at h₂
    · intro e; rw [e,f.endA] at h₁; exact ha.not_ge h₁
  have hv' : v ∈ Ioo (0:ℝ) π := by
    refine ⟨hv.1.lt_of_ne ?_,hv.2.lt_of_ne ?_⟩
    · intro e; rw [← e,f.zeroA] at h₄; norm_num at h₄
    · intro e; rw [e,f.endB] at h₃; exact hb.not_ge h₃
  rcases le_total v u with e | e
  · exact (f.moveA h v hv' hst).not_ge (((f.incA h t).monotoneOn hv hu e).trans (h₁.trans h₄))
  · exact (f.moveB h u hu' hst).not_ge (((f.incB h s).monotoneOn hu hv e).trans (h₃.trans h₂))

lemma root {h : ℝ} (ha : 1/3 < A h 0 π) (hb : 1/3 < B h 0 π) :
    ∃ t, Low A B h t ∧ High A B h t := by
  obtain ⟨a,h₁⟩ := f.farLeft h hb
  obtain ⟨b,h₂⟩ := f.farRight h ha
  have hL : IsClosed {t | Low A B h t} := f.lowClosed.preimage
    (show Continuous (fun t : ℝ => (h,t)) by fun_prop)
  have hH : IsClosed {t | High A B h t} := f.highClosed.preimage
    (show Continuous (fun t : ℝ => (h,t)) by fun_prop)
  by_contra hn
  have hu : (univ : Set ℝ) ⊆ {t | Low A B h t}ᶜ ∪ {t | High A B h t}ᶜ := by
    intro t _
    by_cases e : Low A B h t
    · exact Or.inr fun z => hn ⟨t,e,z⟩
    · exact Or.inl e
  obtain ⟨t,_,lo,hi⟩ := isPreconnected_univ _ _ hL.isOpen_compl hH.isOpen_compl hu
    ⟨b,mem_univ _,h₂⟩ ⟨a,mem_univ _,h₁⟩
  exact (f.total ha.le t).elim lo hi

end Crossing
end PachSelection.OppositeThirds
