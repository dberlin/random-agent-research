module

public import FormulaComposition.EntropyNested
public import FormulaComposition.EntropyHeavy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω ι : Type} [Fintype ι] [Nonempty ι]

def union (A B : Data ι) : Data ι := fun i j => A i j || B i j

def ones (A : Data ι) : Mask ι := fun i j => if A i j then some true else none

def Plot (X Y : Row ι) (C : Mask ι) (A B : Data ι) := Close X Y (put C (union A B))

def Spread (X : Row ι) (W : Part ι) (A : Data ι) := ∃ V, Below (ones A) X W V ∧ Spans V

def Uniform (s : Finset Ω) (P : Ω → Prop) := (∀ x ∈ s, P x) ∨ ∀ x ∈ s, ¬P x

variable {X Y : Row ι} {C : Mask ι} {A B : Data ι} {W : Part ι}

omit [Nonempty ι] in
theorem Plot.symm (h : Plot X Y C A B) : Plot X Y C B A := by
  unfold Plot
  rw [show union B A = union A B by funext i j; exact Bool.or_comm _ _]
  exact h

omit [Nonempty ι] in
theorem Plot.step (h : Plot X Y C A B) : Close X Y (put C (put (ones A) B)) := by
  rw [show put (ones A) B = union A B by funext i j; unfold put ones union; cases A i j <;> rfl]
  exact h

omit [Nonempty ι] in
theorem Plot.swap (h : Plot X Y C A B) : Plot Y X (flip C) (flip A) (flip B) :=
  Close.turn h

theorem Plot.pass (h : Plot X Y C A B) (hw : Ground (flip C) Y W)
    (ha : ¬Spread X W A) : MaskLine W (flip B) Y := by
  obtain ⟨V,hv⟩ := h.step.below hw
  exact h.step.skip hw hv (fun h' => ha ⟨V,hv,h'⟩)

theorem Plot.light (h : Plot X Y C A B) (hw : Ground (flip C) Y W) (hl : Light W) :
    Recover (flip (union A B)) Y (11/10000) := by
  have hh : avg (fun j i => W j = none ∧ union A B i j ≠ xor (X i) (Y j)) ≤
      Outside (flip C) W + avg (fun j i => error X Y (put C (union A B)) i j) := by
    apply avg_split
    intro j i he
    by_cases hc : C i j = none
    · exact .inr (by simpa [error,put,hc] using he.2)
    exact .inl ⟨he.1,hc⟩
  rw [avg_swap (error X Y (put C (union A B)))] at hh
  have hh' : Close X Y (put C (union A B)) := h
  unfold Close at hh'
  have ha : avg (fun j i => W j = none ∧ union A B i j ≠ xor (X i) (Y j)) ≤ 1/10^40 := by
    exact (hh.trans (add_le_add hw.2 hh')).trans (by rw [split500]; norm_num)
  obtain ⟨i,hi⟩ := mean_some _ ha
  refine MaskLine.sparse ⟨i,X i,(prob_mono ?_).trans hi⟩ hl
  intro j hj
  exact ⟨hj.1,fun he => hj.2 (by unfold line flip; rw [he]; cases X i <;> cases Y j <;> rfl)⟩

variable {s : Finset Ω} {x y : Ω → Row ι} {c : Ω → Mask ι}
    {a b : Ω → Data ι} {u w : Ω → Part ι}

theorem cheap_spread (h : Large ι) (ha : ∀ t ∈ s, Spread (x t) (w t) (a t)) : cheap s a x := by
  choose! V hv hs using ha
  have hh := cheap_below (A := fun t => ones (a t)) h hv hs
  exact hh.mono (fun _ _ _ _ he => congrArg ones he)

theorem pass_cost (h : Large ι) (hc : ∀ t ∈ s, Ground (flip (c t)) (y t) (w t))
    (hp : ∀ t ∈ s, Plot (x t) (y t) (c t) (a t) (b t))
    (ha : ∀ t ∈ s, ¬Spread (x t) (w t) (a t)) : cheap s (join c b) y := by
  have hh := cheap_masked (C := fun t => flip (c t)) (T := fun t => flip (b t)) h hc
    (fun t ht => (hp t ht).pass (hc t ht) (ha t ht))
  exact hh.mono (by intro i _ j _; simp [join]; grind)

theorem spare_cost (h : Large ι) (hc : ∀ t ∈ s, Ground (flip (c t)) (y t) (w t))
    (hl : ∀ t ∈ s, Light (w t)) (hp : ∀ t ∈ s, Plot (x t) (y t) (c t) (a t) (b t))
    (ha : ∀ t ∈ s, ¬Spread (x t) (w t) (a t)) : cost s b y ≤ 23/100 * volume s ι := by
  have hb := recover_cost s b y h flip (ε := 11/10000)
    (fun t ht => ((hp t ht).pass (hc t ht) (ha t ht)).sparse (hl t ht))
  linarith [volume_nn s ι]

theorem sparse_impossible (h : Large ι) (hr : Rich s x y)
    (ha : Small s ι a) (hb : Small s ι b)
    (hc : ∀ t ∈ s, Ground (flip (c t)) (y t) (w t)) (hl : ∀ t ∈ s, Light (w t))
    (hp : ∀ t ∈ s, Plot (x t) (y t) (c t) (a t) (b t))
    (hu : Uniform s fun t => Spread (x t) (w t) (a t))
    (hv : Uniform s fun t => Spread (x t) (w t) (b t)) : False := by
  have hj := recover_cost s (join a b) y h (fun p => flip (union p.1 p.2)) (ε := 11/10000)
    (fun t ht => (hp t ht).light (hc t ht) (hl t ht))
  have ht := volume_nn s ι
  have hq (t) (ht : t ∈ s) := (hp t ht).symm
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hr.copy ha hb (cheap_spread h hu) (cheap_spread h hv) (by linarith)
  · have h1 := cheap_spread h hu
    unfold cheap at h1
    exact hr.full ha (by linarith) (spare_cost h hc hl hq hv)
  · have h1 := cheap_spread h hv
    unfold cheap at h1
    exact hr.full hb (by linarith) (spare_cost h hc hl hp hu)
  · have hcost : cheap s (join a b) x := by
      apply cheap_line h (fun p => union p.1 p.2)
      intro t ht
      have hns : ¬Spans (w t) := by
        have hsum := complement_prob (fun i => w t i = none)
        have hh := hl t ht
        unfold Spans Light at *; linarith
      exact (Close.pass (C := flip (c t)) (D := flip (union (a t) (b t)))
        (X := y t) (Y := x t) (hp t ht).swap (hc t ht) hns)
    unfold cheap at hcost
    exact hr.swap.duplicate ha hb (spare_cost h hc hl hq hv) (spare_cost h hc hl hp hu) (by linarith)

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.sparse_impossible
