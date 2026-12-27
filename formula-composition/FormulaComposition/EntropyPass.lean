module

public import FormulaComposition.EntropyMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω α β ι : Type} [Fintype ι] [Nonempty ι]

def flip {α : Type} (f : ι → ι → α) := fun i j => f j i

def Spans (U : Part ι) := prob (fun i => U i = none) ≤ 1/10^34

def Light (U : Part ι) := prob (fun i => U i ≠ none) ≤ 1/1000

def Ground (M : Mask ι) (X : Row ι) (U : Part ι) :=
  Cert M X U (10^220) ∧ Outside M U ≤ 1/10^210

def Below (A : Mask ι) (X : Row ι) (W V : Part ι) :=
  Cert A X V (10^95) ∧ Outside (censor A (fun j => W j = none)) V ≤ 1/10^90

variable {X Y : Row ι} {C A : Mask ι} {T : Data ι} {U W V : Part ι} {E : ι → ι → Prop}

theorem split500 : (10:ℝ)^500 = 10^250 * 10^250 := (pow_add _ 250 250)

theorem ground_exists (h : avg (wrong C X Y) ≤ 1/10^500) : ∃ U, Ground C X U := by
  obtain ⟨U,hU,hh⟩ := cert_exists C X Y (fun _ => True) (10^220) (by norm_num)
  rw [show censor C (fun _ => True) = C by funext i j; simp [censor]] at hh
  refine ⟨U,hU,?_⟩
  refine hh.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))).trans ?_)
  rw [split500]; norm_num

theorem below_exists (hW : Ground (flip C) Y W) (he : avg E ≤ 1/10^500)
    (ha : ∀ i j, wrong A X Y i j → C i j ≠ none ∨ E i j) : ∃ V, Below A X W V := by
  obtain ⟨V,hV,hh⟩ := cert_exists A X Y (fun j => W j = none) (10^95) (by norm_num)
  have hp : avg (wrong (censor A (fun j => W j = none)) X Y) ≤
      avg (fun i j => W j = none ∧ C i j ≠ none) + avg E := by
    apply avg_split
    intro i j h
    by_cases hw : W j = none
    · rcases ha i j (by simpa [wrong,censor,hw] using h) with h' | h'
      · exact .inl ⟨hw,h'⟩
      exact .inr h'
    simp [wrong,censor,hw] at h
  have hw := hW.2
  unfold Outside at hw
  rw [← avg_swap (fun i j => W j = none ∧ C i j ≠ none)] at hp
  unfold flip at hw
  refine ⟨V,hV,?_⟩
  refine hh.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hp.trans (add_le_add hw he)) (by positivity))).trans ?_)
  rw [split500]; norm_num

theorem complement_prob (P : ι → Prop) : prob P + prob (fun i => ¬P i) = 1 := by
  rw [← mean_bit, ← mean_bit, ← expUnif_add]
  have h : (fun i => bit (P i) + bit (¬P i)) = fun _ => 1 := by
    funext i; by_cases hi : P i <;> simp [bit,hi]
  rw [h,expUnif_const]

omit [Nonempty ι] in
theorem simple_line (hU : Ground C X U) (he : avg E ≤ 1/10^500) (hu : ¬ Spans U)
    (ht : ∀ i j, C i j = none → ¬ E i j → T i j = xor (X i) (Y j)) :
    Recover (flip T) Y (1/10^40) := by
  have hh : avg (fun j i => U i = none ∧ T i j ≠ xor (X i) (Y j)) ≤ Outside C U + avg E := by
    rw [avg_swap (fun i j => U i = none ∧ T i j ≠ xor (X i) (Y j))]
    apply avg_split
    intro i j h
    by_cases hc : C i j = none
    · exact .inr (by by_contra hn; exact h.2 (ht i j hc hn))
    exact .inl ⟨h.1,hc⟩
  obtain ⟨i,hi,ht'⟩ := pick_line (fun i => U i = none)
    (fun j i => U i = none ∧ T i j ≠ xor (X i) (Y j)) (lt_of_not_ge hu).le
    (by norm_num : (0:ℝ) ≤ 1/10^40) ((hh.trans (add_le_add hU.2 he)).trans_lt (by rw [split500]; norm_num))
  refine ⟨i,X i,(prob_mono ?_).trans ht'⟩
  exact fun j hj => ⟨hi,fun hv => hj (by unfold line flip; rw [hv]; cases X i <;> cases Y j <;> rfl)⟩

def MaskLine (W : Part ι) (T : Data ι) (Y : Row ι) :=
  ∃ j b, prob (fun i => W i = none ∧ Y i ≠ line T j b i) ≤ 1/10^40

omit [Nonempty ι] in
theorem masked_line (hW : Ground (flip C) Y W) (hV : Below A X W V)
    (he : avg E ≤ 1/10^500) (hv : ¬ Spans V)
    (ht : ∀ i j, C i j = none → A i j = none → ¬ E i j → T i j = xor (X i) (Y j)) :
    MaskLine W (flip T) Y := by
  let P (j i : ι) := V i = none ∧ W j = none ∧ T i j ≠ xor (X i) (Y j)
  have hh : avg P ≤ Outside (flip C) W + (Outside (censor A (fun j => W j = none)) V + avg E) := by
    refine (avg_split (Q := fun j i => (V i = none ∧ censor A (fun j => W j = none) i j ≠ none) ∨ E i j)
      ?_).trans (add_le_add le_rfl ?_)
    · intro j i h
      by_cases hc : C i j = none
      · right
        by_cases ha : A i j = none
        · exact .inr (by by_contra hn; exact h.2.2 (ht i j hc ha hn))
        exact .inl ⟨h.1,by simpa [censor,h.2.1] using ha⟩
      exact .inl ⟨h.2.1,hc⟩
    rw [avg_swap (fun i j => (V i = none ∧ censor A (fun j => W j = none) i j ≠ none) ∨ E i j)]
    exact avg_split (fun _ _ h => h)
  obtain ⟨i,hi,ht'⟩ := pick_line (fun i => V i = none) P (lt_of_not_ge hv).le
    (by norm_num : (0:ℝ) ≤ 1/10^40)
    ((hh.trans (add_le_add hW.2 (add_le_add hV.2 he))).trans_lt (by rw [split500]; norm_num))
  refine ⟨i,X i,(prob_mono ?_).trans ht'⟩
  exact fun j hj => ⟨hi,hj.1,fun h => hj.2 (by unfold line flip; rw [h]; cases X i <;> cases Y j <;> rfl)⟩

omit [Nonempty ι] in
theorem MaskLine.sparse (h : MaskLine W T Y) (hw : Light W) : Recover T Y (11/10000) := by
  obtain ⟨j,b,hj⟩ := h
  refine ⟨j,b,(Smooth.prob_split (P := fun i => W i ≠ none)
    (Q := fun i => W i = none ∧ Y i ≠ line T j b i) ?_).trans ?_⟩
  · intro i hi; by_cases he : W i = none
    · exact .inr ⟨he,hi⟩
    exact .inl he
  unfold Light at hw; linarith

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.masked_line
