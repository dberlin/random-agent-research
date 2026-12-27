module

public import FormulaComposition.EntropyRoute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω ι : Type} [Fintype ι] [Nonempty ι]

def merge (C A : Mask ι) : Mask ι := fun i j => (C i j).elim (A i j) some

def put (C : Mask ι) (T : Data ι) : Data ι := fun i j => (C i j).getD (T i j)

def error (X Y : Row ι) (T : Data ι) := fun i j => T i j ≠ xor (X i) (Y j)

def Close (X Y : Row ι) (T : Data ι) := avg (error X Y T) ≤ 1/10^500

variable {X Y : Row ι} {C A : Mask ι} {D : Data ι}

omit [Nonempty ι] in
theorem Close.turn (h : Close X Y D) : Close Y X (flip D) := by
  unfold Close; rw [← avg_swap]
  refine (avg_mono ?_).trans h
  intro i j he
  unfold error flip at he
  rw [Bool.xor_comm] at he
  exact he

theorem Close.ground (h : Close X Y (put C D)) : ∃ U, Ground C X U := by
  apply ground_exists
  refine (avg_mono ?_).trans h
  intro i j he
  unfold error put
  cases hh : C i j with
  | none => exact (he.1 hh).elim
  | some v => simpa [wrong,hh] using he

theorem Close.below {W : Part ι} (h : Close X Y (put C (put A D))) (hw : Ground (flip C) Y W) :
    ∃ V, Below A X W V := by
  apply below_exists hw (E := error X Y (put C (put A D))) h
  intro i j he
  by_cases hc : C i j = none
  · right; unfold error put; rw [hc]
    cases hh : A i j with
    | none => exact (he.1 hh).elim
    | some v => simpa [wrong,hh] using he
  exact .inl hc

omit [Nonempty ι] in
theorem Close.pass {U : Part ι} (h : Close X Y (put C D)) (hu : Ground C X U) (hm : ¬Spans U) :
    Recover (flip D) Y (1/10^40) := by
  refine simple_line hu (E := error X Y (put C D)) h hm ?_
  intro i j hc he
  simpa [error,put,hc] using he

omit [Nonempty ι] in
theorem Close.skip {W V : Part ι} (h : Close X Y (put C (put A D))) (hw : Ground (flip C) Y W)
    (hv : Below A X W V) (hm : ¬Spans V) : MaskLine W (flip D) Y := by
  refine masked_line hw hv (E := error X Y (put C (put A D))) h hm ?_
  intro i j hc ha he
  simpa [error,put,hc,ha] using he

omit [Fintype ι] [Nonempty ι] in
theorem put_merge (C A : Mask ι) (D : Data ι) : put (merge C A) D = put C (put A D) := by
  funext i j; unfold put merge; cases C i j <;> rfl

/-- The three exits after orienting a balanced cut so its outside context
recovers the first row. All tests are pointwise, before taking entropies. -/
def Exit (C A : Mask ι) (D : Data ι) (X Y : Row ι) (i : Fin 3) :=
  (∃ U, Ground C X U ∧ Spans U) ∧
    ((i = 0 ∧ Recover D X (1/10^40)) ∨
     (i = 1 ∧ ∃ W, Ground (flip C) Y W ∧ MaskLine W (flip D) Y) ∨
     (i = 2 ∧ (∃ W V, Below A X W V ∧ Spans V) ∧
       ∃ Z, Ground (flip (merge C A)) Y Z ∧ Spans Z))

theorem exit_of_span (h : Close X Y (put C (put A D))) (hs : ∃ U, Ground C X U ∧ Spans U) :
    ∃ i, Exit C A D X Y i := by
  have hh : Close Y X (put (flip (merge C A)) (flip D)) := by
    change Close Y X (flip (put (merge C A) D)); rw [put_merge]; exact h.turn
  obtain ⟨Z,hZ⟩ := hh.ground
  by_cases hz : Spans Z
  · obtain ⟨W,hW⟩ := (Close.ground (X := Y) (Y := X) (C := flip C) (D := flip (put A D)) h.turn)
    obtain ⟨V,hV⟩ := h.below hW
    by_cases hv : Spans V
    · exact ⟨2,hs,.inr (.inr ⟨rfl,⟨W,V,hV,hv⟩,Z,hZ,hz⟩)⟩
    exact ⟨1,hs,.inr (.inl ⟨rfl,W,hW,h.skip hW hV hv⟩)⟩
  exact ⟨0,hs,.inl ⟨rfl,hh.pass hZ hz⟩⟩

theorem nested_choices (h : Close X Y (put C (put A D))) :
    (Recover (put A D) X (1/10^40) ∧ Recover (flip (put A D)) Y (1/10^40)) ∨
    (∃ i, Exit C A D X Y i) ∨ ∃ i, Exit (flip C) (flip A) (flip D) Y X i := by
  obtain ⟨U,hU⟩ := h.ground
  have hh : Close Y X (put (flip C) (put (flip A) (flip D))) := h.turn
  obtain ⟨W,hW⟩ := hh.ground
  by_cases hu : Spans U
  · exact .inr (.inl (exit_of_span h ⟨_,hU,hu⟩))
  by_cases hw : Spans W
  · exact .inr (.inr (exit_of_span hh ⟨_,hW,hw⟩))
  exact .inl ⟨hh.pass hW hw,h.pass hU hu⟩

/-- The three exits force respectively a whole row in the small terminal,
both rows outside the middle, or a duplicated row outside the terminal. -/
theorem exit_cost (s : Finset Ω) (X Y : Ω → Row ι) (C A : Ω → Mask ι) (D : Ω → Data ι)
    (h : Large ι) (hid : Knows s (join X Y) id) (i : Fin 3)
    (hx : ∀ x ∈ s, Exit (C x) (A x) (D x) (X x) (Y x) i) :
    total s ≤ H s D + volume s ι * log 2 + volume s ι / 10^30 ∨
    total s ≤ H s C + H s D + 2 * volume s ι / 10^30 ∨
    2 * total s ≤ H s C + H s A + volume s ι * log 2 + 3 * volume s ι / 10^30 := by
  choose! U hU hu using fun x hx' => (hx x hx').1
  have hc := cheap_ground h hU hu
  by_cases h0 : i = 0
  · left
    have hd : cheap s D X := by
      apply cheap_line h id
      intro x he
      rcases (hx x he).2 with ⟨_,h'⟩ | ⟨h1,_⟩ | ⟨h2,_⟩
      · exact h'
      · omega
      · omega
    have hm : Knows s (join D X) X := fun _ _ _ _ he => congrArg Prod.snd he
    unfold cheap cost at hd
    linarith [row_floor hid,hm.le]
  by_cases h1 : i = 1
  · right; left
    have hh (x) (he : x ∈ s) : ∃ W, Ground (flip (C x)) (Y x) W ∧ MaskLine W (flip (D x)) (Y x) := by
      rcases (hx x he).2 with ⟨h',_⟩ | ⟨_,h'⟩ | ⟨h',_⟩
      · contradiction
      · exact h'
      · omega
    choose! W hw ht using hh
    have hd := cheap_masked (C := fun x => flip (C x)) (T := fun x => flip (D x)) h hw ht
    have hy : cheap s (join C D) Y := hd.mono (by intro x _ y _; simp [join]; grind)
    exact (full_floor hid (hc.left D) hy).trans (by linarith [subadd s C D])
  right; right
  have hh (x) (he : x ∈ s) : (∃ W V, Below (A x) (X x) W V ∧ Spans V) ∧
      ∃ Z, Ground (flip (merge (C x) (A x))) (Y x) Z ∧ Spans Z := by
    rcases (hx x he).2 with ⟨h',_⟩ | ⟨h',_⟩ | ⟨_,h'⟩
    · contradiction
    · contradiction
    exact h'
  choose! W V hv hs using fun x he => (hh x he).1
  choose! Z hz hZ using fun x he => (hh x he).2
  have ha := cheap_below h hv hs
  have hy := cheap_ground (C := fun x => flip (merge (C x) (A x))) h hz hZ
  exact repeat_floor hid hc ha (hy.mono (by intro x _ y _; simp [join]; grind))

end
end FormulaComposition.Entropy

#check FormulaComposition.Entropy.exit_cost
#print axioms FormulaComposition.Entropy.exit_cost
