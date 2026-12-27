module

public import RationalLoop

@[expose] public section

namespace ThresholdCounting.ProductPanel
open Finset

variable {I U : Type} {A : I → Type} {d : ℕ}

/-- Repair only zero-mass letters. First maximizer of the rational mass is a
supported replacement, independent of the other coordinates. -/
def repair (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (x : Word A) : Word A :=
  fun i => if 0 < w i (x i) then x i else
    firstMinimum (fun a => -w i a) (letters i).head (letters i).tail

def prepared (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (l : Test A) : Test A :=
  l.map fun t => ⟨t.scope, fun x => t.eval (repair w letters x)⟩

lemma prepared_valid (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) {l : Test A}
    (h : Valid l d) : Valid (prepared w letters l) d := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  obtain ⟨s,b,f⟩ := h t ht
  refine ⟨s,fun _ => b _,fun x y e => f _ _ ?_⟩
  intro i hi
  simp only [repair,e i hi]

lemma prepared_value (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (l : Test A) (x : Word A) :
    value (prepared w letters l) x = value l (repair w letters x) := by
  induction l with
  | nil => simp [prepared]
  | cons t l ih =>
    rw [prepared,List.map_cons,value_cons,value_cons,← ih]
    rfl

variable [DecidableEq I] [∀ i, DecidableEq (A i)]

def supported (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (d : ℕ) (ρ : ℚ) (hp : 0 < ρ) (us : Roster U) (tests : U → Test A) :
    (Fin (count order.items.length us.items.length ρ) → Word A) × ℕ :=
  let D := compress w letters order d ρ hp us (fun u => prepared w letters (tests u))
  (fun j => repair w letters (D.1 j), D.2)

variable [Fintype I] [∀ i, Fintype (A i)]

omit [DecidableEq I] [∀ i, DecidableEq (A i)] in
lemma repair_pos (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i))
    (total : ∀ i, ∑ a, (w i a : ℝ) = 1) (x : Word A) :
    0 < law (fun i a => (w i a : ℝ)) (repair w letters x) := by
  refine prod_pos fun i _ => Rat.cast_pos.mpr ?_
  rw [repair]; split
  · assumption
  · by_contra! h
    have e : ∑ a, (w i a : ℝ) ≤ 0 := sum_nonpos fun a _ => by
      have cmp := firstMinimum_le (fun b => -w i b) (letters i).head (letters i).tail a
        ((letters i).all a)
      exact Rat.cast_nonpos.mpr ((neg_le_neg_iff.mp cmp).trans h)
    rw [total] at e; norm_num at e

omit [∀ i, DecidableEq (A i)] in
lemma repair_law (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i))
    (hw : ∀ i a, 0 ≤ (w i a : ℝ)) (l : Test A) :
    let μ := law (fun i a => (w i a : ℝ))
    mix μ (value (prepared w letters l)) = mix μ (value l) := by
  intro μ
  refine sum_congr rfl fun x _ => ?_
  rw [prepared_value]
  by_cases h : ∀ i, 0 < w i (x i)
  · rw [show repair w letters x = x from funext fun i => ite_eq_left (h i)]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have e : μ x = 0 := prod_eq_zero (mem_univ i) (le_antisymm (Rat.cast_nonpos.mpr hi) (hw i _))
    simp [e]

/-- No existence witness is used in defining the order, the repair or the output. -/
theorem supported_compression [Fintype U] [Nonempty U] (w : ∀ i, A i → ℚ)
    (letters : ∀ i, Roster (A i)) (order : Order I)
    (hw : ∀ i a, 0 ≤ (w i a : ℝ)) (total : ∀ i, ∑ a, (w i a : ℝ) = 1)
    (d : ℕ) (ρ : ℚ) (hp : 0 < ρ) (us : Roster U) (tests : U → Test A)
    (ht : ∀ u, Valid (tests u) d) :
    let D := (supported w letters order d ρ hp us tests).1
    let μ := law (fun i a => (w i a : ℝ))
    (∀ j, 0 < μ (D j)) ∧ ∀ u, ‖mix (uniform _) (fun j => value (tests u) (D j)) -
      mix μ (value (tests u))‖ ≤ (ρ : ℝ) := by
  refine ⟨fun _ => repair_pos w letters total _, fun u => ?_⟩
  have a := compress_error w letters order hw total d ρ hp us
    (fun u => prepared w letters (tests u)) (fun u => prepared_valid w letters (ht u)) u
  simp only [prepared_value,repair_law w letters hw] at a
  exact a

end ThresholdCounting.ProductPanel
