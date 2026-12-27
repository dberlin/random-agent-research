module

public import FormulaComposition.SelectorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Selector

open FormulaComposition.Count Finset Function Blocks Filter Real
open scoped Classical
noncomputable section

variable {k u s : ℕ} {R : Tables k (Bits u)} {h : Bits k → Bool} {ε : ℝ}

/-- The mass of an undirected edge may be split arbitrarily between
its two orientations. Both orientations consume capacity at both ends. -/
structure Matching (h : Bits k → Bool) (w : Fin k → Fin k → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  support : ∀ i j, ¬Edge h i j → w i j = 0
  load : ∀ i, ∑ j, (w i j + w j i) ≤ 1

def fractional (h : Bits k → Bool) : ℝ :=
  sSup {x | ∃ w, Matching h w ∧ ∑ i, ∑ j, w i j = x}

theorem dual (z : Fin k → ℝ) {a : ℝ} (ha : 0 < a)
    (hz : ∀ i, 0 ≤ z i) (he : ∀ i j, Edge h i j → a ≤ z i + z j) :
    fractional h * a ≤ ∑ i, z i := by
  apply (le_div_iff₀ ha).mp
  refine csSup_le ⟨0,(fun _ _ => 0),⟨by simp,by simp,by simp⟩,by simp⟩ ?_
  rintro x ⟨w,hw,rfl⟩
  apply (le_div_iff₀ ha).mpr
  calc
    _ ≤ ∑ i, ∑ j, w i j * (z i + z j) := by
      simp only [sum_mul]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases h' : Edge h i j
      · exact mul_le_mul_of_nonneg_left (he i j h') (hw.nonneg i j)
      · simp [hw.support i j h']
    _ = ∑ i, (∑ j, (w i j + w j i)) * z i := by
      simp only [mul_add, sum_mul, add_mul, sum_add_distrib]
      congr 1; rw [sum_comm]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_of_le_one_left (hz i) (hw.load i)

def weight (i : Fin k) : RawFormula (Coord k u) → ℕ
  | .const _ => 0
  | .var p => if p.1 = i then 1 else 0
  | .not f => weight i f
  | .and f g | .or f g => weight i f + weight i g

theorem total (f : RawFormula (Coord k u)) : ∑ i, weight i f = f.leaves := by
  induction f <;> simp_all [RawFormula.leaves,weight,sum_add_distrib]

theorem cost (a : Blocks.Group s k) (y : Input k u) (f : RawFormula (Coord k u)) :
    (restrict a y f).leaves = ∑ j, weight (a j) f := by
  induction f with
  | var p =>
    by_cases hp : ∃ j, a j = p.1
    · obtain ⟨j,hj⟩ := hp
      rw [Blocks.restrict,dite_eq_left (show ∃ l, a l = p.1 from ⟨j,hj⟩)]
      simp [weight,RawFormula.leaves,← hj,a.injective.eq_iff]
    · have hn (j) : p.1 ≠ a j := fun h' => hp ⟨j,h'.symm⟩
      rw [Blocks.restrict,dite_eq_right hp]
      simp [weight,RawFormula.leaves,hn]
  | _ => simp_all [Blocks.restrict,RawFormula.leaves,weight,sum_add_distrib]

theorem face_cost (hs : ∀ i, Surjective (R i)) (f : RawFormula (Coord k u))
    (hf : ∀ x, f.eval (flatten x) = h (fun i => R i (x i)))
    {a : Blocks.Group s k} (ha : HasParity a (fun _ => Set.univ) h)
    {L : ℝ} (hl : ¬Easy (R ∘ a) L) : L < ∑ j, (weight (a j) f : ℝ) := by
  obtain ⟨y,_,hy⟩ := ha
  have hp : Face R h a := face_of_parity ⟨y,fun i => hs i _,hy⟩
  obtain ⟨w,t,ht,he⟩ := easy_of_face hp f hf
  rw [cost,Nat.cast_sum] at ht
  exact lt_of_not_ge fun hn => hl ⟨t,ht.trans hn,he⟩

theorem scaled (c : ℝ) (u : ℕ) : size c u = c * size 1 u := by unfold size; ring

theorem match_bound (hu : 2 ≤ u) (he : 0 < ε) (hs : ∀ i, Surjective (R i))
    (h₁ : ∀ a : Blocks.Group 1 k, ¬Easy (R ∘ a) (size (1-ε) u))
    (h₂ : ∀ a : Blocks.Group 2 k, ¬Easy (R ∘ a) (size (3+4/10^25) u))
    (hh : Essential h) (f : RawFormula (Coord k u))
    (hf : ∀ x, f.eval (flatten x) = h (fun i => R i (x i))) :
    size (k + (1+4/10^25) * fractional h - k*ε) u ≤ f.leaves := by
  let z (i : Fin k) := (weight i f : ℝ) - size (1-ε) u
  have hz (i) : 0 ≤ z i := by
    apply sub_nonneg.mpr
    have hp := face_cost hs f hf (hh.parity i) (h₁ _)
    rw [Fin.sum_univ_one] at hp
    exact hp.le
  have hu' : 1 < (u : ℝ) := by exact_mod_cast (by omega : 1 < u)
  have hp : 0 < size 1 u := div_pos (by positivity) (div_pos (log_pos hu') (log_pos (by norm_num)))
  have hn := dual (h := h) z (show 0 < (1+4/10^25)*size 1 u by positivity) hz (by
    intro i j hij
    obtain ⟨a,ha,hij⟩ := hij
    have ht := face_cost hs f hf ha (h₂ _)
    rw [Fin.sum_univ_two,scaled] at ht
    unfold z
    rw [scaled (1-ε)]
    rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> linarith [mul_pos he hp])
  simp only [z,sum_sub_distrib,← Nat.cast_sum,total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hn
  rw [scaled (1-ε)] at hn
  rw [scaled]; linarith

end
end FormulaComposition.Selector

#print axioms FormulaComposition.Selector.match_bound
