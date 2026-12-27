module

public import FormulaComposition.EntropyTwo
public import FormulaComposition.EntropySlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count
open Finset Real Filter FormulaComposition.Entropy Blocks
open scoped Classical
noncomputable section

theorem resistant_two : ∀ᶠ u : ℕ in atTop, prob (fun R : Tables 3 (Bits u) =>
    ¬Resistant R 2 (noise (1/2) u) (size (3+1/10^19) u)) ≤ exp (-(1/10^16)*info u) := by
  let M := (Fintype.card (Group 2 3) : ℝ)
  filter_upwards [small_fits_two,info_large M (by norm_num : (0:ℝ) < 1/10^15-1/10^16)] with u h hm
  let P (R : Tables 2 (Bits u)) := ∃ t : Tree 2 u,
    (t.leaves : ℝ) ≤ size (3+1/10^19) u ∧ Fits R (noise (1/2) u) (sub t)
  have hb (e : Group 2 3) (_ : e ∈ univ) : prob (fun R => P (R ∘ e)) ≤ exp (-(1/10^15) * info u) :=
    (mean_subarray e (fun R => bit (P R))).le.trans h
  have ht := prob_union univ _ _ hb
  rw [card_univ] at ht
  refine (prob_mono ?_).trans (ht.trans ?_)
  · intro R hR
    unfold Resistant at hR; push Not at hR
    obtain ⟨I,hi,t,hf,hl⟩ := hR
    let E := (Fintype.equivFinOfCardEq (show Fintype.card I = 2 by simpa using hi)).symm
    let e : Group 2 3 := ⟨fun j => (E j).val, fun _ _ hh => E.injective (Subtype.ext hh)⟩
    have heq : univ.image e = I := by
      ext i
      constructor
      · intro h; obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact (E j).property
      intro h
      obtain ⟨j,hj⟩ := E.surjective ⟨i,h⟩
      exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩
    rw [← heq] at hf
    obtain ⟨w,hw,ew⟩ := hf.restrict e
    exact ⟨e,mem_univ _,w,(Nat.cast_le.mpr hw).trans hl,ew⟩
  have hi : M ≤ exp ((1/10^15-1/10^16)*info u) := by linarith [add_one_le_exp ((1/10^15-1/10^16)*info u)]
  refine (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]; linarith

theorem theorem8_three : ∀ᶠ u : ℕ in atTop,
    prob (fun R : Tables 3 (Bits u) => Easy R (size (5 + 1/10^26) u)) ≤
      (2:ℝ)^(-(1/10^24:ℝ) * 2^u) := by
  filter_upwards [resistant_two,good_eventually 3 (by norm_num : (1/10^22:ℝ) < 1/10^21),
    middle_rare,scale_eventually (by norm_num : (0:ℝ) ≤ 0) (by norm_num),
    noise_dominate (by norm_num : (0:ℝ) < 1/2) 2 4, eventually_ge_atTop 2,price_small 3 zero_lt_one,
    size_convert (by decide : 1 ≤ 3) (5+1/10^26) (by norm_num : (0:ℝ) < 1/10^22),
    tail_add (by norm_num : (1/10^23:ℝ) < 1/10^16) (by norm_num : (1/10^23:ℝ) < 1/10^22),
    tail_add (by norm_num : (1/10^24:ℝ) < 1/10^23) (by norm_num : (1/10^24:ℝ) < 1/10^14)]
    with u hr hg hm hs hd hu hv hc h1 h2
  let P (R : Source u) := ¬Resistant R 2 (noise (1/2) u) (size (3+1/10^19) u)
  let Q (R : Source u) := ¬Good (u^2) (cap 3 u) (price 3 u) (1/10^21) R
  rw [← failure_pow]
  refine (Smooth.prob_split (P := fun R => P R ∨ Q R)
    (Q := fun R => ∃ z : Fin 3 × Bool, Middle z.1 z.2 R) ?_).trans
    ((add_le_add ((Smooth.prob_split (P := P) (Q := Q) (fun _ h => h)).trans
      ((add_le_add hr hg).trans h1)) hm).trans h2)
  intro R h
  by_cases hp : P R ∨ Q R
  · exact .inl hp
  simp only [P,Q,not_or,not_not] at hp
  exact .inr (middle_exists ⟨hp.2,hs,fun I hi t ht => hp.1 I hi t (ht.relax hd)⟩ hu hv (by linarith) h)

end
end FormulaComposition.Count

#check FormulaComposition.Count.theorem8_three
#print axioms FormulaComposition.Count.theorem8_three
