module

public import FormulaComposition.CompleteTriples
public import FormulaComposition.RegularTables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace FormulaComposition.Blocks

open Finset Real
open scoped Classical

variable {k m s u r : ℕ} {L a : ℝ}

def Computes (R : Tables k (Bits u)) (h : Bits k → Bool) (L : ℝ) : Prop :=
  ∃ f : RawFormula (Coord k u), f.leaves ≤ L ∧ ∀ x, f.eval (flatten x) = h (fun p => R p (x p))

def Poor (L : ℝ) (R : Tables s (Bits u)) : Prop :=
  Easy R L ∨ ¬∀ j, Function.Surjective (R j)

noncomputable def good (E : Fin m × Fin s ↪ Fin k) (L : ℝ) (R : Tables k (Bits u)) :=
  univ.filter fun i => ¬Poor L (R ∘ part E i)

private theorem many_poor (E : Fin m × Fin s ↪ Fin k)
    (hp : prob (Poor (s := s) (u := u) L) ≤ exp (-a)) (ha : 0 ≤ a) (r : ℕ) :
    prob (fun R : Tables k (Bits u) => (good E L R).card < r) ≤ exp (m - a * (m - (r : ℝ))) := by
  refine le_trans (prob_mono ?_) (many_bad E _ hp _ ha)
  intro R h
  have he := card_filter_add_card_filter_not (s := univ)
    (fun i => Poor L (R ∘ part E i))
  rw [card_univ, Fintype.card_fin] at he
  unfold good at h
  rw [sub_lt_iff_lt_add]
  have hm : m < (univ.filter (fun i => Poor L (R ∘ part E i))).card + r := by omega
  exact_mod_cast hm

private theorem no_small {E : Fin m × Fin s ↪ Fin k} {R : Tables k (Bits u)} {h : Bits k → Bool}
    (hL : 0 ≤ L) (hr : 1 ≤ r) (hg : r ≤ (good E L R).card)
    (hf : ∀ i ∈ good E L R, Face R h (part E i)) : ¬Computes R h (r * L) := by
  rintro ⟨f, hl, he⟩
  have hh (i) (hi : i ∈ good E L R) : Face R h (part E i) ∧ ¬ Easy (R ∘ part E i) L :=
    ⟨hf i hi, fun hh => (mem_filter.mp hi).2 (.inl hh)⟩
  exact not_lt.mpr (hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) hL))
    (charge E f he _ (card_pos.mp (hr.trans hg)) hh)

private theorem face_bound (E : Fin m × Fin s ↪ Fin k) (R : Tables k (Bits u))
    (hg : r ≤ (good E L R).card) (i : Fin m) :
    prob (fun h => ¬ Face R h (part E i)) ≤
      (1 - 2 / (2 : ℝ) ^ (2 ^ s : ℕ)) ^ (2 ^ ((r - 1) * s) : ℕ) := by
  let J := (good E L R).erase i
  let S := (J ×ˢ (univ : Finset (Fin s))).image E
  have hfree (p) (hp : p ∈ S) (b : Bool) : b ∈ Set.range (R p) := by
    obtain ⟨⟨l, j⟩, hlj, rfl⟩ := mem_image.mp hp
    have hl := (mem_erase.mp (mem_product.mp hlj).1).2
    have h : ∀ j, Function.Surjective ((R ∘ part E l) j) := by
      by_contra hn
      exact (mem_filter.mp hl).2 (.inr hn)
    exact h j b
  have hdis (p) (hp : p ∈ S) : ¬∃ j, part E i j = p := by
    obtain ⟨⟨l, j⟩, hlj, rfl⟩ := mem_image.mp hp
    rintro ⟨b, hb⟩
    exact (mem_erase.mp (mem_product.mp hlj).1).1 (Prod.mk.inj (E.injective hb.symm)).1
  have hs : (r - 1) * s ≤ S.card := by
    unfold S
    rw [card_image_of_injective _ E.injective, card_product,
      card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ((Nat.sub_le_sub_right hg _).trans (pred_card_le_card_erase))
  refine le_trans (prob_mono fun _ hn hh => hn (face_of_parity hh))
    ((miss_faces (part E i) _ (fun p => Set.range_nonempty (R p)) S hfree hdis).trans ?_)
  have h2 : (2 : ℝ) ≤ 2 ^ (2 ^ s : ℕ) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ 2 ^ s from Nat.one_le_two_pow)
  exact pow_le_pow_of_le_one (sub_nonneg.mpr ((div_le_one (by positivity)).mpr h2))
    (sub_le_self _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hs)

/-- Disjoint block lift with a finite failure bound and no upper bound on `k`.
The same groups certify hardness for each of the two outer laws. -/
theorem partition_lift (E : Fin m × Fin s ↪ Fin k) (hL : 0 ≤ L)
    (hp : prob (Poor (s := s) (u := u) L) ≤ exp (-a)) (ha : 0 ≤ a) (hr : 1 ≤ r) :
    prob (fun R : Tables k (Bits u) => Easy R (r * L)) ≤ exp (m - a * (m - (r : ℝ))) ∧
    prob (fun p : Tables k (Bits u) × (Bits k → Bool) => Computes p.1 p.2 (r * L)) ≤
      exp (m - a * (m - (r : ℝ))) +
      m * (1 - 2 / (2 : ℝ) ^ (2 ^ s : ℕ)) ^ (2 ^ ((r - 1) * s) : ℕ) := by
  have hb := many_poor E hp ha r
  constructor
  · refine le_trans (prob_mono ?_) hb
    intro R he
    exact lt_of_not_ge fun hg => no_small (h := outer) hL hr hg (fun _ _ => parity_face _ _) he
  · let c := (m : ℝ) * (1 - 2 / (2 : ℝ) ^ (2 ^ s : ℕ)) ^ (2 ^ ((r - 1) * s) : ℕ)
    have bound (R : Tables k (Bits u)) : prob (fun h => Computes R h (r * L)) ≤
        (if (good E L R).card < r then 1 else 0) + c := by
      split
      · have h2 : (2 : ℝ) ≤ 2 ^ (2 ^ s : ℕ) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ 2 ^ s from Nat.one_le_two_pow)
        have hn : 0 ≤ 1 - 2 / (2 : ℝ) ^ (2 ^ s : ℕ) :=
          sub_nonneg.mpr ((div_le_one (by positivity)).mpr h2)
        refine le_trans ?_ (le_add_of_nonneg_right (by unfold c; positivity))
        exact le_trans (expUnif_mono fun _ => by split <;> norm_num)
          (expUnif_const (X := Bits k → Bool) 1).le
      · next hn =>
        rw [zero_add]
        have hg := le_of_not_gt hn
        have hu' := prob_union univ (fun i h => ¬ Face R h (part E i))
          _ (fun i _ => face_bound E R hg i)
        rw [card_univ, Fintype.card_fin] at hu'
        refine le_trans (prob_mono ?_) hu'
        intro h he
        by_contra hnone
        exact no_small hL hr hg (fun i _ => by by_contra hm; exact hnone ⟨i, mem_univ _, hm⟩) he
    unfold prob
    rw [mean_pair]
    refine (expUnif_mono bound).trans ?_
    rw [expUnif_add, expUnif_const]
    refine add_le_add (le_trans (expUnif_mono ?_) hb) le_rfl
    intro R
    by_cases h : (good E L R).card < r <;> simp [h]

end FormulaComposition.Blocks
