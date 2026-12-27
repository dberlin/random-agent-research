module

public import FormulaComposition.ParityFace
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Blocks

open Finset
open scoped Classical

variable {k s u : ℕ}

theorem outer_sign (z : Bits k) : boolSign (outer z) = ∏ j, boolSign (z j) := by
  exact sign_xorValue (fun i (_ : Unit) => z i) (fun _ => ())

private theorem sign_inj {a b : Bool} (h : boolSign a = boolSign b) : a = b := by
  cases a <;> cases b <;> first | rfl | norm_num [boolSign] at h

theorem parity_face (R : Tables k (Bits u)) (e : Group s k) : Face R outer e := by
  let y : Bits k := fun p => R p (fun _ => false)
  let S := univ.image e
  let c := ∏ p ∈ univ \ S, boolSign (y p)
  have hc : |c| = 1 := by simp [c, abs_prod]
  have he (x : Bits s) : boolSign (outer (fill e y x)) = c * boolSign (outer x) := by
    rw [outer_sign, outer_sign, ← prod_sdiff (subset_univ S)]
    congr 1
    · apply prod_congr rfl
      intro p hp
      rw [fill_out]
      simpa [S] using (mem_sdiff.mp hp).2
    · unfold S
      rw [prod_image e.injective.injOn]
      simp
  apply face_of_parity
  refine ⟨y, fun p => ⟨fun _ => false, rfl⟩, ?_⟩
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hc with h | h
  · exact .inl (funext fun x => sign_inj (by simpa [h] using he x))
  · right
    funext x
    apply sign_inj
    simp only [Function.comp_apply, he, h]
    cases outer x <;> norm_num [boolSign]

/-- Every triple of coordinates has a parity (or complemented parity)
restriction. Using an embedding records explicitly which inputs remain. -/
def Complete (s : ℕ) (h : Bits k → Bool) : Prop :=
  ∀ I : Finset (Fin k), I.card = s → ∃ e : Group s k,
    univ.image e = I ∧ HasParity e (fun _ => Set.univ) h

theorem incomplete_bound (s k : ℕ) :
    prob (fun h : Bits k → Bool => ¬ Complete s h) ≤
      (k.choose s : ℝ) * (1 - 2 / (2 : ℝ) ^ (2 ^ s : ℕ)) ^ (2 ^ (k - s) : ℕ) := by
  let P (I : Finset (Fin k)) (h : Bits k → Bool) :=
    ¬∃ e : Group s k, univ.image e = I ∧ HasParity e (fun _ => Set.univ) h
  have hI (I : Finset (Fin k)) (hi : I ∈ powersetCard s univ) :
      prob (P I) ≤ (1 - 2 / (2 : ℝ) ^ (2 ^ s : ℕ)) ^ (2 ^ (k - s) : ℕ) := by
    have hs := (mem_powersetCard.mp hi).2
    let E := (Fintype.equivFinOfCardEq (show Fintype.card I = s by simpa using hs)).symm
    let e : Group s k := ⟨fun j => (E j).val, fun _ _ h => E.injective (Subtype.ext h)⟩
    have he : univ.image e = I := by
      ext p
      constructor
      · intro hp
        obtain ⟨j, _, rfl⟩ := mem_image.mp hp
        exact (E j).property
      · intro hp
        obtain ⟨j, hj⟩ := E.surjective ⟨p, hp⟩
        exact mem_image.mpr ⟨j, mem_univ _, congrArg Subtype.val hj⟩
    have hdis (p) (hp : p ∈ univ \ I) : ¬∃ j, e j = p := by
      rintro ⟨j, rfl⟩
      exact (mem_sdiff.mp hp).2 (E j).property
    have hb := miss_faces e (fun _ => Set.univ) (fun _ => Set.univ_nonempty)
      (univ \ I) (fun _ _ _ => Set.mem_univ _) hdis
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hs] at hb
    exact le_trans (prob_mono fun _ hh hp => hh ⟨e, he, hp⟩) hb
  have hb := prob_union (powersetCard s univ) P _ hI
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hb
  refine le_trans (prob_mono ?_) hb
  intro h hh
  unfold Complete at hh
  push Not at hh
  obtain ⟨I, hi, hI'⟩ := hh
  refine ⟨I, mem_powersetCard.mpr ⟨subset_univ _, hi⟩, ?_⟩
  rintro ⟨e, he, hpe⟩
  exact hI' e he hpe

theorem incomplete_triples (k : ℕ) :
    prob (fun h : Bits k → Bool => ¬ Complete 3 h) ≤
      (k.choose 3 : ℝ) * (127 / 128) ^ (2 ^ (k - 3) : ℕ) := by
  convert incomplete_bound 3 k using 3
  norm_num

end FormulaComposition.Blocks
