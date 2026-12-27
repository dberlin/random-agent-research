module

public import FormulaComposition.CountPairs
public import FormulaComposition.CountCut
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Finset Real
open scoped Classical
noncomputable section

variable {k u d n m : ℕ} {R : Tables k (Bits u)} {A : Piece k u}

abbrev Plan (k u d : ℕ) := Fin k → ↥(messages k u (2 * (2 ^ u / d)))

def recover (A : Piece k u) (w : Plan k u d) : Tables k (Bits u) :=
  fun i => paint (readLine A i) (w i).val

theorem plan_exists {J : Finset (Fin k)} (h : ExceptRows d R A J) :
    ∃ w : Plan k u d, ∀ i ∉ J, recover A w i = R i := by
  have hi (i : Fin k) : ∃ w : ↥(messages k u (2 * (2 ^ u / d))),
      i ∉ J → paint (readLine A i) w.val = R i := by
    by_cases ht : i ∈ J
    · exact ⟨⟨[], messages_mem _ _ (Nat.zero_le _)⟩, fun hh => (hh ht).elim⟩
    obtain ⟨w, hw, he⟩ := mem_image.mp (h i ht)
    exact ⟨⟨w, hw⟩, fun _ => he⟩
  choose w hw using hi
  exact ⟨w, hw⟩

theorem key_exists {J : Finset (Fin k)} (h : ExceptRows d R A J) :
    ∃ w : Plan k u d, eraseKey J (recover A w) = eraseKey J R := by
  obtain ⟨w, hw⟩ := plan_exists h
  refine ⟨w, funext fun i => ?_⟩
  by_cases hi : i ∈ J
  · simp [eraseKey, hi]
  · simp [eraseKey, hi, hw i hi]

def pieces (k u n : ℕ) := (atomCover (Option (Coord k u)) (n + 1)).image asPiece

theorem Can.mem (h : Can n A) : A ∈ pieces k u n := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨f, hf, he⟩ := atomCover_complete (show Atom _ (n + 1) from ⟨t, ht⟩)
  exact mem_image.mpr ⟨f, hf, funext fun _ => funext fun _ => he _⟩

def Cause (u d n m : ℕ) (J K : Finset (Fin k)) (R : Tables k (Bits u)) :=
  ∃ (A B : Piece k u) (f : Option Rule), Can n A ∧ Can m B ∧
    ExceptRows d R A J ∧ ExceptRows d R B J ∧ ExceptRows d R (joint f A B) K

def alpha (k u : ℕ) : ℝ := 16 * ((k : ℝ) * u + 1)

theorem pieces_card (k u n : ℕ) : ((pieces k u n).card : ℝ) ≤ (alpha k u) ^ (n + 1) := by
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  exact atomCover_card (by omega) ((k : ℝ) * u + 1) (le_add_of_nonneg_left (by positivity)) (by simp [Coord])

/-- One transcript per component, a third for the joint recovery, plus
the `K` exceptional rows for the joint recovery only. -/
theorem cause_sq (u d n m : ℕ) (J K : Finset (Fin k)) :
    (((univ.filter (Cause u d n m J K)).card : ℝ)) ^ 2 ≤
      ((2 : ℝ) ^ (2 ^ u : ℕ)) ^ J.card * ((2 : ℝ) ^ (2 ^ u : ℕ)) ^ K.card *
      (alpha k u) ^ (n + 1) * (alpha k u) ^ (m + 1) * (Fintype.card (Plan k u d) : ℝ) ^ 3 *
      Fintype.card (Option Rule) := by
  let U := univ.filter (Cause u d n m J K)
  let S := pieces k u n ×ˢ (univ : Finset (Plan k u d × Plan k u d × (K → Bits u → Bool) × Option Rule))
  let T := pieces k u m ×ˢ (univ : Finset (Plan k u d))
  let out (a : Piece k u × Plan k u d × Plan k u d × (K → Bits u → Bool) × Option Rule)
      (b : Piece k u × Plan k u d) (i : Fin k) : Bits u → Bool :=
    if hi : i ∈ K then a.2.2.2.1 ⟨i, hi⟩ else recover (joint a.2.2.2.2 a.1 b.1) a.2.2.1 i
  have hc := pair_card U S T (eraseKey J) (fun a => eraseKey J (recover a.1 a.2.1))
    (fun b => eraseKey J (recover b.1 b.2)) out _ (by positivity : 0 ≤ ((2 : ℝ) ^ (2 ^ u : ℕ)) ^ J.card)
    (erase_fiber U J) (by
      intro R hR
      obtain ⟨A, B, f, ha, hb, pa, pb, pc⟩ := (mem_filter.mp hR).2
      obtain ⟨wa, ea⟩ := key_exists pa
      obtain ⟨wb, eb⟩ := key_exists pb
      obtain ⟨wc, ec⟩ := plan_exists pc
      refine ⟨(A, wa, wc, (fun i : K => R i), f), mem_product.mpr ⟨ha.mem, mem_univ _⟩,
        (B, wb), mem_product.mpr ⟨hb.mem, mem_univ _⟩, ea, eb, funext fun i => ?_⟩
      by_cases hi : i ∈ K
      · simp [out, hi]
      · simp [out, hi, ec i hi])
  refine hc.trans ?_
  simp only [S, T, card_product, card_univ, Fintype.card_prod, Nat.cast_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pieces_card k u n)
    (by positivity)) (by positivity)) (mul_le_mul_of_nonneg_right (pieces_card k u m)
    (by positivity)) (by positivity) (by unfold alpha; positivity)).trans ?_
  have hk : Fintype.card (K → Bits u → Bool) = (2 ^ (2 ^ u : ℕ)) ^ K.card := by simp [Bits]
  rw [hk]; push_cast; exact le_of_eq (by ring)

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.cause_sq
