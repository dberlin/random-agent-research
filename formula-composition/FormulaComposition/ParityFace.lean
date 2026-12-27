module

public import FormulaComposition.IndependentBlocks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Blocks

open Finset
open scoped Classical

variable {k m s u : ℕ}

noncomputable def outer (z : Bits s) : Bool := decide ((∏ j, boolSign (z j)) = -1)

def IsParity (h : Bits s → Bool) : Prop := h = outer ∨ h = fun z => !(outer z)

/-- The realizable outer faces can be tested without choosing any inverse
of the local tables on the retained coordinates. -/
def HasParity (e : Group s k) (Y : Fin k → Set Bool) (h : Bits k → Bool) : Prop :=
  ∃ y : Bits k, (∀ p, y p ∈ Y p) ∧ IsParity (h ∘ fill e y)

theorem face_of_parity {e : Group s k} {R : Tables k (Bits u)} {h : Bits k → Bool}
    (hp : HasParity e (fun p => Set.range (R p)) h) : Face R h e := by
  obtain ⟨y, hy, he⟩ := hp
  choose v hv using (show ∀ p, ∃ x, R p x = y p from hy)
  have heq (x : Fin s → Bits u) : (fun p => R p (fill e v x p)) =
      fill e y (fun j => R (e j) (x j)) := by
    funext p
    by_cases hm : ∃ j, e j = p
    · obtain ⟨j, rfl⟩ := hm
      simp
    · rw [fill_out _ _ _ _ hm, fill_out _ _ _ _ hm, hv]
  rcases he with he | he
  · refine ⟨v, false, fun x => ?_⟩
    rw [heq, Bool.false_xor]
    exact congrFun he (fun j => R (e j) (x j))
  · refine ⟨v, true, fun x => ?_⟩
    rw [heq, Bool.true_xor]
    exact congrFun he (fun j => R (e j) (x j))

private theorem miss_single (s : ℕ) :
    expUnif (fun h : Bits s → Bool => if ¬IsParity h then (1 : ℝ) else 0) =
      1 - 2 / (2 : ℝ) ^ (2 ^ s : ℕ) := by
  have hd : (outer : Bits s → Bool) ≠ (fun z => !(outer z)) := by
    intro h
    have eq := congrFun h (fun _ => false)
    exact (Bool.not_eq_self _).mp eq.symm
  have hind (h : Bits s → Bool) :
      (if ¬ IsParity h then (1 : ℝ) else 0) = 1 -
        ((if h = outer then 1 else 0) + (if h = (fun z => !(outer z)) then 1 else 0)) := by
    by_cases a : h = outer
    · simp [a, IsParity, hd]
    · by_cases b : h = (fun z => !(outer z)) <;> simp [IsParity, a, b, Ne.symm hd]
  unfold expUnif
  simp_rw [hind]
  rw [sum_sub_distrib, sum_add_distrib]
  simp [Bits]
  field_simp
  ring

private theorem no_row {A : Type} [Fintype A] [DecidableEq A] (s : ℕ) :
    expUnif (fun H : A → Bits s → Bool => if ∀ a, ¬ IsParity (H a) then (1 : ℝ) else 0) =
      (1 - 2 / (2 : ℝ) ^ (2 ^ s : ℕ)) ^ Fintype.card A := by
  let w := fun h : Bits s → Bool => if ¬IsParity h then (1 : ℝ) else 0
  have hw : expUnif w = 1 - 2 / (2 : ℝ) ^ (2 ^ s : ℕ) := miss_single s
  have he (H : A → Bits s → Bool) : (if ∀ a, ¬ IsParity (H a) then (1 : ℝ) else 0) =
      ∏ a, w (H a) := by
    split
    · next h => simp [w, h]
    · next h =>
      push Not at h
      obtain ⟨a, ha⟩ := h
      exact (prod_eq_zero (mem_univ a) (by simp [w, ha])).symm
  simp_rw [he]
  rw [expUnif_pi (fun _ : A => w)]
  simp [hw]

theorem miss_faces (e : Group s k) (Y : Fin k → Set Bool) (hy : ∀ p, (Y p).Nonempty)
    (S : Finset (Fin k)) (hfree : ∀ p ∈ S, ∀ b, b ∈ Y p)
    (hdis : ∀ p ∈ S, ¬∃ j, e j = p) :
    prob (fun h => ¬ HasParity e Y h) ≤
      (1 - 2 / (2 : ℝ) ^ (2 ^ s : ℕ)) ^ (2 ^ S.card : ℕ) := by
  choose y hy' using hy
  let v (a : S → Bool) (p : Fin k) := if h : p ∈ S then a ⟨p, h⟩ else y p
  have hv (a : S → Bool) (p : Fin k) : v a p ∈ Y p := by
    unfold v
    split
    · next hp => exact hfree p hp _
    · exact hy' _
  let T (p : (S → Bool) × Bits s) := fill e (v p.1) p.2
  have ht : Function.Injective T := by
    rintro ⟨a, x⟩ ⟨b, z⟩ he
    change fill e (v a) x = fill e (v b) z at he
    refine Prod.ext (funext fun p => ?_) (funext fun j => ?_)
    · have ep := congrFun he p.val
      rw [fill_out _ _ _ _ (hdis _ p.property), fill_out _ _ _ _ (hdis _ p.property)] at ep
      simpa [v, p.property] using ep
    · simpa using congrFun he (e j)
  let bad (H : (S → Bool) → Bits s → Bool) := if ∀ a, ¬IsParity (H a) then (1 : ℝ) else 0
  have he := mean_subarray (X := Bool) (show (S → Bool) × Bits s ↪ Bits k from ⟨T, ht⟩)
    (fun H => bad (Function.curry H))
  have hc := mean_equiv (Equiv.curry (S → Bool) (Bits s) Bool)
    (fun H => bad (Function.curry H)) bad (fun _ => rfl)
  have hn : expUnif bad = (1 - 2 / (2 : ℝ) ^ (2 ^ s : ℕ)) ^ (2 ^ S.card : ℕ) := by
    have hh := no_row (A := S → Bool) s
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hh
    exact hh
  refine le_trans ?_ (he.trans (hc.trans hn)).le
  apply expUnif_mono
  intro h
  split
  · next hbad =>
    apply le_of_eq
    symm
    unfold bad
    apply ite_eq_left
    exact fun a ha => hbad ⟨v a, hv a, ha⟩
  · unfold bad; split <;> norm_num

end FormulaComposition.Blocks
