module

public import FormulaComposition.CountGreedy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Finset Blocks Function
open scoped Classical
noncomputable section

abbrev Input (k u : ℕ) := Fin k → Bits u
abbrev Piece (k u : ℕ) := Input k u → Bool → Bool
abbrev Rule := (Bool → Bool) → Option Bool
abbrev Letter (k u : ℕ) := (Input k u × Rule) ⊕ (Bits u × Bool)

variable {k u d : ℕ}

def readLine (P : Piece k u) (i : Fin k) : Letter k u → Bits u → Option Bool
  | .inl (x, q), z => q (P (update x i z))
  | .inr (y, b), z => if z = y then some b else none

def messages (k u : ℕ) : ℕ → Finset (List (Letter k u))
  | 0 => {[]}
  | n + 1 => insert [] ((univ ×ˢ messages k u n).image fun p => p.1 :: p.2)

theorem messages_card (k u n : ℕ) :
    (messages k u n).card ≤ (Fintype.card (Letter k u) + 1) ^ n := by
  induction n with
  | zero => simp [messages]
  | succ n ih =>
    rw [messages, pow_succ', add_mul, one_mul]
    refine (card_insert_le _ _).trans (Nat.add_le_add ((card_image_le).trans ?_) (Nat.one_le_pow _ _ (by omega)))
    rw [card_product, card_univ]
    exact Nat.mul_le_mul_left _ ih

theorem messages_mem (w : List (Letter k u)) (n : ℕ) (hw : w.length ≤ n) : w ∈ messages k u n := by
  induction n generalizing w with
  | zero => simp [messages, List.length_eq_zero_iff.mp (by omega : w.length = 0)]
  | succ n ih =>
    cases w with
    | nil => exact mem_insert_self _ _
    | cons a w => exact mem_insert_of_mem (mem_image.mpr ⟨(a, w), mem_product.mpr
        ⟨mem_univ _, ih w (Nat.le_of_succ_le_succ hw)⟩, rfl⟩)

def rows (d : ℕ) (P : Piece k u) (i : Fin k) :=
  (messages k u (2 * (2 ^ u / d))).image (paint (readLine P i))

def Pins (d : ℕ) (R : Tables k (Bits u)) (P : Piece k u) (i : Fin k) := R i ∈ rows d P i

private theorem correct (P : Piece k u) (i : Fin k) (r : Bits u → Bool)
    (w : List (Letter k u)) (s : Finset (Bits u)) :
    ∃ v : List (Letter k u), v.length ≤ w.length + s.card ∧
      ∀ z, paint (readLine P i) v z = if z ∈ s then r z else paint (readLine P i) w z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨w, by simp, by simp⟩
  | @insert y s hy ih =>
    obtain ⟨v, hv, he⟩ := ih
    refine ⟨.inr (y, r y) :: v, by simp [card_insert_of_notMem hy]; omega, fun z => ?_⟩
    by_cases hz : z = y <;> simp [paint, readLine, hz, he]

/-- A line in the input grid after some coordinates have been fixed. -/
def Live (R : Tables k (Bits u)) (F : Input k u → Input k u) (T : Input k u → Bool)
    (i : Fin k) := ∀ x, (∀ z, F (update x i z) = update (F x) i z) ∧
      ∃ b : Bool, ∀ z, T (update x i z) = xor b (R i z)

theorem Live.fix {R : Tables k (Bits u)} {F : Input k u → Input k u} {T : Input k u → Bool}
    {i j : Fin k} (h : Live R F T j) (hne : j ≠ i) (z : Bits u) :
    Live R (fun x => F (update x i z)) (fun x => T (update x i z)) j := by
  intro x
  obtain ⟨hf, b, hb⟩ := h (update x i z)
  refine ⟨fun a => ?_, b, fun a => ?_⟩
  · change F (update (update x j a) i z) = _
    rw [update_comm hne]; exact hf a
  · change T (update (update x j a) i z) = _
    rw [update_comm hne]; exact hb a

def Margin (u d : ℕ) (δ p : ℝ) := 0 < d ∧ 0 ≤ p ∧ (d : ℝ) / 2 ^ u + δ ≤ p / d

/-- Decoding from an arbitrary masked output of a piece. The mask need
not be independent of the input or the row; only the local rule is fixed. -/
theorem thin {R : Tables k (Bits u)} {P : Piece k u} {F : Input k u → Input k u}
    {T : Input k u → Bool} {i : Fin k} {δ p : ℝ} (h : Live R F T i) (m : Margin u d δ p)
    (hm : ¬Pins d R P i) (E : Input k u → Prop) (he : prob E ≤ δ)
    (q : Rule) (hq : ∀ x, ¬E x → ∀ b, q (P (F x)) = some b → b = T x) :
    ∃ z, prob (fun x => q (P (F (update x i z))) ≠ none ∨ E (update x i z)) ≤ p := by
  choose b hb using fun x => (h x).2
  let a (x : Input k u) : Letter k u := .inl (F x, fun t => (q t).map (xor (b x)))
  let M (x : Input k u) (z : Bits u) := q (P (F (update x i z))) ≠ none ∨ E (update x i z)
  have hg (x : Input k u) (z : Bits u) (hx : ¬E (update x i z)) :
      readLine P i (a x) z = @ite (Option Bool) (M x z) (Classical.propDecidable _) (some (R i z)) none := by
    simp only [a, readLine, ← (h x).1 z, M, hx, or_false]
    cases ht : q (P (F (update x i z))) with
    | none => simp
    | some t => rw [hq _ hx _ ht, hb]; simp
  have hp : expUnif (fun z => prob (fun x => E (update x i z))) ≤ δ :=
    (resample i (fun x => bit (E x))).le.trans he
  rcases overwrite_or_slice (readLine P i) (R i) a M (fun x z => E (update x i z)) d p δ
      (by simpa [Bits] using m.2.2) m.1 hp hg with ⟨w, hw, hc⟩ | hh
  · exfalso
    apply hm
    obtain ⟨v, hv, ev⟩ := correct P i (R i) w (univ.filter fun z => paint (readLine P i) w z ≠ R i z)
    rw [show Fintype.card (Bits u) = 2 ^ u by simp [Bits]] at hw hc
    have lw := (Nat.le_div_iff_mul_le m.1).mpr (by rwa [mul_comm] : w.length * d ≤ 2 ^ u)
    have lc := (Nat.le_div_iff_mul_le m.1).mpr ((Nat.mul_comm _ _).le.trans hc)
    refine mem_image.mpr ⟨v, messages_mem v _ (by omega), funext fun z => ?_⟩
    rw [ev]; by_cases hh : paint (readLine P i) w z = R i z <;> simp [hh]
  · exact hh

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.thin
