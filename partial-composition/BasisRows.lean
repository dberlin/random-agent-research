module

public import ParityProduct
public import ParityMerge
import all ParityOptimum

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.RowBasis
open LocalRead Signal ParityPrice RecoveryBound
open scoped Classical
variable {N i x : ℕ} {l : List ℕ}

/-- The subspace supported on coordinates at most i. -/
def Low (i x : ℕ) := ∀ j, i < j → x.testBit j = false

/-- A triangular row agrees with the pure coordinate on the entire low subspace. -/
def Leading (i : ℕ) (g : Mask (labels N)) : Prop :=
  ∀ x, Low i x → g.val x = if x.testBit i then -1 else 1

lemma layout (N : ℕ) (l : List ℕ) {x : ℕ} (h : Low (target l) x) :
    node N l (point N l) (x.testBit (target l)) 0 x = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [point_bit]
  split
  · rfl
  split
  · subst j; rfl
  exact (h j (by omega)).symm

lemma point_low (N : ℕ) (l : List ℕ) (b : Bool) (a : ℕ) :
    Low (target l) (node N l (point N l) b 0 a) := by
  intro j hj
  rw [point_bit,ite_eq_right (by omega),ite_eq_right (by omega)]

lemma leading_iff (g : Mask (labels N)) : Leading (N:=N) (target l) g ↔ readsBit N l g := by
  constructor
  · intro h b a
    rw [h _ (point_low N l b a),node_bit]
  intro h y hy
  exact (congrArg g.val (layout N l hy).symm).trans (h _ _)

lemma index_lt (room : inputs N l < 2^labels N) : target l < labels N := by
  by_contra! h
  have bit := node_bit l (point N l) true 0 0
  have low := (node_lt l (point N l) true 0 0).trans room
  rw [Nat.testBit_lt_two_pow (low.trans_le (Nat.pow_le_pow_right (by decide) h))] at bit
  contradiction

/-- Repeated occurrences of a signal position use literally the same row.
    A position not used in any fitting layout keeps its coordinate row. -/
structure Rows (v : Valid N) where
  row : Fin (labels N) → Mask (labels N)
  leading : ∀ i, Leading (N:=N) i.val (row i)
  minimum : ∀ l (r : inputs N l < 2^labels N),
    (active N (row ⟨target l,index_lt r⟩)).card = price v l
  unused : ∀ i, (∀ l, inputs N l < 2^labels N → target l ≠ i.val) →
    row i = ParityPrice.single i.val i.isLt

lemma choose_row (v : Valid N) (i : Fin (labels N)) :
    ∃ g : Mask (labels N), Leading (N:=N) i.val g ∧
      (∀ l, inputs N l < 2^labels N → target l = i.val → (active N g).card = price v l) ∧
      ((∀ l, inputs N l < 2^labels N → target l ≠ i.val) → g = ParityPrice.single i.val i.isLt) := by
  by_cases h : ∃ l, inputs N l < 2^labels N ∧ target l = i.val
  · obtain ⟨l,r,e⟩ := h
    obtain ⟨g,hg,hc⟩ := local_exact v r
    have a : Leading (N:=N) i.val g := e ▸ (leading_iff (l:=l) (N:=N) g).mpr hg
    refine ⟨g,a,?_,fun bad => (bad l r e).elim⟩
    intro k rk ek
    have eq : target l = target k := e.trans ek.symm
    obtain ⟨f,hf,fc⟩ := local_exact v rk
    apply Nat.le_antisymm
    · rw [hc,← fc]
      apply local_lower v r
      rw [← leading_iff,eq,leading_iff]
      exact hf
    · apply local_lower v rk
      rw [← leading_iff,ek]
      exact a
  exact ⟨ParityPrice.single i.val i.isLt,fun _ _ => rfl,
    fun k r e => (h ⟨k,r,e⟩).elim,fun _ => rfl⟩

def optimalRows (v : Valid N) : Rows v where
  row i := (choose_row v i).choose
  leading i := (choose_row v i).choose_spec.1
  minimum l r := (choose_row v ⟨target l,index_lt r⟩).choose_spec.2.1 l r rfl
  unused i := (choose_row v i).choose_spec.2.2

end PartialComposition.Secret.Linear.RowBasis
