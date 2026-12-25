module

public import SpliceModel
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section
namespace AdaptiveMCSP
open Finset
open scoped Classical

variable {X A V : Type} [Fintype X] [Fintype V]
    {f : A → X → Bool} {mask : V → A → Finset X} {q : ℕ} {s : Finset A}
    {w w' : V → A} {h : X → Bool}

/-- The masks selected by a tuple specify a splice up to a small omitted set. -/
structure MaskSplice (f : A → X → Bool) (mask : V → A → Finset X) (q : ℕ)
    (s : Finset A) (w : V → A) (h : X → Bool) : Prop where
  values : ∀ v, w v ∈ s
  disjoint : Pairwise (fun i j => Disjoint (mask i (w i)) (mask j (w j)))
  agrees : ∀ v, ∀ x ∈ mask v (w v), h x = f (w v) x
  omitted : q * (univ.biUnion fun v => mask v (w v))ᶜ.card ≤ Fintype.card X
  large : ∀ v, (2 * Fintype.card V + 2) * Fintype.card X < q * (mask v (w v)).card

omit [Fintype X] in
private theorem dot_abs_bound (t : Finset X) (g k : X → Bool) : |dot t g k| ≤ t.card := by
  unfold dot
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
  simp [abs_mul, hs]

/-- Every occurrence of a label contributes positively. One such fragment
already outweighs all possible negative contributions, including the omission. -/
theorem MaskSplice.mem_range_iff (p : MaskSplice f mask q s w h) (hq : 0 < q)
    (hc : Clean f mask q s) {a : A} (ha : a ∈ s) :
    a ∈ Set.range w ↔ ((Fintype.card V : ℤ) + 1) * Fintype.card X <
      (q : ℤ) * dot univ h (f a) := by
  let N : ℤ := Fintype.card X
  let piece (v : V) := mask v (w v)
  let rest := (univ.biUnion piece)ᶜ
  let score (v : V) := (q : ℤ) * dot (piece v) (f (w v)) (f a)
  have hd : (↑(univ : Finset V) : Set V).PairwiseDisjoint piece :=
    fun _ _ _ _ hij => p.disjoint hij
  have split : (q : ℤ) * dot univ h (f a) = (∑ v, score v) + q * dot rest h (f a) := by
    unfold dot
    rw [← sum_add_sum_compl (univ.biUnion piece), sum_biUnion hd, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    unfold score dot
    congr 1
    exact sum_congr rfl fun x hx => by rw [p.agrees v x hx]
  have hq' : (0 : ℤ) ≤ q := by exact_mod_cast hq.le
  have scale (z : ℤ) (hz : (q : ℤ) * |z| ≤ N) : -N ≤ (q : ℤ) * z ∧ (q : ℤ) * z ≤ N := by
    rw [← abs_of_nonneg hq', ← abs_mul] at hz
    exact abs_le.mp hz
  have tail := scale (dot rest h (f a)) <|
    (mul_le_mul_of_nonneg_left (dot_abs_bound rest h (f a)) hq').trans (by
      change (q : ℤ) * (rest.card : ℤ) ≤ (Fintype.card X : ℤ)
      exact_mod_cast p.omitted)
  have miss (v : V) (hne : w v ≠ a) : -N ≤ score v ∧ score v ≤ N :=
    scale _ (hc _ (p.values v) _ ha hne v)
  have hit (v : V) (he : w v = a) : (2 * (Fintype.card V : ℤ) + 2) * N < score v := by
    have diag : dot (piece v) (f (w v)) (f a) = (piece v).card := by
      have hs (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]
      simp [dot, he, hs]
    unfold score
    rw [diag]
    unfold N piece
    exact_mod_cast p.large v
  rw [split]
  change _ ↔ ((Fintype.card V : ℤ) + 1) * N < _
  constructor
  · rintro ⟨i, hi⟩
    have hn : 0 ≤ N := Int.natCast_nonneg _
    have pos (v : V) (_ : v ∈ univ) : 0 ≤ score v + N := by
      by_cases he : w v = a
      · have hmul := mul_nonneg (Int.natCast_nonneg (Fintype.card V)) hn
        linarith only [hit v he, hmul, hn]
      · exact neg_le_iff_add_nonneg.mp (miss v he).1
    have lo := single_le_sum pos (mem_univ i)
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at lo
    linarith only [lo, hit i hi, tail.1, hn]
  · intro high
    by_contra absent
    have up : ∑ v, score v ≤ ∑ _v : V, N :=
      sum_le_sum fun v _ => (miss v fun e => absent ⟨v, e⟩).2
    rw [sum_const, card_univ, nsmul_eq_mul] at up
    linarith only [up, high, tail.2]

/-- Two tuples producing the same splice have the same labels, regardless of multiplicity. -/
theorem MaskSplice.range_eq (p : MaskSplice f mask q s w h)
    (p' : MaskSplice f mask q s w' h) (hq : 0 < q) (hc : Clean f mask q s) :
    Set.range w = Set.range w' := by
  ext a
  constructor
  · rintro ⟨v, rfl⟩
    exact (p'.mem_range_iff hq hc (p.values v)).mpr
      ((p.mem_range_iff hq hc (p.values v)).mp ⟨v, rfl⟩)
  · rintro ⟨v, rfl⟩
    exact (p.mem_range_iff hq hc (p'.values v)).mpr
      ((p'.mem_range_iff hq hc (p'.values v)).mp ⟨v, rfl⟩)

#check MaskSplice.mem_range_iff
#print axioms MaskSplice.mem_range_iff
#check MaskSplice.range_eq
#print axioms MaskSplice.range_eq

end AdaptiveMCSP
