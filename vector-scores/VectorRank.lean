module

public import Mathlib

@[expose] public section

namespace VectorScores

/-- A separated contribution after the restriction to three parties. Constants can
be included in any one summand. -/
structure Split (X Y J A : Type*) where
  row : X → A
  col : Y → A
  mode : J → A

variable {X Y J I D : Type*}

def Split.eval {A : Type*} [Add A] (f : Split X Y J A) (j : J) (x : X) (y : Y) : A :=
  f.row x + f.col y + f.mode j

/-- The middle gates share their Boolean outputs across all scores. The parity
and each ternary coordinate have independent weights and separated skips. -/
structure Circuit (X Y J I D : Type*) where
  raw : I → Split X Y J (ZMod 3)
  test : I → ZMod 3 → Bool
  parityWeight : I → ZMod 2
  scoreWeight : I → D → ZMod 3
  paritySkip : Split X Y J (ZMod 2)
  scoreSkip : Split X Y J (D → ZMod 3)

namespace Circuit

variable (N : Circuit X Y J I D)

def parityTerm (i : I) (z : ZMod 3) : ZMod 2 :=
  if N.test i z then N.parityWeight i else 0

def scoreTerm (i : I) (z : ZMod 3) : D → ZMod 3 :=
  if N.test i z then N.scoreWeight i else 0

variable [Fintype I]

def parity (j : J) (x : X) (y : Y) : ZMod 2 :=
  N.paritySkip.eval j x y + ∑ i, N.parityTerm i ((N.raw i).eval j x y)

def score (j : J) (x : X) (y : Y) : D → ZMod 3 :=
  N.scoreSkip.eval j x y + ∑ i, N.scoreTerm i ((N.raw i).eval j x y)

def odd : Finset I := Finset.univ.filter fun i => N.parityWeight i ≠ 0

def output (table : (D → ZMod 3) → ZMod 2 → ZMod 2) (j : J) (x : X) (y : Y) : ZMod 2 :=
  table (N.score j x y) (N.parity j x y)

/-- Translation differences have zero sum over the three residues, independently
of the characteristic of the target. -/
private theorem balanced {A : Type*} [AddCommGroup A] (f : ZMod 3 → A) (a b : ZMod 3) :
    let d := fun z => f (z + a) - f (z + b)
    d 0 + d 1 + d 2 = 0 := by
  intro d
  rw [← show (∑ z : ZMod 3, d z) = d 0 + d 1 + d 2 from Fin.sum_univ_three d]
  unfold d
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr ((Equiv.sum_comp (Equiv.addRight a) f).trans
    (Equiv.sum_comp (Equiv.addRight b) f).symm)

private theorem affine (d : ZMod 3 → ZMod 3) (h : d 0 + d 1 + d 2 = 0) (a : ZMod 3) :
    d a = d 0 + a * (d 1 - d 0) := by
  rcases (show ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 by decide) a with rfl | rfl | rfl
  · ring
  · ring
  · have ht : (3 : ZMod 3) = 0 := by decide
    linear_combination h - d 1 * ht

private theorem split_delta (d : ZMod 3 → D → ZMod 3) (h : d 0 + d 1 + d 2 = 0)
    (a b : ZMod 3) : d (a + b) = d a + (d b - d 0) := by
  funext k
  let u := fun z => d z k
  have hu : u 0 + u 1 + u 2 = 0 := congrFun h k
  change u (a + b) = u a + (u b - u 0)
  rw [affine u hu (a + b), affine u hu a, affine u hu b]
  ring

/-- The vector difference for any two modes separates into a row and a column
function. This does not require interpolation hypotheses on the predicates. -/
theorem score_difference (j l : J) :
    ∃ (a : X → D → ZMod 3) (b : Y → D → ZMod 3),
      ∀ x y, N.score j x y - N.score l x y = a x + b y := by
  let d := fun i z => N.scoreTerm i (z + (N.raw i).mode j) -
    N.scoreTerm i (z + (N.raw i).mode l)
  refine ⟨fun x => (N.scoreSkip.mode j - N.scoreSkip.mode l) +
    ∑ i, d i ((N.raw i).row x), fun y => ∑ i, (d i ((N.raw i).col y) - d i 0), ?_⟩
  intro x y
  unfold score Split.eval
  rw [add_sub_add_comm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact split_delta (d i) (balanced (N.scoreTerm i) _ _) _ _

/-- Two binary row coordinates encode each zero-sum triple. -/
private def coord (z : ZMod 3) (t : Bool) : ZMod 2 :=
  if z = (if t then 1 else 0) then 0 else 1

private theorem expand_row (d : ZMod 3 → ZMod 2) (h : d 0 + d 1 + d 2 = 0)
    (a : ZMod 3) : d a = ∑ t : Bool, coord a t * d (if t then 0 else 1) := by
  rw [Fintype.sum_bool]
  rcases (show ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 by decide) a with rfl | rfl | rfl
  · change d 0 = 1 * d 0 + 0 * d 1
    simp
  · change d 1 = 0 * d 0 + 1 * d 1
    simp
  · change d 2 = 1 * d 0 + 1 * d 1
    rw [one_mul, one_mul, eq_neg_of_add_eq_zero_right h]
    exact (show ∀ z : ZMod 2, -z = z by decide) _

variable {R C : Type*} [Fintype C]

/-- On arbitrary row and column restrictions the parity difference factors
through two coordinates per odd-weight middle gate and one for all skips. -/
theorem parity_difference_rank (j l : J) (row : R → X) (col : C → Y) :
    (Matrix.of fun r c => N.parity j (row r) (col c) - N.parity l (row r) (col c)).rank ≤
      2 * N.odd.card + 1 := by
  let offset := N.paritySkip.mode j - N.paritySkip.mode l
  let d := fun (i : I) (c : C) (z : ZMod 3) =>
    N.parityTerm i (z + (N.raw i).col (col c) + (N.raw i).mode j) -
    N.parityTerm i (z + (N.raw i).col (col c) + (N.raw i).mode l)
  have hd (i : I) (c : C) : d i c 0 + d i c 1 + d i c 2 = 0 := by
    simpa only [d, add_assoc] using balanced (N.parityTerm i)
      ((N.raw i).col (col c) + (N.raw i).mode j) ((N.raw i).col (col c) + (N.raw i).mode l)
  have repr (r : R) (c : C) :
      N.parity j (row r) (col c) - N.parity l (row r) (col c) =
        offset + ∑ i : ↥N.odd, d i c ((N.raw i).row (row r)) := by
    unfold parity Split.eval
    rw [add_sub_add_comm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    congr 1
    let f := fun i => d i c ((N.raw i).row (row r))
    change (∑ i, f i) = ∑ i : ↥N.odd, f i
    rw [← Finset.sum_subtype N.odd (fun i => Iff.rfl) f]
    symm
    apply Finset.sum_filter_of_ne
    intro i _ h hi
    exact h (by simp [f, d, parityTerm, hi])
  let A : Matrix R (Option (↥N.odd × Bool)) (ZMod 2) := Matrix.of fun r k =>
    match k with
    | none => 1
    | some (i, t) => coord ((N.raw i).row (row r)) t
  let B : Matrix (Option (↥N.odd × Bool)) C (ZMod 2) := Matrix.of fun k c =>
    match k with
    | none => offset
    | some (i, t) => d i c (if t then 0 else 1)
  have factor : (Matrix.of fun r c =>
      N.parity j (row r) (col c) - N.parity l (row r) (col c)) = A * B := by
    ext r c
    rw [Matrix.of_apply, repr, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type]
    simp only [A, B, Matrix.of_apply, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact expand_row (d i c) (hd i c) _
  rw [factor]
  apply (Matrix.rank_mul_le_left A B).trans
  apply (Matrix.rank_le_card_width A).trans
  simp [Nat.mul_comm]

private theorem unary_difference (f : ZMod 2 → ZMod 2) (h : f 0 ≠ f 1) (a b : ZMod 2) :
    f a - f b = a - b := by
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have diff : ∀ u v : ZMod 2, u ≠ v → u - v = 1 := by decide
  rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl
  · simp
  · exact (diff _ _ h).trans (by decide)
  · exact (diff _ _ h.symm).trans (by decide)
  · simp

/-- Equal ternary scores on a rectangle make the two output columns identical
as unary maps. Only the columns actually encountered must be nonconstant.
Subtraction in `ZMod 2` is XOR. -/
theorem output_difference_rank (table : (D → ZMod 3) → ZMod 2 → ZMod 2)
    (j l : J) (row : R → X) (col : C → Y)
    (heq : ∀ r c, N.score j (row r) (col c) = N.score l (row r) (col c))
    (hnc : ∀ r c, table (N.score j (row r) (col c)) 0 ≠ table (N.score j (row r) (col c)) 1) :
    (Matrix.of fun r c => N.output table j (row r) (col c) -
      N.output table l (row r) (col c)).rank ≤ 2 * N.odd.card + 1 := by
  have same (r : R) (c : C) :
      N.output table j (row r) (col c) - N.output table l (row r) (col c) =
      N.parity j (row r) (col c) - N.parity l (row r) (col c) := by
    unfold output
    rw [← heq r c]
    exact unary_difference _ (hnc r c) _ _
  simp_rw [same]
  exact N.parity_difference_rank j l row col

end Circuit

end VectorScores
