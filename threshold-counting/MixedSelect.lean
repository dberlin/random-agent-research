module

public import MixedPanel
public import RationalLoop

@[expose] public section

/-!
# The selection engine of Theorem 6, for an abstract family of tests

The selection of Theorem 3 (`rational_selection`, `candidate_hybrid`) runs on any family of
tests with a *Gram query*: a child test whose value at `z` is
`F(pin S x z) · conj F(pin S y z)`. In Theorem 6 the tests are the mixed phase tests
`ParityScope.Test`, and the Gram query is `ParityScope.Test.child` (paper: "Each Gram query is a
test of the same kind", Theorem 6 proof).

`Tester A T` packages a value map and a child map on an abstract type `T` of tests over words
of the alphabet `A`. `gloop` is the coordinate-by-coordinate selection loop with a rational
kernel built from an arbitrary rational estimator of child means; `gloop_error` is the error
bound when the estimator is accurate on all child tests that can be queried.
-/

namespace ThresholdCounting.Mixed
open Finset ProductPanel
open scoped ComplexConjugate

variable {I U T : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)] {m : ℕ}

/-- Values and Gram children of an abstract family of tests. -/
structure Tester (A : I → Type) (T : Type) where
  val : T → Word A → ℂ
  chd : T → Finset I → Word A → Word A → T

/-- Bounded values, and the child is the Gram product. -/
structure Tester.Lawful (C : Tester A T) : Prop where
  bound : ∀ t x, ‖C.val t x‖ ≤ 1
  child : ∀ t S x y z, C.val (C.chd t S x y) z = C.val t (pin S x z) * conj (C.val t (pin S y z))

/-- The rational Gram kernel between candidate prefixes `x` and `y`: the average over the panel
of the estimated mean of the child test with left word `y` and right word `x`. -/
def gkernel (C : Tester A T) (us : Roster U) (tests : U → T) (S : Finset I) (est : T → ℚ)
    (x y : Word A) : ℚ :=
  us.total (fun u => est (C.chd (tests u) S y x)) / us.items.length

/-- One coordinate of the selection. -/
def gstep (C : Tester A T) (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U)
    (tests : U → T) (est : T → ℚ) (S : Finset I) (i : I) (hm : 0 < m) (D : Fin m → Word A) :
    Fin m → Word A :=
  let a := (Roster.indices hm).pairs (letters i)
  let x := extend D i
  let J := (rationalDraws a (fun p q => gkernel C us tests (insert i S) est (x p) (x q))
    (ProductPanel.weight w i) m).2
  fun j => x (J j)

/-- The selection loop over a list of coordinates. -/
def gloop (C : Tester A T) (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U)
    (tests : U → T) (est : T → ℚ) (hm : 0 < m) : List I → Fin m → Word A
  | [] => fun _ i => (letters i).head
  | i :: is => gstep C w letters us tests est is.toFinset i hm (gloop C w letters us tests est hm is)

/-- The selection with `count` draws, for an estimator of accuracy `budget`. -/
def gselect (C : Tester A T) (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (ρ : ℚ) (hp : 0 < ρ) (us : Roster U) (tests : U → T) (est : T → ℚ) :
    Fin (count order.items.length us.items.length ρ) → Word A :=
  gloop C w letters us tests est (count_pos (roster_pos us) hp) order.items

variable [Fintype I] [∀ i, Fintype (A i)] [Fintype U] [Nonempty U]

/-- The estimator is within `γ` of the real part of the mean. -/
def Good (C : Tester A T) (μ : ∀ i, A i → ℝ) (γ : ℝ) (v : ℚ) (t : T) : Prop :=
  |(v : ℝ) - (mix (law μ) (C.val t)).re| ≤ γ

omit [(i : I) → DecidableEq (A i)] in
lemma gkernel_error {C : Tester A T} (hC : C.Lawful) {P : Type} [Fintype P] {γ : ℝ}
    {μ : ∀ i, A i → ℝ} (us : Roster U) (tests : U → T) (S : Finset I) {est : T → ℚ}
    (he : ∀ u x y, Good C μ γ (est (C.chd (tests u) S x y)) (C.chd (tests u) S x y)) (x : P → Word A) (p q : P) :
    |(gkernel C us tests S est (x p) (x q) : ℝ) -
      gram (law μ) (fun a u y => C.val (tests u) (pin S (x a) y)) p q| ≤ γ := by
  let E := fun a b u => mix (law μ) (C.val (C.chd (tests u) S (x b) (x a)))
  let z := fun a b u => ((est (C.chd (tests u) S (x b) (x a)) : ℝ) : ℂ) + (E a b u).im * Complex.I
  have e : (gkernel C us tests S est (x p) (x q) : ℝ) = entry z p q := by
    rw [gkernel, us.total_eq, us.length, entry, Rat.cast_div, Rat.cast_natCast, Rat.cast_sum]
    refine congrArg (· / (Fintype.card U : ℝ)) (sum_congr rfl fun u _ => ?_)
    simp [z]
  rw [e]
  refine entry_error (law μ) (fun a u y => C.val (tests u) (pin S (x a) y)) z ?_ p q
  intro a b u
  have hE : mix (law μ) (fun y => C.val (tests u) (pin S (x b) y) *
      conj (C.val (tests u) (pin S (x a) y))) = E a b u := by
    simp only [E]
    congr 1
    funext y
    exact (hC.child _ _ _ _ y).symm
  rw [hE]
  have : z a b u - E a b u = (((est (C.chd (tests u) S (x b) (x a)) : ℝ) - (E a b u).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [z]
  rw [this, Complex.norm_real, Real.norm_eq_abs]
  exact he u (x b) (x a)

theorem gstep_error {C : Tester A T} (hC : C.Lawful) (w : ∀ i, A i → ℚ)
    (letters : ∀ i, Roster (A i)) (us : Roster U) (tests : U → T)
    (hw : ∀ i a, 0 ≤ (w i a : ℝ)) (total : ∀ i, ∑ a, (w i a : ℝ) = 1) {γ δ : ℝ}
    (hg : 0 ≤ γ) (hd : 0 ≤ δ) (size : 4 * (Fintype.card U : ℝ) ≤ m * δ ^ 2)
    (prec : 16 * (Fintype.card U : ℝ) * γ ≤ δ ^ 2) {est : T → ℚ}
    (he : ∀ u S x y, Good C (fun i a => (w i a : ℝ)) γ (est (C.chd (tests u) S x y)) (C.chd (tests u) S x y))
    (S : Finset I) (i : I) (hi : i ∉ S) (hm : 0 < m) (D : Fin m → Word A) (u : U) :
    let μ := fun i a => (w i a : ℝ)
    ‖hybrid μ (insert i S) (gstep C w letters us tests est S i hm D) (C.val (tests u)) -
      hybrid μ S D (C.val (tests u))‖ ≤ δ := by
  intro μ
  let a := (Roster.indices hm).pairs (letters i)
  let x := extend D i
  let U' := insert i S
  let K := fun p q => gkernel C us tests U' est (x p) (x q)
  let J := (rationalDraws a K (ProductPanel.weight w i) m).2
  have we (p : Fin m × A i) : (ProductPanel.weight w i p : ℝ) = uniform m p.1 * μ i p.2 := by
    simp [ProductPanel.weight, uniform, μ, div_eq_mul_inv, mul_comm]
  have mass : ∑ p : Fin m × A i, (ProductPanel.weight w i p : ℝ) = 1 := by
    simp only [we, Fintype.sum_prod_type, ← mul_sum, μ, total, mul_one, uniform_mass hm]
  have e := rational_selection a K (ProductPanel.weight w i)
    (μ := law μ) (f := fun p u y => C.val (tests u) (pin U' (x p) y))
    (fun p => by rw [we]; exact mul_nonneg (by unfold uniform; positivity) (hw _ _)) mass
    (fun y : Word A => prod_nonneg (fun j _ => hw j (y j))) (law_mass total)
    (fun p v y => hC.bound _ _) hg
    (gkernel_error hC us tests U' (fun u x y => he u U' x y) x) hm hd size prec u (fun _ => 1)
    (fun _ => by simp)
  simp only [mul_one, we] at e
  have ec := candidate_hybrid (w := μ) total hi D (C.val (tests u))
  rw [show mix (fun p : Fin m × A i => uniform m p.1 * μ i p.2)
      (fun p => mix (law μ) (fun y => C.val (tests u) (pin U' (x p) y))) =
      hybrid μ S D (C.val (tests u)) from ec] at e
  exact e

theorem gloop_error {C : Tester A T} (hC : C.Lawful) (w : ∀ i, A i → ℚ)
    (letters : ∀ i, Roster (A i)) (us : Roster U) (tests : U → T)
    (hw : ∀ i a, 0 ≤ (w i a : ℝ)) (total : ∀ i, ∑ a, (w i a : ℝ) = 1) {γ δ : ℝ}
    (hg : 0 ≤ γ) (hd : 0 ≤ δ) (hm : 0 < m) (size : 4 * (Fintype.card U : ℝ) ≤ m * δ ^ 2)
    (prec : 16 * (Fintype.card U : ℝ) * γ ≤ δ ^ 2) {est : T → ℚ}
    (he : ∀ u S x y, Good C (fun i a => (w i a : ℝ)) γ (est (C.chd (tests u) S x y)) (C.chd (tests u) S x y))
    (is : List I) (hn : is.Nodup) (u : U) :
    let μ := fun i a => (w i a : ℝ)
    ‖hybrid μ is.toFinset (gloop C w letters us tests est hm is) (C.val (tests u)) -
      mix (law μ) (C.val (tests u))‖ ≤ is.length * δ := by
  intro μ
  induction is with
  | nil =>
    have e (x y : Word A) : pin ∅ x y = y := by funext i; simp [pin]
    simp only [List.toFinset_nil, hybrid, e, mix_const (uniform_mass hm), sub_self, norm_zero,
      List.length_nil, Nat.cast_zero, zero_mul, le_refl]
  | cons i is ih =>
    obtain ⟨hi, tail⟩ := List.nodup_cons.mp hn
    let D := gloop C w letters us tests est hm is
    have a := gstep_error hC w letters us tests hw total hg hd size prec he is.toFinset i
      (by simpa using hi) hm D u
    rw [List.toFinset_cons, gloop]
    rw [← dist_eq_norm_sub]
    refine (dist_triangle _ (hybrid μ is.toFinset D (C.val (tests u))) _).trans ?_
    rw [dist_eq_norm_sub, dist_eq_norm_sub]
    refine (add_le_add a (ih tail)).trans_eq ?_
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- **Selection.** With an estimator of accuracy `budget` on every child test, the selected
list approximates every test mean within `ρ`. -/
theorem gselect_error {C : Tester A T} (hC : C.Lawful) (w : ∀ i, A i → ℚ)
    (letters : ∀ i, Roster (A i)) (order : Order I)
    (hw : ∀ i a, 0 ≤ (w i a : ℝ)) (total : ∀ i, ∑ a, (w i a : ℝ) = 1)
    (ρ : ℚ) (hp : 0 < ρ) (us : Roster U) (tests : U → T) {est : T → ℚ}
    (he : ∀ u S x y, Good C (fun i a => (w i a : ℝ))
      (ProductPanel.budget order.items.length us.items.length ρ) (est (C.chd (tests u) S x y))
      (C.chd (tests u) S x y)) (u : U) :
    ‖mix (uniform _) (fun j => C.val (tests u) (gselect C w letters order ρ hp us tests est j)) -
        mix (law (fun i a => (w i a : ℝ))) (C.val (tests u))‖ ≤ (ρ : ℝ) := by
  let μ := fun i a => (w i a : ℝ)
  let n := order.items.length
  let h := us.items.length
  let V := max 1 (Fintype.card I : ℝ)
  let H : ℝ := Fintype.card U
  let δ := (ρ : ℝ) / V
  let b := ProductPanel.budget n h ρ
  let m := count n h ρ
  have hb : 0 < b := budget_pos (roster_pos us) hp
  have hm : 0 < m := count_pos (roster_pos us) hp
  have hv : 0 < V := by unfold V; positivity
  have hh : 0 < H := by unfold H; positivity
  have hp' : (0 : ℝ) < ρ := by exact_mod_cast hp
  have hd : 0 < δ := div_pos hp' hv
  have size : 4 * H ≤ (m : ℝ) * δ ^ 2 := by
    rw [← div_le_iff₀ (sq_pos_of_pos hd)]
    have a : m = trials I U (ρ : ℝ) := count_eq order us ρ
    rw [a, trials]
    unfold δ V H
    rw [div_pow, div_div_eq_mul_div]
    exact Nat.le_ceil _
  have prec : 16 * H * (b : ℝ) ≤ δ ^ 2 := by
    change 16 * H * (ProductPanel.budget order.items.length us.items.length ρ : ℝ) ≤ δ ^ 2
    rw [budget_eq]; exact le_of_eq (mul_div_cancel₀ _ (by positivity : 16 * H ≠ 0))
  have a := gloop_error hC w letters us tests hw total (Rat.cast_nonneg.mpr hb.le) hd.le hm
    size prec he order.items order.unique u
  have e (x y : Word A) : pin univ x y = x := by funext i; simp [pin]
  simp only [order.complete, hybrid, e, mix_const (law_mass total)] at a
  rw [order.length] at a
  exact a.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le).trans_eq
    (mul_div_cancel₀ _ hv.ne'))

end ThresholdCounting.Mixed
