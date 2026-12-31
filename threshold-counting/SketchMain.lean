module

public import SketchRank
public import SketchElim
public import SketchEstimate

@[expose] public section

/-!
# Theorem 4: recovering an exact parity sketch under a rank promise

`sketch c P θ hd τ hτ` is the algorithm: prefix search with the estimator built from the
Theorem 1 solver (`solverCall`), followed by binary elimination. Its inputs are the comparison
(monomial list `P`, threshold `θ`, cube model `c`, degree bound) and the rational `τ`; the sets
`X`, `Y`, the density `δ` and the rank `r` occur only in the hypotheses of the correctness
theorem `parity_sketch`.
-/

namespace ThresholdCounting.Sketch
open Finset

variable {n d : ℕ} (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ)
  (hd : ∀ m ∈ P, (m.support c).card ≤ d)

/-- The labels retained by the prefix search at the last level. -/
def retained (τ : ℚ) (hτ : 0 < τ) : List (Fin n → Bool) :=
  search (massEst c P θ hd τ hτ) (3 * τ ^ 2 / 4) n

/-- **The algorithm of Theorem 4.** The output is a list of query labels, each with its pivot
coordinate, in reduced echelon form. -/
def sketch (τ : ℚ) (hτ : 0 < τ) : List (Row n) := eliminate (retained c P θ hd τ hτ)

lemma sum_signOf_sq : ∑ x, signOf c P θ x ^ 2 = cubeSize (Fin n) := by
  have h (x : Fin n → Bool) : signOf c P θ x ^ 2 = 1 := by
    rcases signOf_cases c P θ x with e | e <;> rw [e] <;> norm_num
  simp only [h, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact card_cube

/-- Number of representations of a sum is at most the size of the cube. -/
lemma representations_le (X Y : Finset (Fin n → Bool)) (s : Fin n → Bool) :
    (((X ×ˢ Y).filter fun xy => sh xy.1 xy.2 = s).card : ℝ) ≤ cubeSize (Fin n) := by
  rw [← card_cube, ← card_univ]
  norm_cast
  refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
  intro a ha b hb h
  rw [mem_coe, mem_filter] at ha hb
  refine Prod.ext h ?_
  have e1 : a.2 = sh a.1 s := by rw [← ha.2, sh_sh_cancel_left]
  have e2 : b.2 = sh b.1 s := by rw [← hb.2, sh_sh_cancel_left]
  rw [e1, e2, h]

section Promise
variable (τ : ℚ) (hτ : 0 < τ) (X Y : Finset (Fin n → Bool)) (δ : ℝ) (r : ℕ)

/-- The promise of Theorem 4: every sum has at least `δN` representations in `X × Y`, and the
real matrix `(f(x+y))_{x∈X, y∈Y}` has rank at most `r`; the tolerance satisfies
`0 < τ ≤ δ²/(2r)`. -/
structure Promise : Prop where
  density : 0 ≤ δ
  representations : ∀ s, δ * 2 ^ n ≤ (((X ×ˢ Y).filter fun xy => sh xy.1 xy.2 = s).card : ℝ)
  rank : (Matrix.of fun (x : X) (y : Y) => signOf c P θ (sh x.1 y.1)).rank ≤ r
  tolerance : (τ : ℝ) ≤ δ ^ 2 / (2 * r)

variable {c P θ τ X Y δ r}

lemma Promise.rank_pos (hτ : 0 < τ) (h : Promise c P θ τ X Y δ r) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with e | e
  · have := h.tolerance
    rw [e] at this
    have h0 : (0 : ℝ) < τ := by exact_mod_cast hτ
    simp at this
    linarith
  · exact e

lemma Promise.delta_le_one (h : Promise c P θ τ X Y δ r) : δ ≤ 1 := by
  have h1 := (h.representations zero).trans (representations_le X Y zero)
  have h2 : cubeSize (Fin n) = 2 ^ n := by simp [cubeSize]
  rw [h2] at h1
  have h3 : (0 : ℝ) < 2 ^ n := by positivity
  exact le_of_mul_le_mul_right (by linarith) h3

lemma Promise.tau_le_one (hτ : 0 < τ) (h : Promise c P θ τ X Y δ r) : τ ≤ 1 := by
  have hr := h.rank_pos hτ
  have hδ := h.delta_le_one
  have h0 := h.density
  have h1 : δ ^ 2 ≤ 1 := by nlinarith
  have h2 : (1 : ℝ) ≤ 2 * r := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h3 : δ ^ 2 / (2 * r) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  exact_mod_cast h.tolerance.trans h3

/-- **Why no direction is missed**, with the tolerance of the theorem: a non-period `v` is
detected by a label with coefficient of magnitude at least `τ`. -/
theorem Promise.large_coefficient (hτ : 0 < τ) (h : Promise c P θ τ X Y δ r) (v : Fin n → Bool)
    (hv : ∃ x, signOf c P θ (sh x v) ≠ signOf c P θ x) :
    ∃ u, dotZ u v = 1 ∧ (τ : ℝ) ≤ |coef (signOf c P θ) u| := by
  have hrep : ∀ s, δ * cubeSize (Fin n) ≤
      (((X ×ˢ Y).filter fun xy => sh xy.1 xy.2 = s).card : ℝ) := by
    have h2 : cubeSize (Fin n) = 2 ^ n := by simp [cubeSize]
    rw [h2]; exact h.representations
  obtain ⟨u, hu, hb⟩ := missed_direction (signOf c P θ) (signOf_cases c P θ) X Y δ h.density r
    hrep h.rank v hv
  refine ⟨u, hu, h.tolerance.trans ?_⟩
  have hr : (0 : ℝ) < 2 * r := by
    have : (0 : ℝ) < r := by exact_mod_cast h.rank_pos hτ
    linarith
  rw [div_le_iff₀ hr]
  linarith

end Promise

/-- A period is orthogonal to every label carrying a nonzero coefficient. -/
lemma dot_period_of_coef_ne_zero (f : (Fin n → Bool) → ℝ) (z u : Fin n → Bool)
    (hz : ∀ x, f (sh x z) = f x) (hu : coef f u ≠ 0) : dotZ u z = 0 := by
  have h := coef_shift f z u
  have e : (fun x => f (sh x z)) = f := funext hz
  rw [e, chi_eq_sgn] at h
  by_contra hne
  have h1 : dotZ u z = 1 := by
    have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases this (dotZ u z) with e | e
    · exact absurd e hne
    · exact e
  rw [h1] at h
  have h2 : sgn 1 = -1 := by simp [sgn]
  rw [h2] at h
  exact hu (by linarith)

variable {c P θ}

/-- **Theorem 4 (correctness).** Under the promise, which is not an input, the output `C` of
`sketch` is a reduced echelon list of parity labels such that

* its common kernel is exactly the period space of `f`;
* the answers `C x` determine `f(x)`;
* `f(x)` is the original comparison evaluated on the word carrying the answers at the pivot
  positions and zeros elsewhere (the decoder);
* it is optimal: any family of parity queries whose answers determine `f` has at least `|C|`
  queries, and produces at least `2^|C|` distinct answer vectors; any matrix `A` over `𝔽₂` with
  `f(x)` a function of `A x` has rank at least `|C|`. -/
theorem parity_sketch (τ : ℚ) (hτ : 0 < τ) (X Y : Finset (Fin n → Bool)) (δ : ℝ) (r : ℕ)
    (promise : Promise c P θ τ X Y δ r) :
    Reduced (sketch c P θ hd τ hτ) ∧
    (∀ z, Ker (sketch c P θ hd τ hτ) z ↔ ∀ x, signOf c P θ (sh x z) = signOf c P θ x) ∧
    (∀ x y, (∀ pr ∈ sketch c P θ hd τ hτ, dotZ pr.2 x = dotZ pr.2 y) →
      signOf c P θ x = signOf c P θ y) ∧
    (∀ x, signOf c P θ (place (sketch c P θ hd τ hτ) fun q => dotZ q x) = signOf c P θ x) ∧
    (∀ (M : Type) [Fintype M] (Q : M → Fin n → Bool),
      (∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → signOf c P θ x = signOf c P θ y) →
      (sketch c P θ hd τ hτ).length ≤ Fintype.card M ∧
      2 ^ (sketch c P θ hd τ hτ).length ≤
        (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card) ∧
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2)),
      (∀ x y : Fin n → Bool, A.mulVec (fun i => if x i then 1 else 0) =
        A.mulVec (fun i => if y i then 1 else 0) → signOf c P θ x = signOf c P θ y) →
      (sketch c P θ hd τ hτ).length ≤ A.rank) := by
  classical
  have hτ1 := promise.tau_le_one hτ
  have hacc := massEst_accurate c P θ hd hτ hτ1
  obtain ⟨hfound, hsupp⟩ := search_final hacc (sum_signOf_sq c P θ) hτ1 hτ
  have hred : Reduced (sketch c P θ hd τ hτ) := eliminate_reduced _
  have hker : ∀ z, Ker (sketch c P θ hd τ hτ) z ↔
      ∀ x, signOf c P θ (sh x z) = signOf c P θ x := by
    intro z
    rw [sketch, eliminate_ker]
    constructor
    · intro hz
      by_contra hne
      rw [not_forall] at hne
      obtain ⟨u, hu, hlarge⟩ := promise.large_coefficient hτ z hne
      have := hz u (hfound u hlarge)
      rw [hu] at this
      exact one_ne_zero this
    · intro hz u hu
      refine dot_period_of_coef_ne_zero _ z u hz ?_
      intro h0
      have := hsupp u hu
      rw [h0] at this
      have h0 : (0 : ℝ) < τ := by exact_mod_cast hτ
      nlinarith
  refine ⟨hred, hker, determined _ fun z hz => (hker z).mp hz,
    decode _ hred fun z hz => (hker z).mp hz, ?_, ?_⟩
  · intro M _ Q hQ
    exact ⟨queries_lower_bound _ hred (fun z hz => (hker z).mpr hz) Q hQ,
      answers_lower_bound _ hred (fun z hz => (hker z).mpr hz) Q hQ⟩
  · intro m A hA
    exact rank_lower_bound _ hred (fun z hz => (hker z).mpr hz) A hA

/-- The retained labels all carry a nonzero coefficient ("every final label is supported"),
and all coefficients of magnitude at least `τ` are retained. This needs only `τ ≤ 1`. -/
theorem retained_spec (τ : ℚ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (∀ w, (τ : ℝ) ≤ |coef (signOf c P θ) w| → w ∈ retained c P θ hd τ hτ) ∧
    (∀ u ∈ retained c P θ hd τ hτ, (τ : ℝ) ^ 2 / 2 ≤ coef (signOf c P θ) u ^ 2) :=
  search_final (massEst_accurate c P θ hd hτ hτ1) (sum_signOf_sq c P θ) hτ1 hτ

/-- At most `2/τ²` prefixes are retained at every level of the search. -/
theorem retained_per_level (τ : ℚ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (j : ℕ) (hj : j ≤ n) :
    ((search (massEst c P θ hd τ hτ) (3 * τ ^ 2 / 4) j).length : ℝ) ≤ 2 / (τ : ℝ) ^ 2 :=
  search_length (massEst_accurate c P θ hd hτ hτ1) (sum_signOf_sq c P θ) hτ1 hτ j hj

/-- Every output label is a sum over `𝔽₂` of retained labels. -/
theorem sketch_span (τ : ℚ) (hτ : 0 < τ) :
    ∀ pr ∈ sketch c P θ hd τ hτ, XorSpan (retained c P θ hd τ hτ) pr.2 :=
  eliminate_span _

/-- The output has at most `n` rows. -/
theorem sketch_length_le (τ : ℚ) (hτ : 0 < τ) : (sketch c P θ hd τ hτ).length ≤ n :=
  (eliminate_reduced _).length_le

/-- The promise is satisfiable for every comparison: with `X = Y = 𝔽₂ⁿ` every sum has exactly
`N` representations (`δ = 1`), and the rank is at most `N`. So `parity_sketch` is never
vacuous; structured functions (parities, juntas) satisfy it with small `r`. -/
theorem promise_full (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ) :
    Promise c P θ (1 / (2 * 2 ^ n)) univ univ 1 (2 ^ n) where
  density := zero_le_one
  representations s := by
    rw [one_mul]
    have h : (univ : Finset (Fin n → Bool)).card ≤
        (((univ : Finset (Fin n → Bool)) ×ˢ (univ : Finset (Fin n → Bool))).filter
          fun xy => sh xy.1 xy.2 = s).card :=
      card_le_card_of_injOn (fun x => (x, sh x s))
        (fun x _ => by simp) (fun a _ b _ h => (Prod.ext_iff.mp h).1)
    have h2 : ((univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by simp
    rw [← h2]
    exact_mod_cast h
  rank := by
    refine (Matrix.rank_le_card_height _).trans ?_
    simp
  tolerance := by
    push_cast
    norm_num

end ThresholdCounting.Sketch
