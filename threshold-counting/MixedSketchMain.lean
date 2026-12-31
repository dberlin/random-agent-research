module

public import MixedSketchEst

@[expose] public section

/-!
# Parity recovery for one mixed comparison (paper, corollary to Theorem 6)

"Under the same mean hypothesis, Theorem 4 holds for the sign of one mixed comparison."

`mSketch` is the algorithm: the prefix search of Theorem 4 with the estimator of
`MixedSketchEst.lean` (one Theorem 6 list per slice), followed by binary elimination.
`mParity_sketch` is Theorem 4 for the sign `fR P` of the mixed comparison: the output is a
reduced echelon list of parity labels whose common kernel is the period space, which determines
the sign, with the decoder pinning nonpivot bits to zero, and which is optimal.

The promise (rank and density) is a hypothesis, never an input; `mPromise_full` shows it is
satisfiable for every mixed comparison.
-/


namespace ThresholdCounting.Mixed
open Finset ProductPanel Sketch

section Main
variable {n d R : ℕ} {Jt : Type} [Fintype Jt]
  (P : MixedInput (Fin n) Unit (fun _ => Jt) d) (O : MeanOracle (2 * R)) (q : ℕ)

/-- The labels retained by the prefix search at the last level. -/
noncomputable def mRetained (τ : ℚ) (hτ : 0 < τ) : List (Fin n → Bool) :=
  search (mMassEst P O q τ hτ) (3 * τ ^ 2 / 4) n

/-- **The algorithm**: the query labels with their pivot coordinates, in reduced echelon form. -/
noncomputable def mSketch (τ : ℚ) (hτ : 0 < τ) : List (Row n) :=
  eliminate (mRetained P O q τ hτ)

section Promise
variable (τ : ℚ) (X Y : Finset (Fin n → Bool)) (δ : ℝ) (r : ℕ)

/-- The promise of Theorem 4 for the sign of the mixed comparison. -/
structure MPromise : Prop where
  density : 0 ≤ δ
  representations : ∀ s, δ * 2 ^ n ≤ (((X ×ˢ Y).filter fun xy => sh xy.1 xy.2 = s).card : ℝ)
  rank : (Matrix.of fun (x : X) (y : Y) => fR P (sh x.1 y.1)).rank ≤ r
  tolerance : (τ : ℝ) ≤ δ ^ 2 / (2 * r)

variable {P τ X Y δ r}

lemma MPromise.rank_pos (hτ : 0 < τ) (h : MPromise P τ X Y δ r) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with e | e
  · have := h.tolerance
    rw [e] at this
    have h0 : (0 : ℝ) < τ := by exact_mod_cast hτ
    simp at this
    linarith
  · exact e

lemma MPromise.delta_le_one (h : MPromise P τ X Y δ r) : δ ≤ 1 := by
  have h1 := (h.representations zero).trans (representations_le X Y zero)
  have h2 : cubeSize (Fin n) = 2 ^ n := by simp [cubeSize]
  rw [h2] at h1
  have h3 : (0 : ℝ) < 2 ^ n := by positivity
  exact le_of_mul_le_mul_right (by linarith) h3

lemma MPromise.tau_le_one (hτ : 0 < τ) (h : MPromise P τ X Y δ r) : τ ≤ 1 := by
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

/-- A non-period `v` is detected by a label with coefficient of magnitude at least `τ`. -/
theorem MPromise.large_coefficient (hτ : 0 < τ) (h : MPromise P τ X Y δ r) (v : Fin n → Bool)
    (hv : ∃ x, fR P (sh x v) ≠ fR P x) :
    ∃ u, dotZ u v = 1 ∧ (τ : ℝ) ≤ |coef (fR P) u| := by
  have hrep : ∀ s, δ * cubeSize (Fin n) ≤
      (((X ×ˢ Y).filter fun xy => sh xy.1 xy.2 = s).card : ℝ) := by
    have h2 : cubeSize (Fin n) = 2 ^ n := by simp [cubeSize]
    rw [h2]; exact h.representations
  obtain ⟨u, hu, hb⟩ := missed_direction (fR P) (fR_cases P) X Y δ h.density r
    hrep h.rank v hv
  refine ⟨u, hu, h.tolerance.trans ?_⟩
  have hr : (0 : ℝ) < 2 * r := by
    have : (0 : ℝ) < r := by exact_mod_cast h.rank_pos hτ
    linarith
  rw [div_le_iff₀ hr]
  linarith

end Promise

/-- **Theorem 4 for the sign of one mixed comparison.** Under the mean hypothesis (one mean
algorithm for the doubled read bound `2R`), the read bound `R` of the comparison at grid depth
`q`, and the promise (which is not an input), the output `C` of `mSketch` is a reduced echelon
list of parity labels such that

* its common kernel is exactly the period space of the sign;
* the answers `C x` determine the sign;
* the sign is the original comparison evaluated on the word carrying the answers at the pivot
  positions and zeros elsewhere (the decoder);
* it is optimal, in queries, in answers and in matrix rank. -/
theorem mParity_sketch (hread : P.ReadBound ordUnit q R) (τ : ℚ) (hτ : 0 < τ)
    (X Y : Finset (Fin n → Bool)) (δ : ℝ) (r : ℕ) (promise : MPromise P τ X Y δ r) :
    Reduced (mSketch P O q τ hτ) ∧
    (∀ z, Ker (mSketch P O q τ hτ) z ↔ ∀ x, fR P (sh x z) = fR P x) ∧
    (∀ x y, (∀ pr ∈ mSketch P O q τ hτ, dotZ pr.2 x = dotZ pr.2 y) → fR P x = fR P y) ∧
    (∀ x, fR P (place (mSketch P O q τ hτ) fun qr => dotZ qr x) = fR P x) ∧
    (∀ (M : Type) [Fintype M] (Q : M → Fin n → Bool),
      (∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → fR P x = fR P y) →
      (mSketch P O q τ hτ).length ≤ Fintype.card M ∧
      2 ^ (mSketch P O q τ hτ).length ≤
        (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card) ∧
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2)),
      (∀ x y : Fin n → Bool, A.mulVec (fun i => if x i then 1 else 0) =
        A.mulVec (fun i => if y i then 1 else 0) → fR P x = fR P y) →
      (mSketch P O q τ hτ).length ≤ A.rank) := by
  classical
  have hτ1 := promise.tau_le_one hτ
  have hacc := mMassEst_accurate P O q hread hτ hτ1
  obtain ⟨hfound, hsupp⟩ := search_final hacc (sum_fR_sq P) hτ1 hτ
  have hred : Reduced (mSketch P O q τ hτ) := eliminate_reduced _
  have hker : ∀ z, Ker (mSketch P O q τ hτ) z ↔ ∀ x, fR P (sh x z) = fR P x := by
    intro z
    rw [mSketch, eliminate_ker]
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
      have h0' : (0 : ℝ) < τ := by exact_mod_cast hτ
      nlinarith
  refine ⟨hred, hker, determined _ fun z hz => (hker z).mp hz,
    decode _ hred fun z hz => (hker z).mp hz, ?_, ?_⟩
  · intro M _ Q hQ
    exact ⟨queries_lower_bound _ hred (fun z hz => (hker z).mpr hz) Q hQ,
      answers_lower_bound _ hred (fun z hz => (hker z).mpr hz) Q hQ⟩
  · intro m A hA
    exact rank_lower_bound _ hred (fun z hz => (hker z).mpr hz) A hA

/-- The retained labels all carry a nonzero coefficient, and all coefficients of magnitude at
least `τ` are retained. -/
theorem mRetained_spec (hread : P.ReadBound ordUnit q R) (τ : ℚ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (∀ w, (τ : ℝ) ≤ |coef (fR P) w| → w ∈ mRetained P O q τ hτ) ∧
    (∀ u ∈ mRetained P O q τ hτ, (τ : ℝ) ^ 2 / 2 ≤ coef (fR P) u ^ 2) :=
  search_final (mMassEst_accurate P O q hread hτ hτ1) (sum_fR_sq P) hτ1 hτ

/-- At most `2/τ²` prefixes are retained at every level of the search. -/
theorem mRetained_per_level (hread : P.ReadBound ordUnit q R) (τ : ℚ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (j : ℕ) (hj : j ≤ n) :
    ((search (mMassEst P O q τ hτ) (3 * τ ^ 2 / 4) j).length : ℝ) ≤ 2 / (τ : ℝ) ^ 2 :=
  search_length (mMassEst_accurate P O q hread hτ hτ1) (sum_fR_sq P) hτ1 hτ j hj

/-- The output has at most `n` rows. -/
theorem mSketch_length_le (τ : ℚ) (hτ : 0 < τ) : (mSketch P O q τ hτ).length ≤ n :=
  (eliminate_reduced _).length_le

/-- The promise is satisfiable for every mixed comparison: with `X = Y = 𝔽₂ⁿ` every sum has
exactly `N` representations (`δ = 1`) and the rank is at most `N`. -/
theorem mPromise_full : MPromise P (1 / (2 * 2 ^ n)) univ univ 1 (2 ^ n) where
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

end Main
end ThresholdCounting.Mixed
