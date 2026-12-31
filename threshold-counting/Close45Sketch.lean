module

public import MixedSketchInput
public import ClockTheorem1

@[expose] public section

/-!
# Theorem 4 in the table model of Theorem 1

Theorem 1 is stated for comparisons whose score is a sum of explicit rational tables of scope
at most `d` ("charging the tables and laws to `L`"), and Theorem 4 asks for "one rational
polynomial comparison on `n` bits *in the model of Theorem 1*".  This file carries out the
construction of Theorem 4 for such a comparison: the score is `rscore T x = ∑ j (T j).value x`
for an explicit finite family `T` of rational tables of scope at most `d` on `n` bits, and the
comparison is `rscore T x ≥ θ`.

For a level `lv`, a label `u` and an integer `l`, one call of the Theorem 1 solver
(`ProductPanel.tables`) is made on `2n` fair bits with the four comparisons of the paper: the
original comparison on the first word, the same comparison read through `Sketch.mixMap lv`, and
`H ≥ l`, `H ≥ l + 1` where `H = Sketch.Hn lv u`.  The four tables are built with
`Mixed.relabelT` and `Mixed.unitT`, exactly as in the doubled instance of the mixed track.

`rmassEst_accurate` is the accuracy certificate needed by the generic prefix search of
`SketchSearch.lean`; `rparity_sketch` is Theorem 4 itself.
-/


namespace ThresholdCounting.Close45
open Finset ProductPanel Sketch

section Estimate
variable {n d : ℕ} {Jt : Type} [Fintype Jt]
  (T : Jt → RationalTable (fun _ : Fin n => Bool) d) (θ : ℚ)

/-- The score of the comparison: a sum of explicit rational tables of scope at most `d`. -/
def rscore (x : Fin n → Bool) : ℚ := ∑ j, (T j).value x

/-- The sign of the comparison `rscore T x ≥ θ`, as a rational. -/
def rsignQ (x : Fin n → Bool) : ℚ := if θ ≤ rscore T x then 1 else -1

/-- The sign of the comparison `rscore T x ≥ θ`. -/
def rsignOf (x : Fin n → Bool) : ℝ := if θ ≤ rscore T x then 1 else -1

lemma rsignOf_eq (x : Fin n → Bool) : rsignOf T θ x = (rsignQ T θ x : ℝ) := by
  unfold rsignOf rsignQ; split <;> simp

lemma rsignOf_cases (x : Fin n → Bool) : rsignOf T θ x = 1 ∨ rsignOf T θ x = -1 := by
  unfold rsignOf; split <;> simp

/-! ### The four comparisons of one call -/

/-- The tables of one call: the comparison on the first word, the comparison read through
`mixMap lv`, and the two unary weight comparisons. -/
def rTab (lv : ℕ) (u : Fin n → Bool) :
    ∀ s, Mixed.dJ Jt n s → RationalTable (fun _ : Pair n => Bool) (max 1 d)
  | .left, j => Mixed.relabelT (Mixed.emInl n) (T j) (le_max_right 1 d)
  | .right, j => Mixed.relabelT (Mixed.emMix n lv) (T j) (le_max_right 1 d)
  | .low, k => Mixed.unitT (le_max_left 1 d) (onBit lv u k) k
  | .high, k => Mixed.unitT (le_max_left 1 d) (onBit lv u k) k

/-- The answers of the four comparisons on a pair of words. -/
def ranswers4 (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (x : Pair n → Bool) : Slot → Bool :=
  comparisons (J := Mixed.dJ Jt n) RationalTable.value (rTab T lv u) (thresholds θ l) x

lemma rsum_left (lv : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) :
    ∑ t, (rTab T lv u .left t).value x = rscore T (x ∘ Sum.inl) := by
  refine sum_congr rfl fun j _ => ?_
  rw [rTab, Mixed.relabelT_value]
  rfl

lemma rsum_right (lv : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) :
    ∑ t, (rTab T lv u .right t).value x =
      rscore T (Sketch.mix (pre lv) (x ∘ Sum.inl) (x ∘ Sum.inr)) := by
  refine sum_congr rfl fun j _ => ?_
  rw [rTab, Mixed.relabelT_value]
  exact congrArg _ (comp_mixMap lv x)

lemma rsum_bits (lv : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) :
    (∑ k, if onBit lv u k && x k then (1 : ℚ) else 0) = (Hn lv u x : ℚ) := by
  simp [Hn]

lemma rsum_low (lv : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) :
    ∑ t, (rTab T lv u .low t).value x = (Hn lv u x : ℚ) := by
  refine Eq.trans ?_ (rsum_bits lv u x)
  exact sum_congr rfl fun k _ => rfl

lemma rsum_high (lv : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) :
    ∑ t, (rTab T lv u .high t).value x = (Hn lv u x : ℚ) := by
  refine Eq.trans ?_ (rsum_bits lv u x)
  exact sum_congr rfl fun k _ => rfl

lemma ranswers4_left (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (x : Pair n → Bool) :
    ranswers4 T θ lv u l x .left = decide (θ ≤ rscore T (x ∘ Sum.inl)) := by
  unfold ranswers4 comparisons
  apply decide_eq_decide.mpr
  rw [rsum_left]; rfl

lemma ranswers4_right (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (x : Pair n → Bool) :
    ranswers4 T θ lv u l x .right =
      decide (θ ≤ rscore T (Sketch.mix (pre lv) (x ∘ Sum.inl) (x ∘ Sum.inr))) := by
  unfold ranswers4 comparisons
  apply decide_eq_decide.mpr
  rw [rsum_right]; rfl

lemma ranswers4_low (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (x : Pair n → Bool) :
    ranswers4 T θ lv u l x .low = decide (l ≤ Hn lv u x) := by
  unfold ranswers4 comparisons
  apply decide_eq_decide.mpr
  rw [rsum_low]
  simp [thresholds]

lemma ranswers4_high (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (x : Pair n → Bool) :
    ranswers4 T θ lv u l x .high = decide (l + 1 ≤ Hn lv u x) := by
  unfold ranswers4 comparisons
  apply decide_eq_decide.mpr
  rw [rsum_high]
  simp only [thresholds]
  norm_cast

/-- The enumeration orders of the summands of the four comparisons. -/
def rJO (jo : Order Jt) : ∀ s, Order (Mixed.dJ Jt n s)
  | .left => jo
  | .right => jo
  | .low => ordSum (ordFin n) (ordFin n)
  | .high => ordSum (ordFin n) (ordFin n)

/-- **The single entry point to the Theorem 1 solver.** One call on `2n` fair bits with four
comparisons given by explicit rational tables of scope at most `max 1 d`, at tolerance `ε`. -/
def rsolverCall (jo : Order Jt) (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (ε : ℚ) (he : 0 < ε) :=
  ProductPanel.tables (d := max 1 d) (fairLaw (I := Pair n)) (fun _ => bools)
    (ordSum (ordFin n) (ordFin n)) ordSlot (rJO jo) he (rTab T lv u) (thresholds θ l)

/-- Certificate of one call: the certificate `ProductPanel.Accurate` of Theorem 1. -/
theorem rsolverCall_spec (jo : Order Jt) (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (ε : ℚ)
    (he : 0 < ε) (hr : ε ≤ 1) :
    Accurate (fairLaw (I := Pair n)) (ranswers4 T θ lv u l)
      (inputBits (withThreshold (fun s j => (rTab T lv u s j).fraction) (thresholds θ l)))
      (max 1 d) ε (rsolverCall T θ jo lv u l ε he) :=
  tables_spec _ _ _ _ _ he hr _ _ (fun _ _ => by norm_num [fairLaw])
    (fun _ => by norm_num [fairLaw])

/-- Difference of the two empirical frequencies on the list returned by one call. -/
def rsliceEst (jo : Order Jt) (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (ε : ℚ) (he : 0 < ε) : ℚ :=
  eventFrequency (rsolverCall T θ jo lv u l ε he).1 (plusEvent ∘ ranswers4 T θ lv u l) -
    eventFrequency (rsolverCall T θ jo lv u l ε he).1 (minusEvent ∘ ranswers4 T θ lv u l)

/-- The estimate of the mass above the `lv`-prefix of `u`: one call for every `0 ≤ l ≤ 2lv`. -/
def rmassEst (jo : Order Jt) (τ : ℚ) (hτ : 0 < τ) (lv : ℕ) (u : Fin n → Bool) : ℚ :=
  ∑ l ∈ range (2 * lv + 1), (-1) ^ l * rsliceEst T θ jo lv u l (tol τ lv) (tol_pos hτ lv)

/-- Product of the two signs. -/
def rcorrQ (lv : ℕ) (x : Pair n → Bool) : ℚ :=
  rsignQ T θ (x ∘ Sum.inl) * rsignQ T θ (Sketch.mix (pre lv) (x ∘ Sum.inl) (x ∘ Sum.inr))

lemma rslice_true (lv : ℕ) (u : Fin n → Bool) (l : ℕ) :
    eventMass (fairLaw (I := Pair n)) (plusEvent ∘ ranswers4 T θ lv u l) -
      eventMass (fairLaw (I := Pair n)) (minusEvent ∘ ranswers4 T θ lv u l) =
    ∑ x, wordMass (fairLaw (I := Pair n)) x *
      (if Hn lv u x = l then rcorrQ T θ lv x else 0) := by
  unfold eventMass
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.comp, plusEvent, minusEvent, ranswers4_left, ranswers4_right,
    ranswers4_low, ranswers4_high, rcorrQ, rsignQ]
  rcases Nat.lt_trichotomy (Hn lv u x) l with h | h | h
  · have h1 : ¬ l ≤ Hn lv u x := by omega
    simp [h1, h.ne]
  · by_cases a1 : θ ≤ rscore T (x ∘ Sum.inl) <;>
      by_cases a2 : θ ≤ rscore T (Sketch.mix (pre lv) (x ∘ Sum.inl) (x ∘ Sum.inr)) <;>
      simp [h, a1, a2]
  · have h1 : l ≤ Hn lv u x := by omega
    have h2 : l + 1 ≤ Hn lv u x := by omega
    simp [h1, h2, h.ne']

/-- The exact quantity estimated at level `lv`. -/
def rtrueQ (lv : ℕ) (u : Fin n → Bool) : ℚ :=
  ∑ x, wordMass (fairLaw (I := Pair n)) x * rcorrQ T θ lv x * (-1) ^ Hn lv u x

lemma rsum_slices (lv : ℕ) (u : Fin n → Bool) :
    ∑ l ∈ range (2 * lv + 1), (-1 : ℚ) ^ l *
      (∑ x, wordMass (fairLaw (I := Pair n)) x *
        (if Hn lv u x = l then rcorrQ T θ lv x else 0)) = rtrueQ T θ lv u := by
  unfold rtrueQ
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (Hn lv u x)]
  · simp; ring
  · intro l _ hl
    simp [Ne.symm hl]
  · intro h
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le (Hn_le lv u x))) h

/-- **Finding large coefficients**: the estimated quantity is the prefix mass. -/
theorem rtrueQ_eq_mass (lv : ℕ) (u : Fin n → Bool) :
    ((rtrueQ T θ lv u : ℚ) : ℝ) = mass (rsignOf T θ) (pre lv) u := by
  rw [mass_eq_correlation, rtrueQ, Rat.cast_sum, eq_div_iff
    (mul_pos cubeSize_pos cubeSize_pos).ne', sum_mul]
  have e := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool)
    (fun x : Pair n → Bool => rsignOf T θ (x ∘ Sum.inl) *
        rsignOf T θ (Sketch.mix (pre lv) (x ∘ Sum.inl) (x ∘ Sum.inr)) *
      (chi (mask (pre lv) u) (x ∘ Sum.inl) * chi (mask (pre lv) u) (x ∘ Sum.inr)))
    (fun p : (Fin n → Bool) × (Fin n → Bool) => rsignOf T θ p.1 *
        rsignOf T θ (Sketch.mix (pre lv) p.1 p.2) *
      (chi (mask (pre lv) u) p.1 * chi (mask (pre lv) u) p.2))
    (fun x => rfl)
  rw [Fintype.sum_prod_type] at e
  rw [← e]
  refine sum_congr rfl fun x _ => ?_
  push_cast
  rw [wordMass_fair, sign_Hn, rcorrQ]
  push_cast
  rw [← rsignOf_eq, ← rsignOf_eq]
  have := (mul_pos (cubeSize_pos (I := Fin n)) (cubeSize_pos (I := Fin n))).ne'
  generalize cubeSize (Fin n) * cubeSize (Fin n) = N2 at this ⊢
  field_simp

/-- The estimator built from the Theorem 1 solver meets the accuracy needed by the search:
tolerance `τ²/(16(2lv+1))` per call gives total error at most `τ²/4`. -/
theorem rmassEst_accurate (jo : Order Jt) {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    EstimatorAccurate (rmassEst T θ jo τ hτ) (rsignOf T θ) τ := by
  intro lv _ u
  rw [← rtrueQ_eq_mass, ← Rat.cast_sub, ← Rat.cast_abs]
  have goal : |rmassEst T θ jo τ hτ lv u - rtrueQ T θ lv u| ≤ τ ^ 2 / 4 := by
    rw [← rsum_slices, rmassEst, ← sum_sub_distrib]
    have slice (l : ℕ) : |(-1 : ℚ) ^ l * rsliceEst T θ jo lv u l (tol τ lv) (tol_pos hτ lv) -
        (-1) ^ l * (∑ x, wordMass (fairLaw (I := Pair n)) x *
          (if Hn lv u x = l then rcorrQ T θ lv x else 0))| ≤ 3 * tol τ lv / 2 := by
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← rslice_true T θ,
        rsliceEst]
      have h := (rsolverCall_spec T θ jo lv u l (tol τ lv) (tol_pos hτ lv)
        (tol_le_one hτ hτ1 lv)).2.2.1
      have hp := abs_le.mp (h plusEvent).2
      have hm := abs_le.mp (h minusEvent).2
      rw [abs_le]
      constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]
    calc |∑ l ∈ range (2 * lv + 1), ((-1 : ℚ) ^ l *
            rsliceEst T θ jo lv u l (tol τ lv) (tol_pos hτ lv) -
          (-1) ^ l * (∑ x, wordMass (fairLaw (I := Pair n)) x *
            (if Hn lv u x = l then rcorrQ T θ lv x else 0)))|
        ≤ ∑ _l ∈ range (2 * lv + 1), 3 * tol τ lv / 2 :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => slice l)
      _ = (2 * lv + 1) * (3 * tol τ lv / 2) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ = 3 * τ ^ 2 / 32 := by
          unfold tol
          have : (2 * (lv : ℚ) + 1) ≠ 0 := by positivity
          field_simp
          ring
      _ ≤ τ ^ 2 / 4 := by nlinarith [sq_nonneg τ]
  have := (Rat.cast_le (K := ℝ)).mpr goal
  push_cast at this ⊢
  exact this

end Estimate

/-! ### Theorem 4 -/

section Main
variable {n d : ℕ} {Jt : Type} [Fintype Jt]
  (T : Jt → RationalTable (fun _ : Fin n => Bool) d) (θ : ℚ) (jo : Order Jt)

/-- The labels retained by the prefix search at the last level. -/
def rretained (τ : ℚ) (hτ : 0 < τ) : List (Fin n → Bool) :=
  search (rmassEst T θ jo τ hτ) (3 * τ ^ 2 / 4) n

/-- **The algorithm of Theorem 4.** The output is a list of query labels, each with its pivot
coordinate, in reduced echelon form. -/
def rsketch (τ : ℚ) (hτ : 0 < τ) : List (Row n) := eliminate (rretained T θ jo τ hτ)

lemma sum_rsignOf_sq : ∑ x, rsignOf T θ x ^ 2 = cubeSize (Fin n) := by
  have h (x : Fin n → Bool) : rsignOf T θ x ^ 2 = 1 := by
    rcases rsignOf_cases T θ x with e | e <;> rw [e] <;> norm_num
  simp only [h, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact card_cube

section Promise
variable (τ : ℚ) (X Y : Finset (Fin n → Bool)) (δ : ℝ) (r : ℕ)

/-- The promise of Theorem 4: every sum has at least `δN` representations in `X × Y`, and the
real matrix `(f(x+y))_{x∈X, y∈Y}` has rank at most `r`; the tolerance satisfies
`0 < τ ≤ δ²/(2r)`. -/
structure RPromise : Prop where
  density : 0 ≤ δ
  representations : ∀ s, δ * 2 ^ n ≤ (((X ×ˢ Y).filter fun xy => sh xy.1 xy.2 = s).card : ℝ)
  rank : (Matrix.of fun (x : X) (y : Y) => rsignOf T θ (sh x.1 y.1)).rank ≤ r
  tolerance : (τ : ℝ) ≤ δ ^ 2 / (2 * r)

variable {T θ τ X Y δ r}

lemma RPromise.rank_pos (hτ : 0 < τ) (h : RPromise T θ τ X Y δ r) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with e | e
  · have := h.tolerance
    rw [e] at this
    have h0 : (0 : ℝ) < τ := by exact_mod_cast hτ
    simp at this
    linarith
  · exact e

lemma RPromise.delta_le_one (h : RPromise T θ τ X Y δ r) : δ ≤ 1 := by
  have h1 := (h.representations zero).trans (representations_le X Y zero)
  have h2 : cubeSize (Fin n) = 2 ^ n := by simp [cubeSize]
  rw [h2] at h1
  have h3 : (0 : ℝ) < 2 ^ n := by positivity
  exact le_of_mul_le_mul_right (by linarith) h3

lemma RPromise.tau_le_one (hτ : 0 < τ) (h : RPromise T θ τ X Y δ r) : τ ≤ 1 := by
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
theorem RPromise.large_coefficient (hτ : 0 < τ) (h : RPromise T θ τ X Y δ r)
    (v : Fin n → Bool) (hv : ∃ x, rsignOf T θ (sh x v) ≠ rsignOf T θ x) :
    ∃ u, dotZ u v = 1 ∧ (τ : ℝ) ≤ |coef (rsignOf T θ) u| := by
  have hrep : ∀ s, δ * cubeSize (Fin n) ≤
      (((X ×ˢ Y).filter fun xy => sh xy.1 xy.2 = s).card : ℝ) := by
    have h2 : cubeSize (Fin n) = 2 ^ n := by simp [cubeSize]
    rw [h2]; exact h.representations
  obtain ⟨u, hu, hb⟩ := missed_direction (rsignOf T θ) (rsignOf_cases T θ) X Y δ h.density r
    hrep h.rank v hv
  refine ⟨u, hu, h.tolerance.trans ?_⟩
  have hr : (0 : ℝ) < 2 * r := by
    have : (0 : ℝ) < r := by exact_mod_cast h.rank_pos hτ
    linarith
  rw [div_le_iff₀ hr]
  linarith

end Promise

variable {T θ}

/-- **Theorem 4 (correctness), in the table model of Theorem 1.** Under the promise, which is
not an input, the output `C` of `rsketch` is a reduced echelon list of parity labels such that

* its common kernel is exactly the period space of the sign `f`;
* the answers `C x` determine `f(x)`;
* `f(x)` is the original comparison evaluated on the word carrying the answers at the pivot
  positions and zeros elsewhere (the decoder);
* it is optimal: any family of parity queries whose answers determine `f` has at least `|C|`
  queries, and produces at least `2^|C|` distinct answer vectors; any matrix `A` over `𝔽₂` with
  `f(x)` a function of `A x` has rank at least `|C|`. -/
theorem rparity_sketch (jo : Order Jt) (τ : ℚ) (hτ : 0 < τ) (X Y : Finset (Fin n → Bool))
    (δ : ℝ) (r : ℕ) (promise : RPromise T θ τ X Y δ r) :
    Reduced (rsketch T θ jo τ hτ) ∧
    (∀ z, Ker (rsketch T θ jo τ hτ) z ↔ ∀ x, rsignOf T θ (sh x z) = rsignOf T θ x) ∧
    (∀ x y, (∀ pr ∈ rsketch T θ jo τ hτ, dotZ pr.2 x = dotZ pr.2 y) →
      rsignOf T θ x = rsignOf T θ y) ∧
    (∀ x, rsignOf T θ (place (rsketch T θ jo τ hτ) fun q => dotZ q x) = rsignOf T θ x) ∧
    (∀ (M : Type) [Fintype M] (Q : M → Fin n → Bool),
      (∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → rsignOf T θ x = rsignOf T θ y) →
      (rsketch T θ jo τ hτ).length ≤ Fintype.card M ∧
      2 ^ (rsketch T θ jo τ hτ).length ≤
        (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card) ∧
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod 2)),
      (∀ x y : Fin n → Bool, A.mulVec (fun i => if x i then 1 else 0) =
        A.mulVec (fun i => if y i then 1 else 0) → rsignOf T θ x = rsignOf T θ y) →
      (rsketch T θ jo τ hτ).length ≤ A.rank) := by
  classical
  have hτ1 := promise.tau_le_one hτ
  have hacc := rmassEst_accurate T θ jo hτ hτ1
  obtain ⟨hfound, hsupp⟩ := search_final hacc (sum_rsignOf_sq T θ) hτ1 hτ
  have hred : Reduced (rsketch T θ jo τ hτ) := eliminate_reduced _
  have hker : ∀ z, Ker (rsketch T θ jo τ hτ) z ↔
      ∀ x, rsignOf T θ (sh x z) = rsignOf T θ x := by
    intro z
    rw [rsketch, eliminate_ker]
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
theorem rretained_spec (jo : Order Jt) (τ : ℚ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (∀ w, (τ : ℝ) ≤ |coef (rsignOf T θ) w| → w ∈ rretained T θ jo τ hτ) ∧
    (∀ u ∈ rretained T θ jo τ hτ, (τ : ℝ) ^ 2 / 2 ≤ coef (rsignOf T θ) u ^ 2) :=
  search_final (rmassEst_accurate T θ jo hτ hτ1) (sum_rsignOf_sq T θ) hτ1 hτ

/-- At most `2/τ²` prefixes are retained at every level of the search. -/
theorem rretained_per_level (jo : Order Jt) (τ : ℚ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (lv : ℕ)
    (hj : lv ≤ n) :
    ((search (rmassEst T θ jo τ hτ) (3 * τ ^ 2 / 4) lv).length : ℝ) ≤ 2 / (τ : ℝ) ^ 2 :=
  search_length (rmassEst_accurate T θ jo hτ hτ1) (sum_rsignOf_sq T θ) hτ1 hτ lv hj

/-- The output has at most `n` rows. -/
theorem rsketch_length_le (jo : Order Jt) (τ : ℚ) (hτ : 0 < τ) :
    (rsketch T θ jo τ hτ).length ≤ n := (eliminate_reduced _).length_le

/-- The promise is satisfiable for every comparison: with `X = Y = 𝔽₂ⁿ` every sum has exactly
`N` representations (`δ = 1`), and the rank is at most `N`. -/
theorem rpromise_full (T : Jt → RationalTable (fun _ : Fin n => Bool) d) (θ : ℚ) :
    RPromise T θ (1 / (2 * 2 ^ n)) univ univ 1 (2 ^ n) where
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

end ThresholdCounting.Close45
