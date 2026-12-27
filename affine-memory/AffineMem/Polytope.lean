module

public import Mathlib

/-! # Linear minimization over a bounded rational polytope

For a bounded nonempty polytope `{x | ∀ i, ∑ j, A i j * x j ≤ b i}` with rational data there is
one positive integer `m0` such that every real linear functional attains its minimum over the
polytope at a point with all coordinates in `(1/m0) ℤ` (`exists_common_denominator`).

Proof.  Among the minimizers take one whose set of tight constraints cannot be enlarged: if a
nonzero direction `y` is annihilated by all tight rows, move along `±y` (the sign not
increasing the objective) until a new constraint becomes tight (ratio test; the polytope is
bounded).  At the end the tight rows have trivial common kernel, so the point is the unique
solution of its tight equations.  Applying a `ℚ`-linear retraction `ℝ → ℚ` to the coordinates
gives a rational solution of the same equations, which by uniqueness is the point itself.  For
each set of rows there is at most one such rational point, so finitely many in all; `m0` is the
product of their denominators. -/

@[expose] public section

namespace AffineMemory

open Finset

section Polytope

variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- The polytope `{x | A x ≤ b}` with rational data. -/
def ratPoly (A : ι → n → ℚ) (b : ι → ℚ) : Set (n → ℝ) :=
  {x | ∀ i, ∑ j, (A i j : ℝ) * x j ≤ b i}

/-- The value of row `i` at `x`. -/
def rowDot (A : ι → n → ℚ) (i : ι) (x : n → ℝ) : ℝ := ∑ j, (A i j : ℝ) * x j

omit [Fintype ι] in
theorem rowDot_add_smul (A : ι → n → ℚ) (i : ι) (x y : n → ℝ) (s : ℝ) :
    rowDot A i (x + s • y) = rowDot A i x + s * rowDot A i y := by
  simp only [rowDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by ring

open Classical in
/-- The constraints tight at `x`. -/
noncomputable def tight (A : ι → n → ℚ) (b : ι → ℚ) (x : n → ℝ) : Finset ι :=
  univ.filter fun i => rowDot A i x = b i

theorem mem_tight {A : ι → n → ℚ} {b : ι → ℚ} {x : n → ℝ} {i : ι} :
    i ∈ tight A b x ↔ rowDot A i x = b i := by
  simp [tight]

/-- Ratio test: along a nonzero direction killed by the tight rows, a bounded polytope has a
point with strictly more tight constraints. -/
theorem exists_more_tight (A : ι → n → ℚ) (b : ι → ℚ) {R : ℝ}
    (hbdd : ∀ x ∈ ratPoly A b, ∀ j, |x j| ≤ R)
    {x : n → ℝ} (hx : x ∈ ratPoly A b) {y : n → ℝ} (hy : y ≠ 0)
    (hker : ∀ i ∈ tight A b x, rowDot A i y = 0) :
    ∃ s : ℝ, 0 ≤ s ∧ x + s • y ∈ ratPoly A b ∧
      (tight A b x).card < (tight A b (x + s • y)).card := by
  classical
  let I : Finset ι := univ.filter fun i => 0 < rowDot A i y
  have hI : I.Nonempty := by
    by_contra hI
    rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hle : ∀ i, rowDot A i y ≤ 0 := fun i => by
      by_contra h
      rw [not_le] at h
      have : i ∈ I := by simp [I, h]
      rw [hI] at this
      exact absurd this (Finset.notMem_empty i)
    obtain ⟨j0, hj0⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.1 hy
    have hpos : 0 < |y j0| := abs_pos.2 hj0
    have hR : 0 ≤ R := (abs_nonneg _).trans (hbdd x hx j0)
    let s := (R + 1 + |x j0|) / |y j0|
    have hs : 0 ≤ s := div_nonneg (by positivity) hpos.le
    have hin : x + s • y ∈ ratPoly A b := fun i => by
      change rowDot A i (x + s • y) ≤ b i
      rw [rowDot_add_smul]
      have hxi : rowDot A i x ≤ b i := hx i
      have := mul_nonpos_of_nonneg_of_nonpos hs (hle i)
      linarith
    have h1 := hbdd _ hin j0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : |s * y j0| = R + 1 + |x j0| := by
      rw [abs_mul, abs_of_nonneg hs]
      simp only [s]
      field_simp
    have h3 : |s * y j0| ≤ |x j0 + s * y j0| + |x j0| :=
      calc |s * y j0| = |(x j0 + s * y j0) + -(x j0)| := by congr 1; ring
        _ ≤ |x j0 + s * y j0| + |-(x j0)| := abs_add_le _ _
        _ = |x j0 + s * y j0| + |x j0| := by rw [abs_neg]
    linarith
  obtain ⟨i0, hi0, hmin⟩ :=
    Finset.exists_min_image I (fun i => (b i - rowDot A i x) / rowDot A i y) hI
  have hi0pos : 0 < rowDot A i0 y := by simpa [I] using hi0
  have hxi0 : rowDot A i0 x ≤ b i0 := hx i0
  set s := (b i0 - rowDot A i0 x) / rowDot A i0 y with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hi0pos.le
  have hin : x + s • y ∈ ratPoly A b := fun i => by
    change rowDot A i (x + s • y) ≤ b i
    rw [rowDot_add_smul]
    have hxi : rowDot A i x ≤ b i := hx i
    rcases le_or_gt (rowDot A i y) 0 with h | h
    · have := mul_nonpos_of_nonneg_of_nonpos hs0 h
      linarith
    · have hle : s ≤ (b i - rowDot A i x) / rowDot A i y := hmin i (by simp [I, h])
      rw [le_div_iff₀ h] at hle
      linarith
  refine ⟨s, hs0, hin, Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩⟩
  · rw [mem_tight, rowDot_add_smul, hker i hi, mul_zero, add_zero]
    exact mem_tight.1 hi
  · have h0 : i0 ∈ tight A b (x + s • y) := by
      rw [mem_tight, rowDot_add_smul, hs, div_mul_cancel₀ _ hi0pos.ne']
      ring
    have := hker i0 (hsub h0)
    linarith

/-- Some minimizer of a linear functional has tight rows with trivial common kernel. -/
theorem exists_min_trivial_ker (A : ι → n → ℚ) (b : ι → ℚ) {R : ℝ}
    (hbdd : ∀ x ∈ ratPoly A b, ∀ j, |x j| ≤ R) (c : n → ℝ) :
    ∀ (d : ℕ) (x : n → ℝ), x ∈ ratPoly A b →
      (∀ z ∈ ratPoly A b, ∑ j, c j * x j ≤ ∑ j, c j * z j) →
      Fintype.card ι - (tight A b x).card = d →
      ∃ x' ∈ ratPoly A b, (∀ z ∈ ratPoly A b, ∑ j, c j * x' j ≤ ∑ j, c j * z j) ∧
        ∀ y, (∀ i ∈ tight A b x', rowDot A i y = 0) → y = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x hx hmin hd
    by_cases hk : ∀ y, (∀ i ∈ tight A b x, rowDot A i y = 0) → y = 0
    · exact ⟨x, hx, hmin, hk⟩
    · simp only [not_forall] at hk
      obtain ⟨y, hyker, hy⟩ := hk
      obtain ⟨y', hy', hker', hc'⟩ : ∃ y', y' ≠ 0 ∧
          (∀ i ∈ tight A b x, rowDot A i y' = 0) ∧ ∑ j, c j * y' j ≤ 0 := by
        rcases le_total (∑ j, c j * y j) 0 with h | h
        · exact ⟨y, hy, hyker, h⟩
        · refine ⟨-y, neg_ne_zero.2 hy, fun i hi => ?_, ?_⟩
          · have := hyker i hi
            simp only [rowDot, Pi.neg_apply, mul_neg, sum_neg_distrib] at this ⊢
            linarith
          · simp only [Pi.neg_apply, mul_neg, sum_neg_distrib]
            linarith
      obtain ⟨s, hs, hin, hcard⟩ := exists_more_tight A b hbdd hx hy' hker'
      have hobj : ∑ j, c j * (x + s • y') j = ∑ j, c j * x j + s * ∑ j, c j * y' j := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
        congr 1
        exact sum_congr rfl fun j _ => by ring
      have hle : ∑ j, c j * (x + s • y') j ≤ ∑ j, c j * x j := by
        rw [hobj]
        have := mul_nonpos_of_nonneg_of_nonpos hs hc'
        linarith
      have hcu : (tight A b (x + s • y')).card ≤ Fintype.card ι := Finset.card_le_univ _
      exact ih _ (by omega) (x + s • y') hin (fun z hz => hle.trans (hmin z hz)) rfl

omit [Fintype ι] in
/-- A real solution of rational equations whose rows have trivial common kernel is rational. -/
theorem exists_rat_of_trivial_ker (A : ι → n → ℚ) (b : ι → ℚ) (T : Finset ι) {x : n → ℝ}
    (hx : ∀ i ∈ T, rowDot A i x = b i)
    (hk : ∀ y, (∀ i ∈ T, rowDot A i y = 0) → y = 0) :
    ∃ q : n → ℚ, x = (fun j => (q j : ℝ)) ∧ ∀ i ∈ T, ∑ j, A i j * q j = b i := by
  have hinj : LinearMap.ker (Algebra.linearMap ℚ ℝ) = ⊥ :=
    LinearMap.ker_eq_bot.2 (by intro a b h; simpa using h)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  have hπq : ∀ r : ℚ, π (r : ℝ) = r := fun r => by simpa using LinearMap.congr_fun hπ r
  have hπmul : ∀ (a : ℚ) (r : ℝ), π ((a : ℝ) * r) = a * π r := fun a r => by
    rw [← Rat.smul_def, map_smul, smul_eq_mul]
  let q : n → ℚ := fun j => π (x j)
  have hq : ∀ i ∈ T, ∑ j, A i j * q j = b i := fun i hi => by
    have := congrArg π (hx i hi)
    rw [rowDot, map_sum, hπq] at this
    rw [← this]
    exact sum_congr rfl fun j _ => (hπmul _ _).symm
  refine ⟨q, ?_, hq⟩
  have : x - (fun j => (q j : ℝ)) = 0 := hk _ fun i hi => by
    have h1 := hx i hi
    have h2 : rowDot A i (fun j => (q j : ℝ)) = b i := by
      rw [← hq i hi]
      simp only [rowDot]
      push_cast
      rfl
    simp only [rowDot, Pi.sub_apply, mul_sub, sum_sub_distrib] at h1 h2 ⊢
    linarith
  exact sub_eq_zero.1 this

/-- **Common denominator of optimal vertices.**  For a bounded nonempty polytope with rational
data there is a positive integer `m0` such that every real linear functional is minimized over
the polytope at a point all of whose coordinates are integer multiples of `1/m0`. -/
theorem exists_common_denominator (A : ι → n → ℚ) (b : ι → ℚ) {R : ℝ}
    (hbdd : ∀ x ∈ ratPoly A b, ∀ j, |x j| ≤ R) (hne : (ratPoly A b).Nonempty) :
    ∃ m0 : ℕ, 0 < m0 ∧ ∀ c : n → ℝ, ∃ x ∈ ratPoly A b,
      (∀ z ∈ ratPoly A b, ∑ j, c j * x j ≤ ∑ j, c j * z j) ∧
        ∀ j, ∃ z : ℤ, (m0 : ℝ) * x j = z := by
  classical
  let G : Finset ι → Set (n → ℚ) := fun T => {q | (∀ i ∈ T, ∑ j, A i j * q j = b i) ∧
      ∀ y : n → ℝ, (∀ i ∈ T, rowDot A i y = 0) → y = 0}
  have hfin : (⋃ T, G T).Finite := by
    refine Set.finite_iUnion fun T => Set.Subsingleton.finite ?_
    rintro q1 ⟨h1, hk⟩ q2 ⟨h2, -⟩
    have h0 : (fun j => ((q1 j - q2 j : ℚ) : ℝ)) = 0 := hk _ fun i hi => by
      have e := congrArg (fun r : ℚ => (r : ℝ)) ((h1 i hi).trans (h2 i hi).symm)
      simp only [Rat.cast_sum, Rat.cast_mul] at e
      simp only [rowDot, Rat.cast_sub, mul_sub, sum_sub_distrib]
      linarith
    funext j
    have h3 := congrFun h0 j
    simp only [Pi.zero_apply, Rat.cast_eq_zero] at h3
    exact sub_eq_zero.1 h3
  let F := hfin.toFinset
  let m0 : ℕ := ∏ q ∈ F, ∏ j, (q j).den
  refine ⟨m0, Finset.prod_pos fun q _ => Finset.prod_pos fun j _ => (q j).den_pos, fun c => ?_⟩
  have hcl : IsClosed (ratPoly A b) := by
    have : ratPoly A b = ⋂ i, {x : n → ℝ | ∑ j, (A i j : ℝ) * x j ≤ b i} := by
      ext x; simp [ratPoly]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hcpt : IsCompact (ratPoly A b) := by
    refine (isCompact_univ_pi fun _ : n => isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
      hcl ?_
    intro x hx j _
    exact abs_le.1 (hbdd x hx j)
  obtain ⟨x0, hx0, hmin0⟩ := hcpt.exists_isMinOn hne (f := fun x => ∑ j, c j * x j)
    (by fun_prop)
  obtain ⟨x, hx, hmin, hk⟩ :=
    exists_min_trivial_ker A b hbdd c _ x0 hx0 (fun z hz => hmin0 hz) rfl
  obtain ⟨q, rfl, hq⟩ :=
    exists_rat_of_trivial_ker A b (tight A b x) (fun i hi => mem_tight.1 hi) hk
  have hqF : q ∈ F := hfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨_, hq, hk⟩)
  refine ⟨_, hx, hmin, fun j => ?_⟩
  obtain ⟨e, he⟩ : (q j).den ∣ m0 :=
    (Finset.dvd_prod_of_mem _ (mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun q : n → ℚ => ∏ j, (q j).den) hqF)
  refine ⟨(e : ℤ) * (q j).num, ?_⟩
  have h1 : ((q j).den : ℝ) * (q j : ℝ) = (q j).num := by
    exact_mod_cast congrArg (fun r : ℚ => (r : ℝ)) (Rat.den_mul_eq_num (q j))
  have h2 : ((q j).den : ℝ) * e * (q j : ℝ) = e * (((q j).den : ℝ) * (q j : ℝ)) := by ring
  rw [he]
  push_cast
  rw [h2, h1]

end Polytope

end AffineMemory
