module

public import Mathlib
public import Basic
public import Laplace
public import Compression

@[expose] public section

/-!
# The elementary bound, end to end (Theorem `th:elementary` of the paper)

We assemble Lemma `le:translated` (translated cut), Proposition `pr:elementary` and Lemma
`le:sum` into the elementary lower bound for ROABPs in the affine orbit of the determinant.

* `Sep.aeval`, `Sep.C_mul`: separated decompositions survive substitutions that respect the
  cut, also from a field `F` into polynomials over an extension `K` (Lemma `le:rank`(b), (c) in
  the form needed here).
* `CutRankLE U V r w` is the statement `R(U, V) ≤ w` of the paper, tested on all families of
  `r²` matrices of `U` and of `V` and all translations `Z`.
* `choose_le_of_cutRankLE` is Proposition `pr:elementary`: over an infinite field, if `U` and `V`
  have dimension greater than `(r - 1)(2d - r + 1)`, then `R(U, V) ≥ binom (2r) r`.  The passage
  from invertible to singular compressing matrices is done by a polynomial in the entries of a
  generic matrix `P`, nonzero at `P = XY`, multiplied by `det P`.
* `choose_le_width_detAff` combines it with the cut lemma and the choice of the cut (Lemma
  `le:translated`): every ROABP over any field `F` computing `det (Z₀ + Σ_s x_s L_s)`, with the
  `L_s` spanning all `d × d` matrices, has width at least `binom (2r) r` whenever
  `1 ≤ r ≤ d` and `(r - 1)(2d - r + 1) < ⌊d²/2⌋`.  The finite field case is reduced to the
  algebraic closure.
* `elementary_bound` is Theorem `th:elementary`: an ROABP on `d² + p` variables, in any order,
  computing `Det_d(ρ(Ax + b))` with `A` invertible has width at least `binom (2r) r` for
  `r = d - ⌊√⌈d²/2⌉⌋`.
-/

namespace DetOrbit

open MvPolynomial Matrix Module

/-! ### Transfer of separated decompositions -/

section Transfer

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {σ τ : Type*}

lemma C_mem_supported {S : Set τ} (a : K) : (C a : MvPolynomial τ K) ∈ supported K S :=
  (supported K S).algebraMap_mem a

lemma aeval_mem_supported {S : Set σ} {S' : Set τ} {f : σ → MvPolynomial τ K}
    (hf : ∀ s ∈ S, f s ∈ supported K S') {p : MvPolynomial σ F} (hp : p ∈ supported F S) :
    aeval f p ∈ supported K S' := by
  rw [supported_eq_range_rename] at hp
  obtain ⟨q, rfl⟩ := hp
  change MvPolynomial.aeval f (rename _ q) ∈ _
  rw [aeval_rename]
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact C_mem_supported _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hf _ i.2)

/-- **Substitution respecting the cut** (Lemma `le:rank`(b), with a change of field).  If `g`
over `F` is a sum of `w` products across `S | Sᶜ`, and the substitution `f` sends the variables
of `S` to polynomials over `K` in the variables of `S'` and the others to polynomials in the
variables outside `S'`, then `g ∘ f` is a sum of `w` products across `S' | S'ᶜ`. -/
lemma Sep.aeval {S : Set σ} {S' : Set τ} {g : MvPolynomial σ F} {w : ℕ} (h : Sep S g w)
    (f : σ → MvPolynomial τ K) (hf : ∀ s ∈ S, f s ∈ supported K S')
    (hf' : ∀ s ∉ S, f s ∈ supported K S'ᶜ) : Sep S' (MvPolynomial.aeval f g) w := by
  obtain ⟨l, m, hl, hm, rfl⟩ := h
  refine ⟨fun i => MvPolynomial.aeval f (l i), fun i => MvPolynomial.aeval f (m i),
    fun i => aeval_mem_supported hf (hl i), fun i => aeval_mem_supported hf' (hm i), ?_⟩
  simp [map_sum, map_mul]

lemma Sep.C_mul {S : Set τ} {g : MvPolynomial τ K} {w : ℕ} (h : Sep S g w) (a : K) :
    Sep S (C a * g) w := by
  obtain ⟨l, m, hl, hm, rfl⟩ := h
  refine ⟨fun i => C a * l i, m, fun i => mul_mem (C_mem_supported a) (hl i), hm, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

end Transfer

/-! ### Proposition `pr:elementary` -/

section Core

variable {K : Type*} [Field K] {d r : ℕ}

/-- `R(U, V) ≤ w`, tested on `r × r` families: for every translation `Z` and all families
`A_c ∈ U`, `B_c ∈ V` (`c ∈ [r]²`), `det (Z + Σ_c S_c A_c + Σ_c T_c B_c)` is a sum of at most `w`
products of a polynomial in the `S` variables and a polynomial in the `T` variables. -/
def CutRankLE (U V : Submodule K (Matrix (Fin d) (Fin d) K)) (r w : ℕ) : Prop :=
  ∀ (Z : Matrix (Fin d) (Fin d) K) (A B : Fin r × Fin r → Matrix (Fin d) (Fin d) K),
    (∀ c, A c ∈ U) → (∀ c, B c ∈ V) →
    Sep (Set.range (Sum.inl : _ → SVar r))
      (Z.map (C : K →+* MvPolynomial (SVar r) K) +
        ∑ c, (X (Sum.inl c) : MvPolynomial (SVar r) K) • (A c).map (C : K →+* MvPolynomial (SVar r) K) +
        ∑ c, (X (Sum.inr c) : MvPolynomial (SVar r) K) • (B c).map (C : K →+* MvPolynomial (SVar r) K)).det w

/-- The Kronecker delta on `[r]²`. -/
def dlt (K : Type*) [Field K] (c : Fin r × Fin r) : K := if c.1 = c.2 then 1 else 0

lemma sum_smul_single {R : Type*} [CommRing R] (f : Fin r × Fin r → R) :
    ∑ c, f c • Matrix.single c.1 c.2 (1 : R) = Matrix.of fun i j => f (i, j) := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
  · simp
  · intro c _ hc
    rw [Matrix.smul_apply, Matrix.single_apply, ite_eq_right, smul_zero]
    rintro ⟨h1, h2⟩
    exact hc (Prod.ext h1 h2)
  · simp

/-- **Proposition `pr:elementary`.**  Over an infinite field, if `U` and `V` both have dimension
greater than `(r - 1)(2d - r + 1)`, `1 ≤ r ≤ d`, and `R(U, V) ≤ w` (tested on `r × r` families),
then `binom (2r) r ≤ w`. -/
theorem choose_le_of_cutRankLE [Infinite K] (hr : 1 ≤ r) (hrd : r ≤ d)
    {U V : Submodule K (Matrix (Fin d) (Fin d) K)}
    (hU : (r - 1) * (2 * d - r + 1) < finrank K U) (hV : (r - 1) * (2 * d - r + 1) < finrank K V)
    {w : ℕ} (h : CutRankLE U V r w) : (2 * r).choose r ≤ w := by
  classical
  obtain ⟨Xc, Yc, hc⟩ := exists_compress hr hrd (fun i : Bool => cond i U V)
    (by intro i; cases i <;> assumption)
  have hcU : Compresses U Xc Yc := hc true
  have hcV : Compresses V Xc Yc := hc false
  choose A hAU hA using fun c : Fin r × Fin r => hcU (Matrix.single c.1 c.2 1)
  choose B hBV hB using fun c : Fin r × Fin r => hcV (Matrix.single c.1 c.2 1)
  -- notation
  let CK : K →+* MvPolynomial (SVar r) K := C
  -- `C' = Σ (S_c - δ_c) A_c + Σ T_c B_c`
  let Cm : Matrix (Fin d) (Fin d) (MvPolynomial (SVar r) K) :=
    ∑ c, ((X (Sum.inl c) : MvPolynomial (SVar r) K) - CK (dlt K c)) • (A c).map CK +
      ∑ c, (X (Sum.inr c) : MvPolynomial (SVar r) K) • (B c).map CK
  let lift : MvPolynomial (SVar r) K →+* MvPolynomial (SVar r) (MvPolynomial (Fin d × Fin d) K) :=
    MvPolynomial.map C
  let Pm : Matrix (Fin d) (Fin d) (MvPolynomial (SVar r) (MvPolynomial (Fin d × Fin d) K)) :=
    Matrix.of fun i j => C (X (i, j))
  let FF : MvPolynomial (SVar r) (MvPolynomial (Fin d × Fin d) K) := (1 + Pm * Cm.map lift).det
  let q : MvPolynomial (Fin d × Fin d) K :=
    (Matrix.of fun p q : PairIdx r => FF.coeff (rowMono p + colMono q)).det
  let ev : Matrix (Fin d) (Fin d) K → (MvPolynomial (Fin d × Fin d) K →+* K) :=
    fun P0 => eval fun ij => P0 ij.1 ij.2
  -- specializing the parameters
  have hspec : ∀ P0, MvPolynomial.map (ev P0) FF = (1 + P0.map CK * Cm).det := by
    intro P0
    rw [RingHom.map_det]
    congr 1
    rw [map_add, map_one, map_mul]
    congr 2
    · refine Matrix.ext fun i j => ?_
      simp [Pm, ev, CK]
    · refine Matrix.ext fun i j => ?_
      have h1 : (ev P0).comp (C : K →+* MvPolynomial (Fin d × Fin d) K) = RingHom.id K := by
        ext k; simp [ev]
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, lift, MvPolynomial.map_map, h1,
        MvPolynomial.map_id]
  have hq : ∀ P0, ev P0 q =
      (Matrix.of fun p q : PairIdx r =>
        ((1 + P0.map CK * Cm).det).coeff (rowMono p + colMono q)).det := by
    intro P0
    rw [RingHom.map_det, ← hspec]
    congr 1
  -- at `P = XY` the polynomial is `det (S + T)`
  have hXY : (1 + (Xc * Yc).map CK * Cm).det = (sumMat K r).det := by
    rw [Matrix.map_mul, Matrix.mul_assoc, det_one_add_mul_comm]
    congr 1
    have e1 : Yc.map CK * Cm * Xc.map CK =
        ∑ c : Fin r × Fin r, ((X (Sum.inl c) : MvPolynomial (SVar r) K) - CK (dlt K c)) •
            Matrix.single c.1 c.2 (1 : MvPolynomial (SVar r) K) +
          ∑ c : Fin r × Fin r, (X (Sum.inr c) : MvPolynomial (SVar r) K) •
            Matrix.single c.1 c.2 (1 : MvPolynomial (SVar r) K) := by
      simp only [Cm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Matrix.map_mul, ← Matrix.map_mul, hA c]
        refine Matrix.ext fun i j => ?_
        simp [Matrix.single_apply, CK]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Matrix.map_mul, ← Matrix.map_mul, hB c]
        refine Matrix.ext fun i j => ?_
        simp [Matrix.single_apply, CK]
    rw [e1, sum_smul_single, sum_smul_single]
    refine Matrix.ext fun i j => ?_
    simp only [sumMat, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, dlt, CK]
    split_ifs <;> simp
    ring
  have hq0 : q ≠ 0 := by
    intro h0
    have := hq (Xc * Yc)
    rw [h0, map_zero, hXY] at this
    exact det_testMatrix_ne_zero this.symm
  -- a generic invertible `P` keeps the test minor
  let Pdet : MvPolynomial (Fin d × Fin d) K :=
    (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin d × Fin d) K)).det
  have hPdet : Pdet ≠ 0 := by
    intro h0
    have h1 : ev 1 Pdet = 1 := by
      rw [RingHom.map_det]
      convert Matrix.det_one (n := Fin d) (R := K)
      ext i j
      simp [ev]
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨x, hx⟩ := exists_eval_ne_zero (mul_ne_zero hq0 hPdet)
  let P0 : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => x (i, j)
  have hevx : ev P0 = eval x := by
    have : (fun ij : Fin d × Fin d => P0 ij.1 ij.2) = x := funext fun _ => rfl
    simp only [ev, this]
  rw [map_mul, ← hevx] at hx
  have hqP : ev P0 q ≠ 0 := left_ne_zero_of_mul hx
  have hdetP : P0.det ≠ 0 := by
    have h2 := right_ne_zero_of_mul hx
    have h3 : ev P0 Pdet = P0.det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [ev, P0]
    rwa [h3] at h2
  -- the hypothesis at the translation `Z = P0⁻¹ - Σ δ_c A_c`
  have hmat : (P0⁻¹ - ∑ c, dlt K c • A c).map CK +
      ∑ c, (X (Sum.inl c) : MvPolynomial (SVar r) K) • (A c).map CK +
      ∑ c, (X (Sum.inr c) : MvPolynomial (SVar r) K) • (B c).map CK = P0⁻¹.map CK + Cm := by
    refine Matrix.ext fun i j => ?_
    simp only [Cm, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib,
      CK]
    ring
  have hsep : Sep (Set.range (Sum.inl : _ → SVar r)) (P0⁻¹.map CK + Cm).det w := by
    have := h (P0⁻¹ - ∑ c, dlt K c • A c) A B hAU hBV
    rw [← hmat]
    exact this
  have hfac : (1 + P0.map CK * Cm).det = CK P0.det * (P0⁻¹.map CK + Cm).det := by
    have h1 : P0.map CK * P0⁻¹.map CK = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetP)]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have h2 : CK P0.det = (P0.map CK).det := RingHom.map_det CK P0
    rw [h2, ← Matrix.det_mul, Matrix.mul_add (P0.map CK) (P0⁻¹.map CK) Cm, h1]
  have hsep' := hsep.C_mul P0.det
  rw [← hfac] at hsep'
  have key := hsep'.card_le_of_testMinor rowMono colMono rowMono_support colMono_support
    (by rw [← hq]; exact hqP)
  rwa [card_pairIdx] at key

end Core

/-! ### The cut of an ROABP (Lemma `le:translated`) -/

section Cut

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

/-- Choice of the cut: when the `v s` span `M` and are read in the order `e`, some prefix spans a
space of dimension exactly `T + 1`, for every `T < dim M`. -/
lemma exists_prefix_finrank [FiniteDimensional K M] {σ : Type*} {n : ℕ} (e : Fin n ≃ σ)
    (v : σ → M) (hv : Submodule.span K (Set.range v) = ⊤) (T : ℕ) (hT : T < finrank K M) :
    ∃ k, finrank K (Submodule.span K (v '' (e '' {i | i.val < k}))) = T + 1 := by
  classical
  let g : ℕ → ℕ := fun k => finrank K (Submodule.span K (v '' (e '' {i | i.val < k})))
  have hn : g n = finrank K M := by
    have : v '' (e '' {i : Fin n | i.val < n}) = Set.range v := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨s, -, rfl⟩; exact ⟨s, rfl⟩
      · rintro ⟨s, rfl⟩; exact ⟨s, ⟨e.symm s, (e.symm s).2, by simp⟩, rfl⟩
    show finrank K (Submodule.span K (v '' (e '' {i : Fin n | i.val < n}))) = _
    rw [this, hv, finrank_top]
  have h0 : g 0 = 0 := by
    have : v '' (e '' {i : Fin n | i.val < 0}) = ∅ := by simp
    show finrank K (Submodule.span K (v '' (e '' {i : Fin n | i.val < 0}))) = _
    rw [this, Submodule.span_empty, finrank_bot]
  have hstep : ∀ k, k < n → g (k + 1) ≤ g k + 1 := by
    intro k hk
    have hsub : v '' (e '' {i : Fin n | i.val < k + 1}) ⊆
        insert (v (e ⟨k, hk⟩)) (v '' (e '' {i : Fin n | i.val < k})) := by
      rintro y ⟨s, ⟨i, hi, rfl⟩, rfl⟩
      simp only [Set.mem_ofPred_eq] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
      · exact Set.mem_insert_of_mem _ ⟨e i, ⟨i, hi', rfl⟩, rfl⟩
      · have : i = ⟨k, hk⟩ := Fin.ext hi'
        rw [this]
        exact Set.mem_insert _ _
    have h1 := Submodule.finrank_mono (Submodule.span_mono (R := K) hsub)
    rw [Submodule.span_insert] at h1
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (K ∙ v (e ⟨k, hk⟩))
      (Submodule.span K (v '' (e '' {i : Fin n | i.val < k})))
    have h3 : finrank K (K ∙ v (e ⟨k, hk⟩)) ≤ 1 := by
      simpa using finrank_span_le_card (R := K) ({v (e ⟨k, hk⟩)} : Set M)
    show g (k + 1) ≤ g k + 1
    simp only [g]
    omega
  have hex : ∃ k, T < g k := ⟨n, by rw [hn]; exact hT⟩
  let k0 := Nat.find hex
  have hk0 : T < g k0 := Nat.find_spec hex
  have hk0n : k0 ≤ n := Nat.find_min' hex (by rw [hn]; exact hT)
  have hk0pos : k0 ≠ 0 := by
    intro h
    have := hk0
    rw [h, h0] at this
    omega
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0pos
  have hlt : ¬ T < g k' := Nat.find_min hex (by omega)
  have hle : g k0 ≤ g k' + 1 := by rw [hk']; exact hstep k' (by omega)
  exact ⟨k0, by simp only [g] at hk0 hle hlt ⊢; omega⟩

end Cut

section Assembly

variable {F : Type*} [Field F] {d : ℕ} {σ : Type*}

omit [Field F] in
lemma entry_aux {K : Type*} [Field K] [Fintype σ] {r : ℕ} (a y0 : σ → K)
    (α β : Fin r × Fin r → σ → K) (z0 : K) :
    (C z0 : MvPolynomial (SVar r) K) + ∑ s, C (a s) * (C (y0 s) +
      ∑ c, C (α c s) * X (Sum.inl c) + ∑ c, C (β c s) * X (Sum.inr c)) =
    C (z0 + ∑ s, y0 s * a s) + ∑ c, X (Sum.inl c) * C (∑ s, α c s * a s) +
      ∑ c, X (Sum.inr c) * C (∑ s, β c s * a s) := by
  have h1 : ∑ c, (X (Sum.inl c) : MvPolynomial (SVar r) K) * C (∑ s, α c s * a s) =
      ∑ s, C (a s) * ∑ c, C (α c s) * X (Sum.inl c) := by
    simp only [map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∑ c, (X (Sum.inr c) : MvPolynomial (SVar r) K) * C (∑ s, β c s * a s) =
      ∑ s, C (a s) * ∑ c, C (β c s) * X (Sum.inr c) := by
    simp only [map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => by ring
  have h3 : (C (∑ s, y0 s * a s) : MvPolynomial (SVar r) K) = ∑ s, C (a s) * C (y0 s) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, mul_comm]
  rw [map_add, h1, h2, h3]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- `det (Z₀ + Σ_s x_s L_s)` as a polynomial over `F` in the variables `σ`. -/
noncomputable def detAff [Fintype σ] (Z0 : Matrix (Fin d) (Fin d) F)
    (L : σ → Matrix (Fin d) (Fin d) F) : MvPolynomial σ F :=
  (Matrix.of fun i j => C (Z0 i j) + ∑ s, C (L s i j) * X s).det

/-- **Lemma `le:translated` with Proposition `pr:elementary`.**  Over any field `F`, if an ROABP
of width `w` on the variables `σ`, in any order, computes `det (Z₀ + Σ_s x_s L_s)` where the
matrices `L_s` span all `d × d` matrices, and `1 ≤ r ≤ d` with
`2 (r - 1)(2d - r + 1) + 2 ≤ d²` (that is, `(r - 1)(2d - r + 1) < ⌊d²/2⌋`), then
`binom (2r) r ≤ w`. -/
theorem choose_le_width_detAff [Fintype σ] [DecidableEq σ] {n w r : ℕ} (H : Roabp F σ n w)
    (Z0 : Matrix (Fin d) (Fin d) F) (L : σ → Matrix (Fin d) (Fin d) F)
    (hL : Submodule.span F (Set.range L) = ⊤) (hH : H.eval = detAff Z0 L)
    (hr : 1 ≤ r) (hrd : r ≤ d) (hT : 2 * ((r - 1) * (2 * d - r + 1)) + 2 ≤ d * d) :
    (2 * r).choose r ≤ w := by
  classical
  let K := AlgebraicClosure F
  let φ : F →+* K := algebraMap F K
  let LK : σ → Matrix (Fin d) (Fin d) K := fun s => (L s).map φ
  set T := (r - 1) * (2 * d - r + 1) with hTdef
  have hfin : finrank K (Matrix (Fin d) (Fin d) K) = d * d := by simp [Module.finrank_matrix]
  -- the `L_s` still span over `K`
  have hLK : Submodule.span K (Set.range LK) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun Mx => ?_
    rw [Matrix.matrix_eq_sum_single Mx]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    have h1 : Matrix.single i j (1 : F) ∈ Submodule.span F (Set.range L) := by
      rw [hL]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h1
    have hc' : ∑ s, φ (c s) • LK s = Matrix.single i j 1 := by
      ext a b
      have := congrArg (fun N => φ (N a b)) hc
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at this
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, LK, Matrix.map_apply, this]
      simp only [Matrix.single_apply]
      split_ifs <;> simp
    have h2 : Matrix.single i j (Mx i j) = Mx i j • ∑ s, φ (c s) • LK s := by
      rw [hc', Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))
  -- choice of the cut
  obtain ⟨k, hk⟩ := exists_prefix_finrank H.order LK hLK T (by rw [hfin]; omega)
  set Pre := H.order '' {i | i.val < k} with hPre
  set U := Submodule.span K (LK '' Pre)
  set V := Submodule.span K (LK '' Preᶜ)
  have hUV : U ⊔ V = ⊤ := by
    rw [← Submodule.span_union, ← Set.image_union, Set.union_compl_self, Set.image_univ, hLK]
  have hVdim : T < finrank K V := by
    have := Submodule.finrank_add_le_finrank_add_finrank U V
    rw [hUV, finrank_top, hfin, hk] at this
    omega
  refine choose_le_of_cutRankLE hr hrd (by rw [hk]; omega) hVdim ?_
  -- the cut gives `R(U, V) ≤ w`
  intro Z A B hA hB
  choose α hα hαA using fun c => (Finsupp.mem_span_image_iff_linearCombination K).mp (hA c)
  choose β hβ hβB using fun c => (Finsupp.mem_span_image_iff_linearCombination K).mp (hB c)
  obtain ⟨y0, hy0⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (show Z - Z0.map φ ∈ Submodule.span K (Set.range LK) by rw [hLK]; trivial)
  have hαz : ∀ c s, s ∉ Pre → α c s = 0 := fun c s hs =>
    Finsupp.notMem_support_iff.mp fun h => hs (hα c h)
  have hβz : ∀ c s, s ∈ Pre → β c s = 0 := fun c s hs =>
    Finsupp.notMem_support_iff.mp fun h => hβ c h hs
  let α' : Fin r × Fin r → σ → K := fun c s => α c s
  let β' : Fin r × Fin r → σ → K := fun c s => β c s
  let f : σ → MvPolynomial (SVar r) K := fun s =>
    C (y0 s) + ∑ c, C (α' c s) * X (Sum.inl c) + ∑ c, C (β' c s) * X (Sum.inr c)
  have hcut : Sep Pre (detAff Z0 L) w := by
    have := H.sep_cut k
    rwa [hH] at this
  have hsep := hcut.aeval f (S' := Set.range (Sum.inl : _ → SVar r)) ?_ ?_
  · have heq : MvPolynomial.aeval f (detAff Z0 L) =
        (Z.map (C : K →+* MvPolynomial (SVar r) K) +
          ∑ c, (X (Sum.inl c) : MvPolynomial (SVar r) K) • (A c).map (C : K →+* MvPolynomial (SVar r) K) +
          ∑ c, (X (Sum.inr c) : MvPolynomial (SVar r) K) • (B c).map (C : K →+* MvPolynomial (SVar r) K)).det := by
      simp only [detAff]
      rw [AlgHom.map_det]
      congr 1
      refine Matrix.ext fun i j => ?_
      have hZ : Z i j = φ (Z0 i j) + ∑ s, y0 s * φ (L s i j) := by
        have := congrArg (fun N => N i j) hy0
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
          Matrix.map_apply, LK] at this
        linear_combination -this
      have hAij : ∀ c, A c i j = ∑ s, α c s * φ (L s i j) := by
        intro c
        rw [← hαA c, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
        simp [Matrix.sum_apply, LK]
      have hBij : ∀ c, B c i j = ∑ s, β c s * φ (L s i j) := by
        intro c
        rw [← hβB c, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
        simp [Matrix.sum_apply, LK]
      have lhs : (MvPolynomial.aeval f).mapMatrix
          (Matrix.of fun i j => C (Z0 i j) + ∑ s, C (L s i j) * X s) i j =
          C (φ (Z0 i j)) + ∑ s, C (φ (L s i j)) * f s := by
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_sum,
          map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_apply]
        rfl
      have rhs : (Z.map (C : K →+* MvPolynomial (SVar r) K) +
          ∑ c, (X (Sum.inl c) : MvPolynomial (SVar r) K) • (A c).map (C : K →+* MvPolynomial (SVar r) K) +
          ∑ c, (X (Sum.inr c) : MvPolynomial (SVar r) K) • (B c).map (C : K →+* MvPolynomial (SVar r) K)) i j =
          C (Z i j) + ∑ c, X (Sum.inl c) * C (A c i j) + ∑ c, X (Sum.inr c) * C (B c i j) := by
        simp only [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]
      rw [lhs, rhs]
      simp only [hZ, hAij, hBij]
      exact entry_aux (fun s => φ (L s i j)) y0 α' β' (φ (Z0 i j))
    rw [heq] at hsep
    exact hsep
  · intro s hs
    refine add_mem (add_mem (C_mem_supported _) (Subalgebra.sum_mem _ fun c _ =>
      mul_mem (C_mem_supported _) (X_mem_supported.mpr (Set.mem_range_self c))))
      (Subalgebra.sum_mem _ ?_)
    intro c _
    rw [show β' c s = 0 from hβz c s hs, map_zero, zero_mul]
    exact zero_mem _
  · intro s hs
    refine add_mem (add_mem (C_mem_supported _) (Subalgebra.sum_mem _ ?_))
      (Subalgebra.sum_mem _ fun c _ => mul_mem (C_mem_supported _)
        (X_mem_supported.mpr (by rintro ⟨c', hc'⟩; exact Sum.inl_ne_inr hc')))
    intro c _
    rw [show α' c s = 0 from hαz c s hs, map_zero, zero_mul]
    exact zero_mem _

/-- `Det_d`, the determinant of the `d × d` matrix of the variables `x_{ij}`. -/
noncomputable def detPoly (F : Type*) [Field F] (d : ℕ) : MvPolynomial (Fin d × Fin d) F :=
  (Matrix.of fun i j => X (i, j)).det

/-- The arithmetic of the choice of `r`. -/
lemma elementary_r_spec {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ d - Nat.sqrt ((d * d + 1) / 2) ∧ d - Nat.sqrt ((d * d + 1) / 2) ≤ d ∧
      2 * ((d - Nat.sqrt ((d * d + 1) / 2) - 1) *
        (2 * d - (d - Nat.sqrt ((d * d + 1) / 2)) + 1)) + 2 ≤ d * d := by
  set c := (d * d + 1) / 2 with hc
  set s := Nat.sqrt c with hs
  have h1 : s * s ≤ c := Nat.sqrt_le c
  have h2 : c < (s + 1) * (s + 1) := Nat.lt_succ_sqrt c
  have hdd : 4 ≤ d * d := by nlinarith
  have h3 : c < d * d := by omega
  have h4 : d * d ≤ 2 * c := by omega
  have hsd : s < d := by
    by_contra hcon
    push Not at hcon
    have : d * d ≤ s * s := Nat.mul_le_mul hcon hcon
    omega
  clear_value s c
  obtain ⟨e, he⟩ : ∃ e, d = s + 1 + e := ⟨d - s - 1, by omega⟩
  rw [he] at h4 ⊢
  have e1 : s + 1 + e - s = 1 + e := by omega
  rw [e1]
  refine ⟨by omega, by omega, ?_⟩
  have e2 : 1 + e - 1 = e := by omega
  have e3 : 2 * (s + 1 + e) - (1 + e) + 1 = 2 * s + 2 + e := by omega
  rw [e2, e3]
  nlinarith

/-- **Theorem `th:elementary`.**  Let `F` be any field, `d ≥ 2`, `p ≥ 0`.  If an ROABP `H` over
`F` on the `d² + p` variables `(Fin d × Fin d) ⊕ Fin p`, reading them in any order, computes
`Det_d(ρ(Ax + b))`, where `A` is an invertible matrix, `b` a vector, and `ρ` keeps the first
`d²` coordinates (the entry `x_{ij}` of `Det_d` is replaced by the coordinate `Sum.inl (i, j)` of
`Ax + b`), then its width is at least `binom (2r) r` with `r = d - ⌊√⌈d²/2⌉⌋`. -/
theorem elementary_bound {d p n w : ℕ} (hd : 2 ≤ d)
    (H : Roabp F ((Fin d × Fin d) ⊕ Fin p) n w)
    (A : Matrix ((Fin d × Fin d) ⊕ Fin p) ((Fin d × Fin d) ⊕ Fin p) F) (hA : IsUnit A)
    (b : (Fin d × Fin d) ⊕ Fin p → F)
    (hH : H.eval = MvPolynomial.aeval
      (fun ij => ∑ s, C (A (Sum.inl ij) s) * X s + C (b (Sum.inl ij))) (detPoly F d)) :
    (2 * (d - Nat.sqrt ((d * d + 1) / 2))).choose (d - Nat.sqrt ((d * d + 1) / 2)) ≤ w := by
  classical
  obtain ⟨hr1, hrd, hT⟩ := elementary_r_spec hd
  let L : (Fin d × Fin d) ⊕ Fin p → Matrix (Fin d) (Fin d) F := fun s =>
    Matrix.of fun i j => A (Sum.inl (i, j)) s
  let Z0 : Matrix (Fin d) (Fin d) F := Matrix.of fun i j => b (Sum.inl (i, j))
  refine choose_le_width_detAff H Z0 L ?_ ?_ hr1 hrd hT
  · refine Submodule.eq_top_iff'.mpr fun Mx => ?_
    let v : (Fin d × Fin d) ⊕ Fin p → F := Sum.elim (fun ij => Mx ij.1 ij.2) 0
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨A⁻¹ *ᵥ v, ?_⟩
    ext i j
    have := congrFun (show A *ᵥ (A⁻¹ *ᵥ v) = v by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]) (Sum.inl (i, j))
    simp only [Matrix.mulVec, dotProduct, v, Sum.elim_inl] at this
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, L, Matrix.of_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  · rw [hH, detPoly, AlgHom.map_det, detAff]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X, L, Z0]
    rw [add_comm]

end Assembly

end DetOrbit
