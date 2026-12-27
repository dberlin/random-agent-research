module

public import FitWalk
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# The elementary normalization of Theorem 8

The paper's "elementary normalization": vectors with at least `q` members outside
every linear hyperplane admit positive weights whose leverages are all at most
`2t/q`. Start with unit weights and halve any weight whose leverage is too large.
Each halving multiplies the determinant of the weighted second moment by less than
`1 - t/q` (matrix determinant lemma), while choosing a basis among the indices that
were halved at most `a/q` times bounds it below by `c 2^{-ta/q}`. These bounds are
incompatible, so the process stops. A whitening map then gives the normalized vectors.

We prove `ImplicitRecovery.WalkNormalization` for every family of vectors, with
exactly the constants used in `FitWalk.lean` (`ρ = 1/(8t)`, scaled by `4t`).
-/


namespace ThresholdCounting.Recover
open Finset Matrix Module Submodule ThresholdCounting.ImplicitRecovery

noncomputable section

variable {V τ : Type*} [Fintype V] [Fintype τ] [DecidableEq τ]

/-- The weighted second-moment matrix `∑ w_v y_v y_vᵀ`. -/
def moment (Y : V → τ → ℝ) (w : V → ℝ) : Matrix τ τ ℝ :=
  ∑ v, w v • vecMulVec (Y v) (Y v)

omit [Fintype τ] [DecidableEq τ] in
theorem moment_apply (Y : V → τ → ℝ) (w : V → ℝ) (i j : τ) :
    moment Y w i j = ∑ v, w v * (Y v i * Y v j) := by
  simp [moment, Matrix.sum_apply, vecMulVec_apply]

omit [DecidableEq τ] in
theorem quad_rankOne (a x : τ → ℝ) : x ⬝ᵥ (vecMulVec a a *ᵥ x) = (a ⬝ᵥ x) ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec_apply, sq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq τ] in
theorem moment_quad (Y : V → τ → ℝ) (w : V → ℝ) (x : τ → ℝ) :
    x ⬝ᵥ (moment Y w *ᵥ x) = ∑ v, w v * (Y v ⬝ᵥ x) ^ 2 := by
  simp only [moment, Matrix.sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    quad_rankOne, smul_eq_mul]

omit [Fintype τ] [DecidableEq τ] in
theorem moment_isHermitian (Y : V → τ → ℝ) (w : V → ℝ) : (moment Y w).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  simp only [moment_apply, star_trivial]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [DecidableEq τ] in
/-- Positive definiteness from nonnegative weights and spanning on the positive part. -/
theorem moment_posDef (Y : V → τ → ℝ) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hspan : ∀ x : τ → ℝ, x ≠ 0 → ∃ v, 0 < w v ∧ Y v ⬝ᵥ x ≠ 0) : (moment Y w).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (moment_isHermitian Y w) fun x hx => ?_
  rw [star_trivial, moment_quad]
  obtain ⟨v, hv, hx⟩ := hspan x hx
  exact Finset.sum_pos' (fun u _ => mul_nonneg (hw u) (sq_nonneg _))
    ⟨v, mem_univ _, mul_pos hv (by positivity)⟩

/-- The matrix determinant lemma for a symmetric rank-one update. -/
theorem det_add_rankOne (A : Matrix τ τ ℝ) (hA : IsUnit A.det) (a : τ → ℝ) (c : ℝ) :
    (A + c • vecMulVec a a).det = A.det * (1 + c * (a ⬝ᵥ (A⁻¹ *ᵥ a))) := by
  have h : c • vecMulVec a a = replicateCol Unit (c • a) * replicateRow Unit a := by
    rw [← vecMulVec_eq Unit]
    ext i j
    simp [vecMulVec_apply, mul_assoc]
  rw [h, det_add_replicateCol_mul_replicateRow (ι := Unit) hA, det_unique (n := Unit)]
  congr 1
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateRow_apply,
    replicateCol_apply]
  congr 1
  simp only [dotProduct, mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype V] in
/-- Adding positive semidefinite rank-one terms keeps positive definiteness and
does not decrease the determinant. -/
theorem det_le_det_add_sum (A : Matrix τ τ ℝ) (hA : A.PosDef) (Y : V → τ → ℝ) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (s : Finset V) :
    (A + ∑ v ∈ s, w v • vecMulVec (Y v) (Y v)).PosDef ∧
      A.det ≤ (A + ∑ v ∈ s, w v • vecMulVec (Y v) (Y v)).det := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA
  | insert v s hv ih =>
    obtain ⟨hpd, hle⟩ := ih
    set B := A + ∑ u ∈ s, w u • vecMulVec (Y u) (Y u)
    have hB : A + ∑ u ∈ insert v s, w u • vecMulVec (Y u) (Y u) = B + w v • vecMulVec (Y v) (Y v) := by
      rw [Finset.sum_insert hv]; simp only [B]; abel
    rw [hB]
    have hpsd : (w v • vecMulVec (Y v) (Y v)).PosSemidef := by
      have := posSemidef_vecMulVec_self_star (Y v)
      simp only [star_trivial] at this
      exact this.smul (hw v)
    refine ⟨hpd.add_posSemidef hpsd, ?_⟩
    rw [det_add_rankOne B (isUnit_iff_ne_zero.mpr hpd.det_pos.ne') (Y v) (w v)]
    have hq : 0 ≤ Y v ⬝ᵥ (B⁻¹ *ᵥ Y v) := by
      have := hpd.inv.posSemidef.dotProduct_mulVec_nonneg (Y v)
      simpa only [star_trivial] using this
    have hd := hpd.det_pos
    nlinarith [mul_nonneg (hw v) hq]

/-- Square matrix of the vectors at the chosen indices, one row per coordinate. -/
def basisMatrix (Y : V → τ → ℝ) (b : τ → V) : Matrix τ τ ℝ := Matrix.of fun i k => Y (b i) k

/-- The lower bound by one basis: all other terms only increase the determinant. -/
theorem det_moment_ge (Y : V → τ → ℝ) (w : V → ℝ) (hw : ∀ v, 0 < w v) (b : τ → V)
    (hb : (basisMatrix Y b).det ≠ 0) :
    (basisMatrix Y b).det ^ 2 * ∏ i, w (b i) ≤ (moment Y w).det := by
  classical
  set N := basisMatrix Y b
  have hinj : Function.Injective b := by
    intro i j hij
    by_contra hne
    exact hb (det_zero_of_row_eq hne (by funext k; simp [N, basisMatrix, hij]))
  set B : Matrix τ τ ℝ := ∑ i, w (b i) • vecMulVec (Y (b i)) (Y (b i))
  have hBN : B = Nᵀ * diagonal (fun i => w (b i)) * N := by
    ext k l
    simp [B, N, basisMatrix, Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hdetB : B.det = N.det ^ 2 * ∏ i, w (b i) := by
    rw [hBN, det_mul, det_mul, det_transpose, det_diagonal]; ring
  have hBpd : B.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · refine IsHermitian.ext fun k l => ?_
      simp only [B, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, star_trivial, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · have hNx : N *ᵥ x ≠ 0 := fun h => hx (mulVec_injective_iff_isUnit.mpr
        ((isUnit_iff_isUnit_det N).mpr (isUnit_iff_ne_zero.mpr hb)) (h.trans (mulVec_zero N).symm))
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hNx
      rw [star_trivial]
      simp only [B, Matrix.sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, quad_rankOne,
        smul_eq_mul]
      refine Finset.sum_pos' (fun j _ => mul_nonneg (hw _).le (sq_nonneg _)) ⟨i, mem_univ _, ?_⟩
      exact mul_pos (hw _) (sq_pos_of_ne_zero (by simpa [N, basisMatrix, mulVec, dotProduct] using hi))
  have hsplit : moment Y w = B + ∑ v ∈ (univ.image b)ᶜ, w v • vecMulVec (Y v) (Y v) := by
    rw [moment, ← Finset.sum_add_sum_compl (univ.image b), Finset.sum_image fun i _ j _ h => hinj h]
  rw [hsplit, ← hdetB]
  exact (det_le_det_add_sum B hBpd Y w (fun v => (hw v).le) _).2

omit [Fintype V] in
/-- Indices that leave no hyperplane without a nonzero inner product contain a basis. -/
theorem exists_basis_in (Y : V → τ → ℝ) (G : Finset V)
    (hG : ∀ x : τ → ℝ, x ≠ 0 → ∃ v ∈ G, Y v ⬝ᵥ x ≠ 0) :
    ∃ b : τ → V, (∀ i, b i ∈ G) ∧ (basisMatrix Y b).det ≠ 0 := by
  classical
  let F : G → τ → ℝ := fun g => Y g.val
  have htop : span ℝ (Set.range F) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hmap⟩ := exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    let x : τ → ℝ := fun k => f (Pi.single k 1)
    have hfx (y : τ → ℝ) : f y = y ⬝ᵥ x := by
      conv_lhs => rw [← (Pi.basisFun ℝ τ).sum_repr y]
      simp [x, dotProduct, map_sum, map_smul]
    have hx : x ≠ 0 := by
      intro h0
      apply hf
      apply LinearMap.ext
      intro y
      rw [hfx, h0, dotProduct_zero]
      rfl
    obtain ⟨v, hv, hne'⟩ := hG x hx
    apply hne'
    rw [← hfx]
    have hmem : f (Y v) ∈ (span ℝ (Set.range F)).map f :=
      mem_map_of_mem (subset_span ⟨⟨v, hv⟩, rfl⟩)
    rw [hmap] at hmem
    exact (mem_bot ℝ).mp hmem
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ F
  have : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = Fintype.card τ := by
    rw [← finrank_span_eq_card hli, hsp, htop, finrank_top, finrank_pi]
  let σ : τ ≃ κ := Fintype.equivOfCardEq hcard.symm
  refine ⟨fun i => (a (σ i)).val, fun i => (a (σ i)).property, ?_⟩
  have hrows : LinearIndependent ℝ (basisMatrix Y (fun i => (a (σ i)).val)).row := by
    exact hli.comp σ σ.injective
  exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hrows)))

/-- A finite family has a positive lower bound on its nonzero squares. -/
theorem exists_sq_lower {β : Type*} [Finite β] (g : β → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ b, g b ≠ 0 → c ≤ g b ^ 2 := by
  classical
  have := Fintype.ofFinite β
  by_cases h : ∃ b, g b ≠ 0
  · obtain ⟨b₀, hb₀⟩ := h
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (univ.filter fun b => g b ≠ 0) (fun b => g b ^ 2)
      ⟨b₀, mem_filter.mpr ⟨mem_univ _, hb₀⟩⟩
    exact ⟨g b ^ 2, by have := (mem_filter.mp hb).2; positivity,
      fun b' hb' => hmin b' (mem_filter.mpr ⟨mem_univ _, hb'⟩)⟩
  · push Not at h
    exact ⟨1, one_pos, fun b hb => absurd (h b) hb⟩

section Halving
variable [DecidableEq V] (Y : V → τ → ℝ)

/-- Weights after `k v` halvings. -/
def halvedWeight (k : V → ℕ) (v : V) : ℝ := (1 / 2 : ℝ) ^ k v

/-- The leverage `w_v y_vᵀ S⁻¹ y_v` of one index. -/
def leverage (w : V → ℝ) (v : V) : ℝ := w v * (Y v ⬝ᵥ ((moment Y w)⁻¹ *ᵥ Y v))

omit [Fintype V] in
theorem halvedWeight_succ (k : V → ℕ) (v : V) :
    halvedWeight (k + Pi.single v 1) = halvedWeight k + Pi.single v (-(halvedWeight k v / 2)) := by
  funext u
  by_cases h : u = v
  · subst h; simp [halvedWeight, pow_succ]; ring
  · simp [halvedWeight, h]

omit [Fintype τ] [DecidableEq τ] in
theorem moment_add_single (w : V → ℝ) (v : V) (c : ℝ) :
    moment Y (w + Pi.single v c) = moment Y w + c • vecMulVec (Y v) (Y v) := by
  simp only [moment, Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul,
    zero_smul, Finset.sum_ite_eq', mem_univ, ite_true]

theorem det_halve (k : V → ℕ) (v : V) (hA : IsUnit (moment Y (halvedWeight k)).det) :
    (moment Y (halvedWeight (k + Pi.single v 1))).det =
      (moment Y (halvedWeight k)).det * (1 - leverage Y (halvedWeight k) v / 2) := by
  rw [halvedWeight_succ, moment_add_single, det_add_rankOne _ hA]
  simp only [leverage]
  ring

/-- **Termination of the halving loop.** If at least `q ≥ 1` of the vectors lie outside
every linear hyperplane, some positive weights have all leverages at most `2t/q`. -/
theorem exists_leverage_le {q : ℕ} (hq : 0 < q) (ht : 0 < Fintype.card τ)
    (hY : ∀ x : τ → ℝ, x ≠ 0 → q ≤ (univ.filter fun v => Y v ⬝ᵥ x ≠ 0).card) :
    ∃ w : V → ℝ, (∀ v, 0 < w v) ∧ (moment Y w).PosDef ∧
      ∀ v, leverage Y w v ≤ 2 * Fintype.card τ / q := by
  classical
  set t := Fintype.card τ
  have hspan (x : τ → ℝ) (hx : x ≠ 0) : ∃ v, Y v ⬝ᵥ x ≠ 0 := by
    obtain ⟨v, hv⟩ := card_pos.mp (hq.trans_le (hY x hx))
    exact ⟨v, (mem_filter.mp hv).2⟩
  have hw (k : V → ℕ) (v : V) : 0 < halvedWeight k v := by unfold halvedWeight; positivity
  have hpd (k : V → ℕ) : (moment Y (halvedWeight k)).PosDef :=
    moment_posDef Y _ (fun v => (hw k v).le) fun x hx => (hspan x hx).imp fun v hv => ⟨hw k v, hv⟩
  have hdet (k : V → ℕ) := (hpd k).det_pos
  by_contra hne
  push Not at hne
  have hviol (k : V → ℕ) : ∃ v, 2 * (t : ℝ) / q < leverage Y (halvedWeight k) v :=
    hne _ (hw k) (hpd k)
  let next (k : V → ℕ) : V → ℕ := k + Pi.single (hviol k).choose 1
  let seq (a : ℕ) : V → ℕ := next^[a] 0
  have hseq (a : ℕ) : seq (a + 1) = next (seq a) := Function.iterate_succ_apply' _ _ _
  -- the determinant decreases geometrically
  have hstep (k : V → ℕ) : (moment Y (halvedWeight (next k))).det <
      (moment Y (halvedWeight k)).det * (1 - t / q) := by
    have h := det_halve Y k (hviol k).choose (isUnit_iff_ne_zero.mpr (hdet k).ne')
    have hl := (hviol k).choose_spec
    change (moment Y (halvedWeight (next k))).det = _ at h
    rw [h]
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have : 1 - leverage Y (halvedWeight k) (hviol k).choose / 2 < 1 - t / q := by
      rw [div_lt_iff₀ hq'] at hl
      rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hq' two_pos]
      linarith
    exact mul_lt_mul_of_pos_left this (hdet k)
  have hρ : 0 < 1 - (t : ℝ) / q := by
    have h := hstep 0
    have h0 := hdet (next 0)
    by_contra hneg
    push Not at hneg
    nlinarith [hdet 0]
  set ρ := 1 - (t : ℝ) / q
  set D₀ := (moment Y (halvedWeight (0 : V → ℕ))).det
  have hupper (a : ℕ) : (moment Y (halvedWeight (seq a))).det ≤ D₀ * ρ ^ a := by
    induction a with
    | zero => simp [seq, D₀]
    | succ a ih =>
      rw [hseq, pow_succ, ← mul_assoc]
      exact (hstep (seq a)).le.trans (mul_le_mul_of_nonneg_right ih hρ.le)
  have hsum (a : ℕ) : ∑ v, seq a v = a := by
    induction a with
    | zero => simp [seq]
    | succ a ih =>
      rw [hseq]
      simp only [next, Pi.add_apply, Finset.sum_add_distrib, ih, Finset.sum_pi_single',
        mem_univ, ite_true]
  -- the lower bound through a basis of rarely halved indices
  obtain ⟨c, hc, hcmin⟩ := exists_sq_lower fun b : τ → V => (basisMatrix Y b).det
  have hlower (a : ℕ) : c * (1 / 2 : ℝ) ^ (t * a / q) ≤ (moment Y (halvedWeight (seq a))).det := by
    let G := univ.filter fun v => q * seq a v ≤ a
    have hGc : (univ.filter fun v => v ∉ G).card < q := by
      by_contra hge
      push Not at hge
      have h1 : q * (a + 1) ≤ q * ∑ v, seq a v := by
        calc q * (a + 1) ≤ (univ.filter fun v => v ∉ G).card * (a + 1) :=
              Nat.mul_le_mul_right _ hge
          _ = ∑ v ∈ univ.filter (fun v => v ∉ G), (a + 1) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ univ.filter (fun v => v ∉ G), q * seq a v := by
              refine sum_le_sum fun v hv => ?_
              have := (mem_filter.mp hv).2
              simp only [G, mem_filter, mem_univ, true_and, not_le] at this
              omega
          _ ≤ ∑ v, q * seq a v := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
          _ = q * ∑ v, seq a v := by rw [mul_sum]
      rw [hsum] at h1
      nlinarith
    have hGspan (x : τ → ℝ) (hx : x ≠ 0) : ∃ v ∈ G, Y v ⬝ᵥ x ≠ 0 := by
      by_contra hn
      push Not at hn
      have hsub : (univ.filter fun v => Y v ⬝ᵥ x ≠ 0) ⊆ univ.filter fun v => v ∉ G := by
        intro v hv
        refine mem_filter.mpr ⟨mem_univ _, fun hvG => (mem_filter.mp hv).2 (hn v hvG)⟩
      exact absurd ((hY x hx).trans (card_le_card hsub)) (not_le.mpr hGc)
    obtain ⟨b, hbG, hb⟩ := exists_basis_in Y G hGspan
    have hge := det_moment_ge Y (halvedWeight (seq a)) (hw _) b hb
    have hS : q * ∑ i, seq a (b i) ≤ t * a := by
      rw [mul_sum]
      calc ∑ i, q * seq a (b i) ≤ ∑ _i : τ, a :=
            sum_le_sum fun i _ => (mem_filter.mp (hbG i)).2
        _ = t * a := by rw [sum_const, card_univ, smul_eq_mul]
    have hprod : (1 / 2 : ℝ) ^ (t * a / q) ≤ ∏ i, halvedWeight (seq a) (b i) := by
      rw [show ∏ i, halvedWeight (seq a) (b i) = (1 / 2 : ℝ) ^ ∑ i, seq a (b i) by
        simp [halvedWeight, Finset.prod_pow_eq_pow_sum]]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hS))
    calc c * (1 / 2 : ℝ) ^ (t * a / q) ≤ (basisMatrix Y b).det ^ 2 * ∏ i, halvedWeight (seq a) (b i) :=
          mul_le_mul (hcmin b hb) hprod (by positivity) (by positivity)
      _ ≤ _ := hge
  -- incompatibility
  have hβ : ρ ^ q * 2 ^ t < 1 := by
    have h1 : ρ ≤ Real.exp (-(t / q)) := by
      have := Real.add_one_le_exp (-(t / q : ℝ)); simp only [ρ]; linarith
    have h2 : ρ ^ q ≤ Real.exp (-1) ^ t := by
      calc ρ ^ q ≤ Real.exp (-(t / q)) ^ q := pow_le_pow_left₀ hρ.le h1 q
        _ = Real.exp (-1) ^ t := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1
          field_simp
    have h3 : 2 * Real.exp (-1) < 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
      rw [Real.exp_neg]
      rw [mul_inv_lt_iff₀ (Real.exp_pos 1)]
      linarith
    calc ρ ^ q * 2 ^ t ≤ Real.exp (-1) ^ t * 2 ^ t :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 * Real.exp (-1)) ^ t := by rw [mul_pow, mul_comm]
      _ < 1 := pow_lt_one₀ (by positivity) h3 (Nat.pos_iff_ne_zero.mp ht)
  have hD₀ : 0 < D₀ := hdet 0
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (div_pos hc hD₀) hβ
  have hlo := hlower (q * a)
  have hup := hupper (q * a)
  rw [show t * (q * a) / q = t * a by
    rw [mul_left_comm, Nat.mul_div_cancel_left _ hq]] at hlo
  have key : c ≤ D₀ * (ρ ^ q * 2 ^ t) ^ a := by
    have e1 : (1 / 2 : ℝ) ^ (t * a) * 2 ^ (t * a) = 1 := by
      rw [← mul_pow]; norm_num
    calc c = c * (1 / 2 : ℝ) ^ (t * a) * 2 ^ (t * a) := by rw [mul_assoc, e1, mul_one]
      _ ≤ D₀ * ρ ^ (q * a) * 2 ^ (t * a) :=
          mul_le_mul_of_nonneg_right (hlo.trans hup) (by positivity)
      _ = D₀ * (ρ ^ q * 2 ^ t) ^ a := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  rw [lt_div_iff₀ hD₀] at ha
  linarith [mul_comm (D₀) ((ρ ^ q * 2 ^ t) ^ a)]

end Halving

/-- A whitening map for a positive definite matrix, from the spectral theorem. -/
theorem exists_whitening (M : Matrix τ τ ℝ) (hM : M.PosDef) :
    ∃ E : Matrix τ τ ℝ, IsUnit E ∧ E * M * Eᵀ = 1 := by
  set hA := hM.isHermitian
  set U : Matrix τ τ ℝ := (hA.eigenvectorUnitary : Matrix τ τ ℝ)
  have hUU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hUU' : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  set lam := hA.eigenvalues
  have hlam (i : τ) : 0 < lam i := hM.eigenvalues_pos i
  have hspec : M = U * diagonal lam * Uᵀ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id]
    rfl
  set D : Matrix τ τ ℝ := diagonal fun i => (Real.sqrt (lam i))⁻¹
  refine ⟨D * Uᵀ, ?_, ?_⟩
  · refine IsUnit.mul ?_ ⟨⟨Uᵀ, U, hUU, hUU'⟩, rfl⟩
    refine (isUnit_diagonal).mpr (Pi.isUnit_iff.mpr fun i => ?_)
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hlam i)).ne')
  · rw [hspec, transpose_mul, transpose_transpose]
    have hDt : Dᵀ = D := diagonal_transpose _
    rw [hDt]
    calc D * Uᵀ * (U * diagonal lam * Uᵀ) * (U * D)
        = D * (Uᵀ * U) * diagonal lam * (Uᵀ * U) * D := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hUU, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal]
        rw [← diagonal_one]
        congr 1
        funext i
        have h1 := Real.mul_self_sqrt (hlam i).le
        have h2 := (Real.sqrt_pos.mpr (hlam i)).ne'
        field_simp
        linarith

/-- **The elementary normalization**, with the constants of `FitWalk.lean`:
`ρ = 1/(8t)` and the paper's vectors scaled by `4t`, so `‖z‖² ≤ 16t²` and the
second moment is `|V|` times the identity. -/
theorem walkNormalization (y : V → τ → ℝ) : WalkNormalization y := by
  classical
  intro S hS
  by_cases ht : Fintype.card τ = 0
  · have : IsEmpty τ := Fintype.card_eq_zero_iff.mp ht
    exact ⟨LinearEquiv.refl ℝ _, fun _ => 0, fun _ => 0, fun v => by simp,
      fun v => by simp, fun i => isEmptyElim i⟩
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    exact ⟨LinearEquiv.refl ℝ _, fun _ => 0, fun _ => 0, fun v => isEmptyElim v,
      fun v => isEmptyElim v, fun i j => by simp⟩
  set t := Fintype.card τ with ht_def
  set h := Fintype.card V with hh_def
  set q := (h + 8 * t - 1) / (8 * t) with hq_def
  have h8 : 0 < 8 * t := by omega
  have hq : 0 < q := Nat.div_pos (by omega) h8
  have hhq : h ≤ 8 * t * q := by
    have := Nat.div_add_mod (h + 8 * t - 1) (8 * t)
    have := Nat.mod_lt (h + 8 * t - 1) h8
    rw [← hq_def] at *
    omega
  let Y : V → τ → ℝ := fun v => if v ∈ S then y v else 0
  have hY : ∀ x : τ → ℝ, x ≠ 0 → q ≤ (univ.filter fun v => Y v ⬝ᵥ x ≠ 0).card := by
    intro x hx
    have h1 := hS x hx
    have heq : (univ.filter fun v => Y v ⬝ᵥ x ≠ 0) =
        univ.filter fun v => v ∈ S ∧ (∑ i, y v i * x i) ≠ 0 := by
      ext v
      by_cases hv : v ∈ S <;> simp [Y, hv, dotProduct]
    rw [heq]
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h8).mpr ?_)
    generalize (univ.filter fun v => v ∈ S ∧ (∑ i, y v i * x i) ≠ 0).card = n at h1 ⊢
    have e1 : (n + 1) * (8 * t) = 8 * (t * n) + 8 * t := by ring
    have e2 : 8 * t * n = 8 * (t * n) := by ring
    rw [e1]
    rw [e2] at h1
    omega
  obtain ⟨w, hw, hpd, hlev⟩ := exists_leverage_le Y hq (by omega) hY
  obtain ⟨E, hEu, hE⟩ := exists_whitening _ hpd
  set M := moment Y w
  have hEinv : Eᵀ * E = M⁻¹ := by
    have hME : M * (Eᵀ * E) = 1 := by
      have hEi : E⁻¹ * E = 1 := nonsing_inv_mul E ((isUnit_iff_isUnit_det E).mp hEu)
      have hEi' : E * E⁻¹ = 1 := mul_nonsing_inv E ((isUnit_iff_isUnit_det E).mp hEu)
      calc M * (Eᵀ * E) = E⁻¹ * (E * M * Eᵀ) * E := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc E⁻¹ E, hEi, Matrix.one_mul]
        _ = 1 := by rw [hE, Matrix.mul_one, hEi]
    exact (inv_eq_right_inv hME).symm
  let _ : Invertible E := hEu.invertible
  let e := Matrix.toLinearEquiv' E (inferInstance : Invertible E)
  have hhpos : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero hV
  refine ⟨e, fun v => Real.sqrt (h * w v), fun v => Real.sqrt (h * w v) • (E *ᵥ Y v),
    fun v => ?_, fun v => ?_, fun i j => ?_⟩
  · rfl
  · have hsq := Real.sq_sqrt (mul_nonneg hhpos.le (hw v).le)
    have hnorm : ∑ i, (Real.sqrt (h * w v) • (E *ᵥ Y v)) i ^ 2 = h * leverage Y w v := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsq, leverage, mul_assoc]
      congr 2
      rw [← hEinv, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp [dotProduct, sq]
    rw [hnorm]
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    calc (h : ℝ) * leverage Y w v ≤ h * (2 * t / q) := mul_le_mul_of_nonneg_left (hlev v) hhpos.le
      _ ≤ 16 * (t : ℝ) ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hq']
        have : (h : ℝ) ≤ 8 * t * q := by exact_mod_cast hhq
        nlinarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t]
  · have hent : (E * M * Eᵀ) i j = ∑ v, w v * ((E *ᵥ Y v) i * (E *ᵥ Y v) j) := by
      simp only [M, moment, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_vecMulVec, vecMulVec_mul, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [vecMul_transpose]
    rw [hE] at hent
    calc ∑ v, (Real.sqrt (h * w v) • (E *ᵥ Y v)) i * (Real.sqrt (h * w v) • (E *ᵥ Y v)) j
        = h * ∑ v, w v * ((E *ᵥ Y v) i * (E *ᵥ Y v) j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hsq := Real.mul_self_sqrt (mul_nonneg hhpos.le (hw v).le)
          simp only [Pi.smul_apply, smul_eq_mul]
          calc _ = (Real.sqrt (h * w v) * Real.sqrt (h * w v)) * ((E *ᵥ Y v) i * (E *ᵥ Y v) j) := by ring
            _ = _ := by rw [hsq]; ring
      _ = _ := by rw [← hent]; congr 1; simp only [Matrix.one_apply]; congr

end

end ThresholdCounting.Recover
