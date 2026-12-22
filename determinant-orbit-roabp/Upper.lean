import Mathlib
import Basic
import Orbit

/-!
# The upper bound: the determinant in the row order (Proposition `pr:upper`)

* `Roabp.exists_of_supported`: a program on a larger finite state space `τ` whose factors only
  use, between steps `k` and `k + 1`, states in sets `α k` of size at most `w`, is an ROABP of
  width `w` (padding by zeros, as in the paper's definition).
* `rowMinor i T`: the minor of the first `i` rows on the columns `T`, defined by expansion along
  the last row; `rowMinor_eq_det` identifies it with the determinant of the submatrix, and
  `rowMinor_univ` with `Det_d`.
* `exists_roabp_det_rowOrder`: over every field, `Det_d` (`d ≥ 1`) is computed by an ROABP of
  width `binom (d+1) ⌊(d+1)/2⌋` reading `x_{11}, x_{12}, …, x_{1d}, x_{21}, …, x_{dd}`, whose
  factors have entries of degree at most one.  The state after the variables `x_{i1}, …, x_{ij}`
  of row `i` is a set `S` of columns with `|S| ∈ {i - 1, i}`, as in the proof of
  Proposition `pr:upper`: there are `binom d (i-1) + binom d i = binom (d+1) i` of them.
-/

namespace DetOrbit

open MvPolynomial Matrix Finset

/-! ### Programs on a larger state space -/

section Supported

variable {R : Type*} [CommRing R] {τ : Type*} [Fintype τ] [DecidableEq τ] {w : ℕ}

lemma vecMul_prod_ofFn : ∀ {n : ℕ} (f : Fin n → Matrix τ τ R) (v : Fin (n + 1) → τ → R),
    (∀ k : Fin n, v k.castSucc ᵥ* f k = v k.succ) → v 0 ᵥ* (List.ofFn f).prod = v (Fin.last n)
  | 0, f, v, _ => by simp
  | n + 1, f, v, h => by
    rw [List.ofFn_succ, List.prod_cons, ← vecMul_vecMul]
    have h0 := h 0
    simp only [Fin.castSucc_zero] at h0
    rw [h0]
    have := vecMul_prod_ofFn (fun k : Fin n => f k.succ) (fun k => v k.succ) (fun k => by
      have := h k.succ
      rw [Fin.succ_castSucc]
      exact this)
    rw [this, Fin.succ_last]

lemma telescope : ∀ {n : ℕ} (P : Fin (n + 1) → Matrix τ (Fin w) R) (N : Fin n → Matrix τ τ R),
    (∀ k, P k * (P k)ᵀ * P k = P k) →
    (∀ k : Fin n, N k * (P k.succ * (P k.succ)ᵀ) = N k) → ∀ u : τ → R,
    (u ᵥ* P 0) ᵥ* (List.ofFn fun k : Fin n => (P k.castSucc)ᵀ * N k * P k.succ).prod =
      ((u ᵥ* (P 0 * (P 0)ᵀ)) ᵥ* (List.ofFn N).prod) ᵥ* P (Fin.last n)
  | 0, P, N, hP, _, u => by
    simp only [List.ofFn_zero, List.prod_nil, vecMul_one, Fin.last_zero, vecMul_vecMul, hP]
  | n + 1, P, N, hP, hN, u => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      ← vecMul_vecMul _ (N 0), ← vecMul_vecMul (u ᵥ* P 0)]
    have e1 : (u ᵥ* P 0) ᵥ* ((P (0 : Fin (n + 1)).castSucc)ᵀ * N 0 * P (0 : Fin (n + 1)).succ) =
        ((u ᵥ* (P 0 * (P 0)ᵀ)) ᵥ* N 0) ᵥ* P (0 : Fin (n + 1)).succ := by
      simp only [Fin.castSucc_zero, vecMul_vecMul, Matrix.mul_assoc]
    rw [e1]
    have ih := telescope (fun k : Fin (n + 1) => P k.succ) (fun k : Fin n => N k.succ)
      (fun k => hP _) (fun k => hN _) ((u ᵥ* (P 0 * (P 0)ᵀ)) ᵥ* N 0)
    have e2 : ((u ᵥ* (P 0 * (P 0)ᵀ)) ᵥ* N 0) ᵥ* (P (0 : Fin (n + 1)).succ *
        (P (0 : Fin (n + 1)).succ)ᵀ) = (u ᵥ* (P 0 * (P 0)ᵀ)) ᵥ* N 0 := by
      rw [vecMul_vecMul, hN 0]
    simp only [Fin.succ_castSucc] at ih
    rw [ih, e2, Fin.succ_last]

variable {K : Type*} [Field K] {σ : Type*}

/-- The `0/1` matrix of an embedding of the states `α` into `Fin w`. -/
noncomputable def embMat {S : Type*} [Semiring S] (α : Finset τ)
    (ι : α → Fin w) : Matrix τ (Fin w) S :=
  Matrix.of fun a x => if h : a ∈ α then (if ι ⟨a, h⟩ = x then 1 else 0) else 0

omit [Fintype τ] in
lemma embMat_map {S S' : Type*} [Semiring S] [Semiring S'] (α : Finset τ)
    (ι : α → Fin w) (f : S →+* S') : (embMat α ι : Matrix τ (Fin w) S).map f = embMat α ι := by
  ext a x
  simp only [embMat, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

omit [Fintype τ] in
lemma embMat_mul_transpose (α : Finset τ) (ι : α → Fin w)
    (hι : Function.Injective ι) :
    (embMat (S := R) α ι : Matrix τ (Fin w) R) * (embMat (S := R) α ι)ᵀ =
      Matrix.diagonal fun a => if a ∈ α then 1 else 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, embMat, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases ha : a ∈ α
  · simp only [ha, dite_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    by_cases hb : b ∈ α
    · simp only [hb, dite_true]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg, if_neg hab]
        intro h
        exact hab (congrArg Subtype.val (hι h.symm))
    · simp only [hb, dite_false]
      rw [if_neg]
      rintro rfl
      exact hb ha
  · simp [ha]

/-- **Programs on a larger state space.**  Let `N k` be matrices over `τ` of univariate
polynomials, and `α k` sets of at most `w` states such that `u₀` lives on `α 0`, `v₀` on
`α n`, and `N k` has nonzero entries only from `α k` to `α (k+1)`.  Then there is an ROABP of
width `w`, with the same order, whose factors' entries have degree at most `D` if those of the
`N k` do, computing `u₀ · N₀(y_{π 0}) ⋯ N_{n-1}(y_{π (n-1)}) · v₀`. -/
theorem Roabp.exists_of_supported {n : ℕ} (order : Fin n ≃ σ)
    (u0 v0 : τ → K) (N : Fin n → Matrix τ τ (Polynomial K)) (α : Fin (n + 1) → Finset τ)
    (hα : ∀ k, (α k).card ≤ w) (hu : ∀ a, a ∉ α 0 → u0 a = 0)
    (hv : ∀ a, a ∉ α (Fin.last n) → v0 a = 0)
    (hN : ∀ k a b, N k a b ≠ 0 → a ∈ α k.castSucc ∧ b ∈ α k.succ) (D : ℕ)
    (hdeg : ∀ k a b, (N k a b).natDegree ≤ D) :
    ∃ H : Roabp K σ n w, H.order = order ∧ (∀ k i j, (H.M k i j).natDegree ≤ D) ∧
      H.eval = (fun a => C (u0 a)) ⬝ᵥ
        ((List.ofFn fun k => (N k).map (Polynomial.aeval (X (order k) : MvPolynomial σ K))).prod
          *ᵥ fun b => C (v0 b)) := by
  classical
  let ι : ∀ k, α k → Fin w := fun k a => Fin.castLE (hα k) ((α k).equivFin a)
  have hι : ∀ k, Function.Injective (ι k) := fun k a b h =>
    (α k).equivFin.injective (Fin.castLE_injective (hα k) h)
  let Q : Fin (n + 1) → Matrix τ (Fin w) (Polynomial K) := fun k => embMat (α k) (ι k)
  let P : Fin (n + 1) → Matrix τ (Fin w) (MvPolynomial σ K) := fun k => embMat (α k) (ι k)
  let P0 : Fin (n + 1) → Matrix τ (Fin w) K := fun k => embMat (α k) (ι k)
  let H : Roabp K σ n w :=
    { order := order
      u := u0 ᵥ* P0 0
      v := (P0 (Fin.last n))ᵀ *ᵥ v0
      M := fun k => (Q k.castSucc)ᵀ * N k * Q k.succ }
  refine ⟨H, rfl, ?_, ?_⟩
  · intro k i j
    simp only [H, Q, Matrix.mul_apply, Matrix.transpose_apply, embMat, Matrix.of_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    refine (add_le_add (Polynomial.natDegree_sum_le_of_forall_le (n := D) _ _ fun a _ =>
      (Polynomial.natDegree_mul_le).trans ?_) (show _ ≤ 0 by split_ifs <;> simp)).trans
      (by simp)
    exact (add_le_add (show _ ≤ 0 by split_ifs <;> simp) (hdeg k a b)).trans (by simp)
  · have hPP : ∀ k, P k * (P k)ᵀ = Matrix.diagonal fun a => if a ∈ α k then 1 else 0 :=
      fun k => embMat_mul_transpose _ _ (hι k)
    have hP : ∀ k, P k * (P k)ᵀ * P k = P k := by
      intro k
      rw [hPP]
      ext a x
      rw [Matrix.diagonal_mul]
      simp only [P, embMat, Matrix.of_apply]
      split_ifs <;> simp_all
    let Nf : Fin n → Matrix τ τ (MvPolynomial σ K) :=
      fun k => (N k).map (Polynomial.aeval (X (order k) : MvPolynomial σ K))
    have hNf : ∀ k : Fin n, Nf k * (P k.succ * (P k.succ)ᵀ) = Nf k := by
      intro k
      rw [hPP]
      ext a b
      rw [Matrix.mul_diagonal]
      split_ifs with hb
      · simp
      · simp only [mul_zero, Nf, Matrix.map_apply]
        by_cases h0 : N k a b = 0
        · rw [h0, map_zero]
        · exact absurd (hN k a b h0).2 hb
    have hfac : ∀ k, H.factor k = (P k.castSucc)ᵀ * Nf k * P k.succ := by
      intro k
      simp only [Roabp.factor, H, Q, Nf, P]
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
      erw [embMat_map, embMat_map]
    have hu' : (fun i => C (H.u i)) = (fun a => (C (u0 a) : MvPolynomial σ K)) ᵥ* P 0 := by
      funext x
      simp only [H, P0, P, vecMul, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [embMat, Matrix.of_apply]
      split_ifs <;> simp
    have hv' : (fun j => C (H.v j)) = (P (Fin.last n))ᵀ *ᵥ fun b => (C (v0 b) : MvPolynomial σ K) := by
      funext x
      simp only [H, P0, P, mulVec, dotProduct, map_sum, map_mul, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [embMat, Matrix.of_apply]
      split_ifs <;> simp
    have hu0 : ((fun a => (C (u0 a) : MvPolynomial σ K)) ᵥ* (P 0 * (P 0)ᵀ)) =
        fun a => C (u0 a) := by
      rw [hPP]
      funext a
      rw [vecMul_diagonal]
      split_ifs with ha
      · simp
      · simp [hu a ha]
    have hv0 : (P (Fin.last n) * (P (Fin.last n))ᵀ) *ᵥ (fun b => (C (v0 b) : MvPolynomial σ K)) =
        fun b => C (v0 b) := by
      rw [hPP]
      funext a
      rw [mulVec_diagonal]
      split_ifs with ha
      · simp
      · simp [hv a ha]
    have hlist : List.ofFn H.factor = List.ofFn fun k => (P k.castSucc)ᵀ * Nf k * P k.succ :=
      congrArg List.ofFn (funext hfac)
    have key : ((fun a => (C (u0 a) : MvPolynomial σ K)) ᵥ* P 0) ⬝ᵥ
        ((List.ofFn fun k => (P k.castSucc)ᵀ * Nf k * P k.succ).prod *ᵥ
          ((P (Fin.last n))ᵀ *ᵥ fun b => C (v0 b))) =
        (fun a => C (u0 a)) ⬝ᵥ ((List.ofFn Nf).prod *ᵥ fun b => C (v0 b)) := by
      rw [dotProduct_mulVec, telescope P Nf hP hNf, hu0, dotProduct_mulVec,
        Matrix.vecMul_vecMul _ (P (Fin.last n)) (P (Fin.last n))ᵀ, ← dotProduct_mulVec, hv0,
        ← dotProduct_mulVec]
    simp only [Roabp.eval]
    rw [hlist, hu', hv']
    exact key

end Supported

/-! ### Minors of the first rows -/

section Minors

variable (F : Type*) [Field F] (d : ℕ)

/-- The variable `x_{ic}`, and `0` for `i ≥ d`. -/
noncomputable def xv (i : ℕ) (c : Fin d) : MvPolynomial (Fin d × Fin d) F :=
  if h : i < d then X (⟨i, h⟩, c) else 0

/-- `(-1)^{#{s ∈ S : c < s}}`. -/
def sgnAbove {d : ℕ} (c : Fin d) (S : Finset (Fin d)) : ℤ := (-1) ^ (S.filter (c < ·)).card

/-- The minor of the first `i` rows on the columns `T` (for `|T| = i`), by expansion along the
last row. -/
noncomputable def rowMinor : ℕ → Finset (Fin d) → MvPolynomial (Fin d × Fin d) F
  | 0, _ => 1
  | i + 1, T => ∑ c ∈ T, (sgnAbove c (T.erase c) : MvPolynomial (Fin d × Fin d) F) *
      xv F d i c * rowMinor i (T.erase c)

variable {F d}

lemma orderEmb_succAbove {i : ℕ} {T : Finset (Fin d)} (h : T.card = i + 1) (b : Fin (i + 1))
    (h' : (T.erase (T.orderEmbOfFin h b)).card = i) :
    (fun b' => T.orderEmbOfFin h (b.succAbove b')) = (T.erase (T.orderEmbOfFin h b)).orderEmbOfFin h' := by
  apply Finset.orderEmbOfFin_unique
  · intro b'
    rw [Finset.mem_erase]
    exact ⟨fun he => Fin.succAbove_ne b b' ((T.orderEmbOfFin h).injective he),
      Finset.orderEmbOfFin_mem _ _ _⟩
  · exact (T.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove b)

lemma card_filter_gt_orderEmb {i : ℕ} {T : Finset (Fin d)} (h : T.card = i + 1) (b : Fin (i + 1)) :
    ((T.erase (T.orderEmbOfFin h b)).filter (T.orderEmbOfFin h b < ·)).card = i - b := by
  have e : (T.erase (T.orderEmbOfFin h b)).filter (T.orderEmbOfFin h b < ·) =
      (Finset.Ioi b).image (T.orderEmbOfFin h) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Finset.mem_Ioi]
    constructor
    · rintro ⟨⟨-, hc⟩, hlt⟩
      rw [← Finset.image_orderEmbOfFin_univ T h] at hc
      obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨b', (T.orderEmbOfFin h).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨b', hb', rfl⟩
      exact ⟨⟨(T.orderEmbOfFin h).injective.ne (ne_of_gt hb'), Finset.orderEmbOfFin_mem _ _ _⟩,
        (T.orderEmbOfFin h).lt_iff_lt.mpr hb'⟩
  rw [e, Finset.card_image_of_injective _ (T.orderEmbOfFin h).injective, Fin.card_Ioi]
  omega

lemma neg_one_pow_sub_eq {R : Type*} [CommRing R] (m i : ℕ) (h : m ≤ i) :
    (-1 : R) ^ (i - m) = (-1) ^ (i + m) := by
  obtain ⟨e, rfl⟩ : ∃ e, i = m + e := ⟨i - m, by omega⟩
  rw [show m + e - m = e by omega, show m + e + m = e + 2 * m by ring, pow_add, pow_mul]
  simp

/-- The recursive minors are determinants of submatrices of the first rows. -/
theorem rowMinor_eq_det : ∀ (i : ℕ) (T : Finset (Fin d)) (h : T.card = i),
    rowMinor F d i T = (Matrix.of fun a b : Fin i => xv F d a (T.orderEmbOfFin h b)).det
  | 0, T, h => by simp [rowMinor]
  | i + 1, T, h => by
    have hre : ∀ f : Fin d → MvPolynomial (Fin d × Fin d) F,
        ∑ c ∈ T, f c = ∑ b : Fin (i + 1), f (T.orderEmbOfFin h b) := by
      intro f
      conv_lhs => rw [← Finset.image_orderEmbOfFin_univ T h]
      rw [Finset.sum_image (fun a _ b _ hab => (T.orderEmbOfFin h).injective hab)]
    rw [Matrix.det_succ_row _ (Fin.last i), rowMinor, hre]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h' : (T.erase (T.orderEmbOfFin h b)).card = i := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), h]
      rfl
    rw [rowMinor_eq_det i _ h']
    have hsub : (Matrix.of fun a b' : Fin i =>
        xv F d a ((T.erase (T.orderEmbOfFin h b)).orderEmbOfFin h' b')) =
        (Matrix.of fun a b : Fin (i + 1) => xv F d a (T.orderEmbOfFin h b)).submatrix
          (Fin.last i).succAbove b.succAbove := by
      ext a b'
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc]
      rw [← congrFun (orderEmb_succAbove h b h') b']
    rw [hsub]
    have hsign : (sgnAbove (T.orderEmbOfFin h b) (T.erase (T.orderEmbOfFin h b)) :
        MvPolynomial (Fin d × Fin d) F) = (-1) ^ ((Fin.last i : ℕ) + (b : ℕ)) := by
      rw [sgnAbove, card_filter_gt_orderEmb h b, Fin.val_last]
      push_cast
      exact neg_one_pow_sub_eq _ _ (Nat.lt_succ_iff.mp b.2)
    rw [hsign]
    simp only [Matrix.of_apply, Fin.val_last]

/-- `Det_d` is the full recursive minor. -/
theorem rowMinor_univ : rowMinor F d d Finset.univ = detPoly F d := by
  have hc : (Finset.univ : Finset (Fin d)).card = d := by simp
  rw [rowMinor_eq_det d Finset.univ hc, detPoly]
  congr 1
  have hid : ∀ b, (Finset.univ : Finset (Fin d)).orderEmbOfFin hc b = b := fun b =>
    (congrFun (Finset.orderEmbOfFin_unique hc (f := id) (fun _ => Finset.mem_univ _)
      strictMono_id) b).symm
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.of_apply, hid, xv, a.2, dite_true]

end Minors

/-! ### The row-order program -/

section DetProgram

variable {F : Type*} [Field F] {d : ℕ}

variable (F d) in
/-- The partial expansion of the minor on rows `0, …, i` and columns `T` along row `i`, using
only the columns `c < j`. -/
noncomputable def partMinor (i j : ℕ) (T : Finset (Fin d)) : MvPolynomial (Fin d × Fin d) F :=
  ∑ c ∈ T.filter (fun c => c.val < j),
    (sgnAbove c (T.erase c) : MvPolynomial (Fin d × Fin d) F) * xv F d i c * rowMinor F d i (T.erase c)

variable (F d) in
/-- The registers after the first `j` variables of row `i`: pending minors `m_S` of the first
`i` rows (`|S| = i`) and partial minors of the first `i + 1` rows (`|S| = i + 1`). -/
noncomputable def detVec (i j : ℕ) (S : Finset (Fin d)) : MvPolynomial (Fin d × Fin d) F :=
  (if S.card = i ∧ j < d then rowMinor F d i S else 0) +
    (if S.card = i + 1 then partMinor F d i j S else 0)

variable (F d) in
/-- The factor of the variable `x_{ij}`: keep a register, or move a pending register `S` to
`S ∪ {j}` with the sign of the expansion and the variable; pending registers are dropped after
the last column. -/
noncomputable def detStep (i : ℕ) (j : Fin d) :
    Matrix (Finset (Fin d)) (Finset (Fin d)) (Polynomial F) :=
  Matrix.of fun S S' =>
    (if S = S' then (if S'.card = i + 1 ∨ (S'.card = i ∧ j.val + 1 ≠ d) then 1 else 0) else 0) +
    (if S = S'.erase j then
      (if j ∈ S' ∧ (S'.erase j).card = i then
        Polynomial.C ((sgnAbove j (S'.erase j) : ℤ) : F) * Polynomial.X else 0) else 0)

lemma partMinor_succ (i : ℕ) (j : Fin d) (T : Finset (Fin d)) :
    partMinor F d i (j.val + 1) T = partMinor F d i j T +
      if j ∈ T then (sgnAbove j (T.erase j) : MvPolynomial (Fin d × Fin d) F) * xv F d i j *
        rowMinor F d i (T.erase j) else 0 := by
  unfold partMinor
  split_ifs with hj
  · have e : T.filter (fun c => c.val < j.val + 1) = insert j (T.filter (fun c => c.val < j.val)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hc, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr ⟨hc, h⟩
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | ⟨hc, h⟩)
        · exact ⟨hj, Nat.lt_succ_self _⟩
        · exact ⟨hc, by omega⟩
    rw [e, Finset.sum_insert (by simp), add_comm]
  · have e : T.filter (fun c => c.val < j.val + 1) = T.filter (fun c => c.val < j.val) := by
      ext c
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hc, hlt⟩
        refine ⟨hc, ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact h
        · exact absurd (Fin.ext h ▸ hc) hj
      · rintro ⟨hc, h⟩
        exact ⟨hc, by omega⟩
    rw [e, add_zero]

lemma detStep_eval (i : Fin d) (j : Fin d) (S S' : Finset (Fin d)) :
    ((detStep F d i j).map (Polynomial.aeval (X (i, j) : MvPolynomial (Fin d × Fin d) F))) S S' =
      (if S = S' then (if S'.card = i.val + 1 ∨ (S'.card = i.val ∧ j.val + 1 ≠ d) then 1 else 0)
        else 0) +
      (if S = S'.erase j then (if j ∈ S' ∧ (S'.erase j).card = i.val then
        (sgnAbove j (S'.erase j) : MvPolynomial (Fin d × Fin d) F) * xv F d i j else 0) else 0) := by
  simp only [detStep, Matrix.map_apply, Matrix.of_apply, map_add]
  congr 1
  · split_ifs <;> simp
  · split_ifs
    · simp [xv, i.2]
    · simp
    · simp

/-- One step of the program inside row `i`. -/
lemma detVec_step (i j : Fin d) :
    detVec F d i j ᵥ* (detStep F d i j).map
      (Polynomial.aeval (X (i, j) : MvPolynomial (Fin d × Fin d) F)) = detVec F d i (j.val + 1) := by
  funext S'
  simp only [vecMul, dotProduct, detStep_eval, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [show detVec F d i (j.val + 1) S' = _ from rfl]
  unfold detVec
  rw [partMinor_succ]
  have hA : (i.val + 1 = i.val) = False := by simp
  have hB : (i.val = i.val + 1) = False := by simp
  by_cases h1 : S'.card = i.val + 1
  · have hne : ¬ (S'.card = i.val) := by omega
    by_cases hj : j ∈ S'
    · have hce : (S'.erase j).card = i.val := by rw [Finset.card_erase_of_mem hj, h1]; rfl
      simp only [h1, hj, hce, hA, hB, true_or, ite_true, ite_false, false_and, and_self, j.2,
        true_and, zero_add, mul_one, add_zero, zero_mul]
      ring
    · simp [h1, hne, hj]
  · by_cases h2 : S'.card = i.val
    · have hj : ¬ (j ∈ S' ∧ (S'.erase j).card = i.val) := by
        rintro ⟨hj, hce⟩
        rw [Finset.card_erase_of_mem hj, h2] at hce
        have : 0 < S'.card := Finset.card_pos.mpr ⟨j, hj⟩
        omega
      have hjd : (j.val + 1 ≠ d) ↔ j.val + 1 < d := by have := j.2; omega
      simp only [h1, h2, hj, hA, hB, j.2, and_true, true_and, ite_false, false_or, add_zero,
        mul_ite, mul_one, mul_zero, hjd]
      split_ifs <;> simp
    · have hj : ¬ (j ∈ S' ∧ (S'.erase j).card = i.val) := by
        rintro ⟨hj, hce⟩
        rw [Finset.card_erase_of_mem hj] at hce
        have : 0 < S'.card := Finset.card_pos.mpr ⟨j, hj⟩
        omega
      simp [h1, h2, hj]

/-- The end of a row is the start of the next row. -/
lemma detVec_row (hd : 0 < d) (i : ℕ) : detVec F d i d = detVec F d (i + 1) 0 := by
  funext S
  unfold detVec partMinor
  have e1 : S.filter (fun c : Fin d => c.val < d) = S := Finset.filter_true_of_mem fun c _ => c.2
  have e2 : S.filter (fun c : Fin d => c.val < 0) = ∅ := Finset.filter_false_of_mem fun c _ => by omega
  simp only [e1, e2, lt_irrefl, and_false, ite_false, zero_add, hd, and_true, Finset.sum_empty,
    ite_self, add_zero]
  rfl

lemma succ_divmod (hd : 0 < d) (k : ℕ) :
    (k % d + 1 < d ∧ (k + 1) / d = k / d ∧ (k + 1) % d = k % d + 1) ∨
      (k % d + 1 = d ∧ (k + 1) / d = k / d + 1 ∧ (k + 1) % d = 0) := by
  have h0 := Nat.div_add_mod k d
  have hlt := Nat.mod_lt k hd
  rcases Nat.lt_or_ge (k % d + 1) d with h | h
  · left
    refine ⟨h, (Nat.div_mod_unique hd).mpr ⟨by omega, h⟩⟩
  · right
    have he : k % d + 1 = d := by omega
    refine ⟨he, (Nat.div_mod_unique hd).mpr ⟨?_, hd⟩⟩
    rw [Nat.mul_succ]
    omega

lemma card_filter_two (a : ℕ) :
    ((Finset.univ : Finset (Finset (Fin d))).filter
      (fun S => S.card = a ∨ S.card = a + 1)).card = (d + 1).choose (a + 1) := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  · have h : ∀ b, ((Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card = b)).card =
        d.choose b := by
      intro b
      have : (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card = b) =
          Finset.powersetCard b Finset.univ := by
        ext S; simp [Finset.mem_powersetCard_univ]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [h, h, Nat.choose_succ_succ']
  · rw [Finset.disjoint_filter]
    intro S _ h1 h2
    omega

/-- **Proposition `pr:upper`.**  Over every field, for `d ≥ 1`, `Det_d` is computed by an ROABP
of width `binom (d+1) ⌊(d+1)/2⌋` that reads the variables in the row order
`x_{11}, x_{12}, …, x_{1d}, x_{21}, …, x_{dd}` (the `k`-th variable read is
`finProdFinEquiv.symm k = (⌊k/d⌋, k mod d)`), with factors whose entries have degree at most one. -/
theorem exists_roabp_det_rowOrder (hd : 1 ≤ d) :
    ∃ H : Roabp F (Fin d × Fin d) (d * d) ((d + 1).choose ((d + 1) / 2)),
      H.order = finProdFinEquiv.symm ∧ (∀ k i j, (H.M k i j).natDegree ≤ 1) ∧
      H.eval = detPoly F d := by
  classical
  have hd0 : 0 < d := hd
  let u0 : Finset (Fin d) → F := fun S => if S = ∅ then 1 else 0
  let v0 : Finset (Fin d) → F := fun S => if S = Finset.univ then 1 else 0
  let N : Fin (d * d) → Matrix (Finset (Fin d)) (Finset (Fin d)) (Polynomial F) :=
    fun k => detStep F d (k.divNat : ℕ) k.modNat
  let α : Fin (d * d + 1) → Finset (Finset (Fin d)) := fun k =>
    Finset.univ.filter (fun S => S.card = k.val / d ∨ S.card = k.val / d + 1)
  have hα : ∀ k, (α k).card ≤ (d + 1).choose ((d + 1) / 2) := by
    intro k
    rw [card_filter_two]
    exact Nat.choose_le_middle _ _
  have hu : ∀ S, S ∉ α 0 → u0 S = 0 := by
    intro S hS
    simp only [u0]
    rw [if_neg]
    rintro rfl
    exact hS (by simp [α])
  have hv : ∀ S, S ∉ α (Fin.last (d * d)) → v0 S = 0 := by
    intro S hS
    simp only [v0]
    rw [if_neg]
    rintro rfl
    exact hS (by simp [α, Nat.mul_div_cancel _ hd0])
  have hN : ∀ k S S', N k S S' ≠ 0 → S ∈ α k.castSucc ∧ S' ∈ α k.succ := by
    intro k S S' hne
    have hi : (k.divNat : ℕ) = k.val / d := Fin.coe_divNat k
    have hj : (k.modNat : ℕ) = k.val % d := Fin.coe_modNat k
    simp only [α, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
    simp only [N, detStep, Matrix.of_apply, hi, hj] at hne
    rcases succ_divmod hd0 k.val with ⟨hlt, hq, -⟩ | ⟨heq, hq, -⟩
    · rw [hq]
      split_ifs at hne with h1 h2 h3 h4 h3 h4 <;> simp_all
      all_goals
        first
        | omega
        | (rename_i hh; obtain ⟨hjm, hce⟩ := hh; have := Finset.card_pos.mpr ⟨_, hjm⟩
           rw [Finset.card_erase_of_mem hjm] at hce; omega)
    · rw [hq]
      split_ifs at hne with h1 h2 h3 h4 h3 h4 <;> simp_all
      all_goals
        first
        | omega
        | (rename_i hh; obtain ⟨hjm, hce⟩ := hh; have := Finset.card_pos.mpr ⟨_, hjm⟩
           rw [Finset.card_erase_of_mem hjm] at hce; omega)
  have hdeg : ∀ k S S', (N k S S').natDegree ≤ 1 := by
    intro k S S'
    simp only [N, detStep, Matrix.of_apply]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs
      · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      · simp
      · simp
  obtain ⟨H, hord, hdegH, heval⟩ :=
    Roabp.exists_of_supported finProdFinEquiv.symm u0 v0 N α hα hu hv hN 1 hdeg
  refine ⟨H, hord, hdegH, ?_⟩
  rw [heval, dotProduct_mulVec]
  let vv : Fin (d * d + 1) → Finset (Fin d) → MvPolynomial (Fin d × Fin d) F :=
    fun k => detVec F d (k.val / d) (k.val % d)
  have hstep : ∀ k : Fin (d * d), vv k.castSucc ᵥ*
      (N k).map (Polynomial.aeval (X (finProdFinEquiv.symm k) : MvPolynomial (Fin d × Fin d) F)) =
      vv k.succ := by
    intro k
    have e := detVec_step (F := F) k.divNat k.modNat
    simp only [Fin.coe_divNat, Fin.coe_modNat] at e
    simp only [vv, Fin.val_castSucc, Fin.val_succ, N, finProdFinEquiv_symm_apply,
      Fin.coe_divNat, Fin.coe_modNat]
    rw [e]
    rcases succ_divmod hd0 k.val with ⟨-, hq, hr⟩ | ⟨he, hq, hr⟩
    · rw [hq, hr]
    · rw [hq, hr, he, detVec_row hd0]
  have h0 : (fun a => (C (u0 a) : MvPolynomial (Fin d × Fin d) F)) = vv 0 := by
    funext S
    simp only [vv, u0, Fin.val_zero, Nat.zero_div, Nat.zero_mod, detVec, partMinor, hd0, and_true,
      Finset.card_eq_zero, zero_add, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty,
      ite_self, add_zero]
    split_ifs <;> simp [rowMinor]
  rw [h0, vecMul_prod_ofFn _ vv hstep]
  simp only [vv, Fin.val_last, Nat.mul_div_cancel _ hd0, Nat.mul_mod_left, dotProduct, v0]
  rw [Finset.sum_eq_single Finset.univ]
  · simp only [ite_true, map_one, mul_one, detVec, Finset.card_univ, Fintype.card_fin, hd0,
      and_self, ite_true]
    rw [if_neg (by omega), add_zero, rowMinor_univ]
  · intro S _ hS
    simp [hS]
  · simp

end DetProgram

end DetOrbit
