module

public import Mathlib
public import Basic

@[expose] public section

/-!
# The coefficient rank of `det (S + T)`

`S` and `T` are `r × r` matrices of independent variables, indexed by `Sum.inl (i, j)` and
`Sum.inr (i, j)`.  We exhibit a test minor of size `binom (2r) r` of `det (S + T)` across
`S | T` (Lemma 11 of the paper, lower bound): rows and columns are indexed by pairs `(I, J)` of
subsets of `Fin r` with `|I| = |J|`; the row monomial is a perfect matching of `I` to `J` in
`S`, the column monomial the complementary matching of `Iᶜ` to `Jᶜ` in `T`, and the test
matrix is diagonal with entries `±1`.  Hence every ROABP that computes `det (S + T)` and reads
all entries of `S` before all entries of `T` has width at least `binom (2r) r`, over any field.
-/

namespace DetOrbit

open MvPolynomial Matrix Finset

variable {K : Type*} [Field K] {r : ℕ}

/-- The variables: entries of `S` (left) and of `T` (right). -/
abbrev SVar (r : ℕ) := (Fin r × Fin r) ⊕ (Fin r × Fin r)

/-- The matrix `S + T` of independent variables. -/
noncomputable def sumMat (K : Type*) [Field K] (r : ℕ) : Matrix (Fin r) (Fin r) (MvPolynomial (SVar r) K) :=
  Matrix.of fun i j => X (Sum.inl (i, j)) + X (Sum.inr (i, j))

/-- Pairs `(I, J)` of subsets of `Fin r` with `|I| = |J|`. -/
abbrev PairIdx (r : ℕ) := {p : Finset (Fin r) × Finset (Fin r) // p.1.card = p.2.card}

lemma card_pairIdx (r : ℕ) : Fintype.card (PairIdx r) = (2 * r).choose r := by
  classical
  rw [Fintype.card_subtype, ← Nat.sum_range_choose_sq, Finset.card_filter,
    ← Finset.univ_product_univ, Finset.sum_product]
  have h1 : ∀ I : Finset (Fin r),
      (∑ J : Finset (Fin r), if I.card = J.card then 1 else 0) = r.choose I.card := by
    intro I
    rw [← Finset.card_filter]
    have : (Finset.univ.filter fun J : Finset (Fin r) => I.card = J.card) =
        Finset.powersetCard I.card Finset.univ := by
      ext J
      simp [Finset.mem_powersetCard, eq_comm]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp only [h1]
  have h2 := Finset.sum_powerset_apply_card (fun k => r.choose k) (x := (Finset.univ : Finset (Fin r)))
  rw [Finset.powerset_univ] at h2
  rw [h2]
  simp [Finset.card_univ, Fintype.card_fin, sq]

/-- A permutation sending the columns `J` onto the rows `I`. -/
lemma exists_perm (p : PairIdx r) : ∃ τ : Equiv.Perm (Fin r), ∀ j, j ∈ p.1.2 ↔ τ j ∈ p.1.1 := by
  classical
  have h1 : Fintype.card {x // x ∈ p.1.2} = Fintype.card {x // x ∈ p.1.1} := by
    simp [p.2]
  have h2 : Fintype.card {x // x ∉ p.1.2} = Fintype.card {x // x ∉ p.1.1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2), fun j => ?_⟩
  by_cases hj : j ∈ p.1.2
  · have : Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2) j =
        (Fintype.equivOfCardEq h1 ⟨j, hj⟩ : Fin r) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hj]
    rw [this]
    simp [hj, (Fintype.equivOfCardEq h1 ⟨j, hj⟩).2]
  · have : Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2) j =
        (Fintype.equivOfCardEq h2 ⟨j, hj⟩ : Fin r) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hj]
    rw [this]
    simp [hj, (Fintype.equivOfCardEq h2 ⟨j, hj⟩).2]

/-- The chosen permutation for `p`. -/
noncomputable def perm (p : PairIdx r) : Equiv.Perm (Fin r) := Classical.choose (exists_perm p)

lemma perm_spec (p : PairIdx r) (j : Fin r) : j ∈ p.1.2 ↔ perm p j ∈ p.1.1 :=
  Classical.choose_spec (exists_perm p) j

/-- The cell of column `j` of the permutation `τ`: `(τ j, j)`. -/
def cell (τ : Equiv.Perm (Fin r)) (j : Fin r) : Fin r × Fin r := (τ j, j)

lemma cell_injective (τ : Equiv.Perm (Fin r)) : Function.Injective (cell τ) := by
  intro a b h
  exact congrArg Prod.snd h

/-- Exponent vector of a set `A` of `S`-cells and a set `B` of `T`-cells. -/
noncomputable def ind (A B : Finset (Fin r × Fin r)) : SVar r →₀ ℕ :=
  ∑ y ∈ A, Finsupp.single (Sum.inl y) 1 + ∑ y ∈ B, Finsupp.single (Sum.inr y) 1

lemma ind_apply_inl (A B : Finset (Fin r × Fin r)) (x : Fin r × Fin r) :
    ind A B (Sum.inl x) = if x ∈ A then 1 else 0 := by
  classical
  simp [ind, Finsupp.single_apply]

lemma ind_apply_inr (A B : Finset (Fin r × Fin r)) (x : Fin r × Fin r) :
    ind A B (Sum.inr x) = if x ∈ B then 1 else 0 := by
  classical
  simp [ind, Finsupp.single_apply]

lemma ind_inj {A B A' B' : Finset (Fin r × Fin r)} (h : ind A B = ind A' B') :
    A = A' ∧ B = B' := by
  classical
  constructor
  · ext x
    have := congrArg (fun f => f (Sum.inl x)) h
    simp only [ind_apply_inl] at this
    by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ A' <;> simp_all
  · ext x
    have := congrArg (fun f => f (Sum.inr x)) h
    simp only [ind_apply_inr] at this
    by_cases h1 : x ∈ B <;> by_cases h2 : x ∈ B' <;> simp_all

/-- `S`-cells of the row index `p = (I, J)`: a perfect matching of `I` to `J`. -/
noncomputable def cellsS (p : PairIdx r) : Finset (Fin r × Fin r) := p.1.2.image (cell (perm p))

/-- `T`-cells of the column index `q = (I, J)`: a perfect matching of `Iᶜ` to `Jᶜ`. -/
noncomputable def cellsT (q : PairIdx r) : Finset (Fin r × Fin r) := (q.1.2)ᶜ.image (cell (perm q))

/-- Row monomials of the test minor. -/
noncomputable def rowMono (p : PairIdx r) : SVar r →₀ ℕ := ind (cellsS p) ∅

/-- Column monomials of the test minor. -/
noncomputable def colMono (q : PairIdx r) : SVar r →₀ ℕ := ind ∅ (cellsT q)

lemma rowMono_add_colMono (p q : PairIdx r) :
    rowMono p + colMono q = ind (cellsS p) (cellsT q) := by
  simp [rowMono, colMono, ind]

lemma image_perm (p : PairIdx r) : p.1.2.image (perm p) = p.1.1 := by
  classical
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (perm_spec p j).mp hj
  · intro hx
    refine ⟨(perm p).symm x, ?_, by simp⟩
    rw [perm_spec p]
    simpa using hx

lemma image_perm_compl (p : PairIdx r) : (p.1.2)ᶜ.image (perm p) = (p.1.1)ᶜ := by
  classical
  ext x
  simp only [Finset.mem_image, Finset.mem_compl]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact fun h => hj ((perm_spec p j).mpr h)
  · intro hx
    refine ⟨(perm p).symm x, ?_, by simp⟩
    rw [perm_spec p]
    simpa using hx

lemma image_compl_perm (τ : Equiv.Perm (Fin r)) (J : Finset (Fin r)) :
    Jᶜ.image τ = (J.image τ)ᶜ := by
  classical
  ext x
  simp only [Finset.mem_image, Finset.mem_compl]
  constructor
  · rintro ⟨j, hj, rfl⟩ ⟨j', hj', he⟩
    exact hj (τ.injective he ▸ hj')
  · intro hx
    exact ⟨τ.symm x, fun h => hx ⟨_, h, by simp⟩, by simp⟩

/-- The combinatorial heart: the term `(τ, s)` of the expansion of `det (S + T)` produces the
monomial of the test entry `(p, q)` only if `p = q`, `τ = perm p` and `s = J`. -/
lemma term_eq_iff (p q : PairIdx r) (τ : Equiv.Perm (Fin r)) (s : Finset (Fin r)) :
    (s.image (cell τ) = cellsS p ∧ (Finset.univ \ s).image (cell τ) = cellsT q) ↔
      (p = q ∧ τ = perm p ∧ s = p.1.2) := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    have hs : s = p.1.2 := by
      have := congrArg (Finset.image Prod.snd) h1
      simpa [cellsS, Finset.image_image, cell, Function.comp_def] using this
    have hs' : Finset.univ \ s = (q.1.2)ᶜ := by
      have := congrArg (Finset.image Prod.snd) h2
      simpa [cellsT, Finset.image_image, cell, Function.comp_def] using this
    have hJ : p.1.2 = q.1.2 := by
      rw [← hs]
      have := congrArg (fun A => Aᶜ) hs'
      simpa [Finset.compl_eq_univ_sdiff] using this
    have hτJ : ∀ j ∈ p.1.2, τ j = perm p j := by
      intro j hj
      have : cell τ j ∈ cellsS p := h1 ▸ Finset.mem_image_of_mem _ (hs ▸ hj)
      obtain ⟨j', hj', he⟩ := Finset.mem_image.mp this
      simp only [cell, Prod.mk.injEq] at he
      obtain ⟨he1, rfl⟩ := he
      exact he1.symm
    have hτJc : ∀ j ∉ p.1.2, τ j = perm q j := by
      intro j hj
      have hj2 : j ∈ Finset.univ \ s := by simp [hs, hj]
      have : cell τ j ∈ cellsT q := h2 ▸ Finset.mem_image_of_mem _ hj2
      obtain ⟨j', hj', he⟩ := Finset.mem_image.mp this
      simp only [cell, Prod.mk.injEq] at he
      obtain ⟨he1, rfl⟩ := he
      exact he1.symm
    -- `τ (Jᶜ) = Iᶜ` since `τ (J) = I`, and `τ (Jᶜ) = perm q (J'ᶜ) = I'ᶜ`.
    have hI : p.1.1 = q.1.1 := by
      have e1 : (p.1.2)ᶜ.image τ = (p.1.1)ᶜ := by
        have hτI : p.1.2.image τ = p.1.1 := by
          rw [← image_perm p]
          exact Finset.image_congr (fun j hj => hτJ j hj)
        rw [← hτI, image_compl_perm]
      have e2 : (p.1.2)ᶜ.image τ = (q.1.1)ᶜ := by
        rw [← image_perm_compl q, ← hJ]
        exact Finset.image_congr (fun j hj => hτJc j (by simpa using hj))
      have := e1.symm.trans e2
      simpa using congrArg (fun A => Aᶜ) this
    have hpq : p = q := Subtype.ext (Prod.ext hI hJ)
    subst hpq
    refine ⟨rfl, ?_, hs⟩
    ext j
    by_cases hj : j ∈ p.1.2
    · rw [hτJ j hj]
    · rw [hτJc j hj]
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    simp [cellsT, Finset.compl_eq_univ_sdiff]

lemma prod_X_eq_monomial {ι : Type*} (s : Finset ι) (f : ι → SVar r) :
    (∏ i ∈ s, (X (f i) : MvPolynomial (SVar r) K)) =
      monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
  rw [monomial_sum_one]
  rfl

/-- The entries of the test matrix. -/
lemma coeff_det_sumMat (p q : PairIdx r) :
    (sumMat K r).det.coeff (rowMono p + colMono q) =
      if p = q then ((Equiv.Perm.sign (perm p) : ℤ) : K) else 0 := by
  classical
  rw [det_apply', coeff_sum]
  have hterm : ∀ τ : Equiv.Perm (Fin r),
      (((Equiv.Perm.sign τ : ℤ) : MvPolynomial (SVar r) K) * ∏ i, sumMat K r (τ i) i).coeff
          (rowMono p + colMono q) =
        ((Equiv.Perm.sign τ : ℤ) : K) *
          ∑ s ∈ (Finset.univ : Finset (Fin r)).powerset,
            if (s.image (cell τ) = cellsS p ∧ (Finset.univ \ s).image (cell τ) = cellsT q)
            then 1 else 0 := by
    intro τ
    have hc : ((Equiv.Perm.sign τ : ℤ) : MvPolynomial (SVar r) K) =
        C ((Equiv.Perm.sign τ : ℤ) : K) := by simp
    rw [hc, coeff_C_mul]
    congr 1
    simp only [sumMat, Matrix.of_apply]
    rw [Finset.prod_add, coeff_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [prod_X_eq_monomial, prod_X_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial,
      rowMono_add_colMono]
    have he : (∑ i ∈ s, Finsupp.single (Sum.inl (τ i, i) : SVar r) 1 +
        ∑ i ∈ Finset.univ \ s, Finsupp.single (Sum.inr (τ i, i) : SVar r) 1) =
        ind (s.image (cell τ)) ((Finset.univ \ s).image (cell τ)) := by
      rw [ind, Finset.sum_image (fun a _ b _ h => cell_injective τ h),
        Finset.sum_image (fun a _ b _ h => cell_injective τ h)]
      rfl
    rw [he]
    by_cases h : s.image (cell τ) = cellsS p ∧ (Finset.univ \ s).image (cell τ) = cellsT q
    · rw [ite_eq_left (by rw [h.1, h.2]), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (ind_inj h')), ite_eq_right h]
  simp only [hterm]
  by_cases hpq : p = q
  · subst hpq
    rw [ite_eq_left rfl, Finset.sum_eq_single (perm p)]
    · rw [Finset.sum_eq_single p.1.2]
      · rw [ite_eq_left ((term_eq_iff p p _ _).mpr ⟨rfl, rfl, rfl⟩), mul_one]
      · intro s _ hs
        rw [ite_eq_right (fun h => hs ((term_eq_iff p p _ _).mp h).2.2)]
      · intro h
        exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h
    · intro τ _ hτ
      rw [Finset.sum_eq_zero, mul_zero]
      intro s _
      rw [ite_eq_right (fun h => hτ ((term_eq_iff p p _ _).mp h).2.1)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hpq]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [Finset.sum_eq_zero, mul_zero]
    intro s _
    rw [ite_eq_right (fun h => hpq ((term_eq_iff p q _ _).mp h).1)]

lemma rowMono_support (p : PairIdx r) : ↑(rowMono p).support ⊆ Set.range (Sum.inl : _ → SVar r) := by
  classical
  intro x hx
  rcases x with x | x
  · exact ⟨x, rfl⟩
  · exfalso
    have := Finsupp.mem_support_iff.mp hx
    simp [rowMono, ind_apply_inr] at this

lemma colMono_support (q : PairIdx r) :
    ↑(colMono q).support ⊆ (Set.range (Sum.inl : _ → SVar r))ᶜ := by
  classical
  intro x hx
  rcases x with x | x
  · exfalso
    have := Finsupp.mem_support_iff.mp hx
    simp [colMono, ind_apply_inl] at this
  · rintro ⟨y, hy⟩
    exact Sum.inl_ne_inr hy

lemma det_testMatrix_ne_zero :
    (Matrix.of fun p q : PairIdx r => (sumMat K r).det.coeff (rowMono p + colMono q)).det ≠ 0 := by
  classical
  have : (Matrix.of fun p q : PairIdx r => (sumMat K r).det.coeff (rowMono p + colMono q)) =
      Matrix.diagonal fun p => ((Equiv.Perm.sign (perm p) : ℤ) : K) := by
    ext p q
    rw [Matrix.of_apply, coeff_det_sumMat, Matrix.diagonal_apply]
  rw [this, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun p _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign (perm p)) with h | h <;> simp [h]

/-- **Lemma 11 (lower bound), separated form.**  Over any field, `det (S + T)` is not a sum of
fewer than `binom (2r) r` products of a polynomial in the entries of `S` and a polynomial in the
entries of `T`. -/
theorem choose_le_of_sep_det_sumMat {w : ℕ}
    (h : Sep (Set.range (Sum.inl : _ → SVar r)) (sumMat K r).det w) : (2 * r).choose r ≤ w := by
  classical
  have := h.card_le_of_testMinor rowMono colMono rowMono_support colMono_support
    det_testMatrix_ne_zero
  rwa [card_pairIdx] at this

/-- **ROABP form.**  Over any field, an ROABP that computes `det (S + T)` and reads all entries of
`S` before all entries of `T` has width at least `binom (2r) r`. -/
theorem choose_le_width_det_sumMat {n w : ℕ} (H : Roabp K (SVar r) n w)
    (hH : H.eval = (sumMat K r).det) (m : ℕ)
    (hcut : H.order '' {k | k.val < m} = Set.range Sum.inl) : (2 * r).choose r ≤ w := by
  have := H.sep_cut m
  rw [hcut, hH] at this
  exact choose_le_of_sep_det_sumMat this

end DetOrbit
