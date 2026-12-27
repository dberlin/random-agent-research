module

public import FilteredWords.Basic

@[expose] public section

/-! # Vandermonde compression of a linear matroid (note §6, "Linearization")

A linear matroid on labels `ι` is given by columns `c : ι → (Fin r → F)` over a field `F`.
Over the rational function field `F(z) = RatFunc F` we multiply the column matrix on the left by
the `k × r` matrix `(z ^ (i * j))` with rows `1 ≤ i ≤ k` and input row indices `0 ≤ j < r`.
The compressed column of label `j` is `compressCol k c j`.

Main result (`compress_linearIndependent_iff`): for every set `S` of at most `k` labels,
the original columns on `S` are linearly independent over `F` iff the compressed columns on `S`
are linearly independent over `F(z)`.  ("No dependent set becomes independent", and no independent
set of size at most `k` becomes dependent.)

Proof of the hard direction (independent stays independent).  This replaces the note's
Cauchy–Binet expansion by the equivalent leading-term computation done after an `F`-change of
basis: write each vector `w : Fin r → F` as the polynomial `colPoly w = ∑ w_j T^j`; the compressed
column has `i`-th entry `colPoly w (z^i)`.  An `s`-dimensional span of columns contains `s` vectors
whose polynomials have pairwise distinct degrees `d_1 < ⋯ < d_s` (the degree map is injective on
coordinates, `exists_distinct_degrees`).  For these, the determinant of the first `s` compressed
rows is `∑_σ sign σ ∏_a p_a(z^{σ a + 1})`; the term for `σ` has degree `∑_a (σ a + 1) d_a`, which
by the strict rearrangement inequality is uniquely maximal at `σ = id`, so the determinant has a
nonzero leading coefficient.  This is exactly the "unique leading power with nonzero coefficient"
argument of the note (Vandermonde compression, Cheung–Kwok–Lau §3.1).
-/

namespace FilteredWords

open Polynomial Module

variable {F : Type*} [Field F]

/-! ### Column polynomials -/

/-- The polynomial `∑_j w_j T^j` of a column `w : Fin r → F`, as an `F`-linear map. -/
noncomputable def colPoly (r : ℕ) : (Fin r → F) →ₗ[F] F[X] :=
  ∑ j : Fin r, (LinearMap.proj j : (Fin r → F) →ₗ[F] F).smulRight ((X : F[X]) ^ (j : ℕ))

lemma colPoly_apply {r : ℕ} (w : Fin r → F) :
    colPoly r w = ∑ j : Fin r, w j • (X : F[X]) ^ (j : ℕ) := by
  simp [colPoly]

lemma coeff_colPoly {r : ℕ} (w : Fin r → F) (n : ℕ) :
    (colPoly r w).coeff n = if h : n < r then w ⟨n, h⟩ else 0 := by
  rw [colPoly_apply, finsetSum_coeff]
  simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      have hnb : n ≠ (b : ℕ) := fun hnb => hb (Fin.ext hnb.symm)
      simp [hnb]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hnb : n ≠ (b : ℕ) := fun hnb => h (hnb ▸ b.isLt)
    simp [hnb]

lemma colPoly_injective (r : ℕ) : Function.Injective (colPoly (F := F) r) := by
  intro w w' h
  funext j
  have := congrArg (fun p => p.coeff j) h
  simpa [coeff_colPoly] using this

lemma natDegree_colPoly_lt {r : ℕ} {w : Fin r → F} (hw : w ≠ 0) :
    (colPoly r w).natDegree < r := by
  have hp : colPoly r w ≠ 0 := by
    intro h
    exact hw (colPoly_injective r (h.trans (map_zero _).symm))
  by_contra hlt
  have := leadingCoeff_ne_zero.mpr hp
  rw [leadingCoeff, coeff_colPoly] at this
  simp [hlt] at this

/-! ### The compressed columns -/

/-- The compressed column of label `j`: its `i`-th entry (`i : Fin k`, standing for the row
`i + 1` of the note) is `∑_{j' < r} z ^ ((i+1) j') c_{j j'}` in `F(z)`. -/
noncomputable def compressCol {ι : Type*} {r : ℕ} (k : ℕ) (c : ι → Fin r → F) (j : ι) :
    Fin k → RatFunc F :=
  fun i => ∑ j' : Fin r, RatFunc.X ^ (((i : ℕ) + 1) * (j' : ℕ)) * algebraMap F (RatFunc F) (c j j')

/-- The compression as an `F`-linear map `F^r → F(z)^k`. -/
noncomputable def compressMap (r k : ℕ) : (Fin r → F) →ₗ[F] (Fin k → RatFunc F) where
  toFun w := fun i => ∑ j' : Fin r,
    RatFunc.X ^ (((i : ℕ) + 1) * (j' : ℕ)) * algebraMap F (RatFunc F) (w j')
  map_add' w w' := by
    funext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a w := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]
    ring

lemma compressCol_eq {ι : Type*} {r : ℕ} (k : ℕ) (c : ι → Fin r → F) (j : ι) :
    compressCol k c j = compressMap r k (c j) := rfl

/-- Entry `i` of the compressed column is the column polynomial evaluated at `z^(i+1)`. -/
lemma compressMap_apply_eq {r k : ℕ} (w : Fin r → F) (i : Fin k) :
    compressMap r k w i =
      algebraMap F[X] (RatFunc F) ((colPoly r w).comp (X ^ ((i : ℕ) + 1))) := by
  rw [colPoly_apply]
  simp only [compressMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Polynomial.coe_compRingHom_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_C_mul, map_mul, map_mul, coe_compRingHom_apply, coe_compRingHom_apply, C_comp,
    X_pow_comp, ← pow_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C, mul_comm]

/-! ### Distinct degrees inside a span -/

/-- An `F`-subspace `W` of `F^r` of dimension `s` contains `s` nonzero vectors whose column
polynomials have strictly increasing degrees. -/
lemma exists_distinct_degrees {r : ℕ} (W : Submodule F (Fin r → F)) :
    ∃ w : Fin (finrank F W) → (Fin r → F), (∀ a, w a ∈ W) ∧ (∀ a, w a ≠ 0) ∧
      StrictMono (fun a => (colPoly r (w a)).natDegree) := by
  classical
  set D : Finset ℕ := (Finset.range r).filter
    (fun d => ∃ w ∈ W, w ≠ 0 ∧ (colPoly r w).natDegree = d) with hD
  -- the coordinates at the degrees in `D` determine an element of `W`
  let φ : W →ₗ[F] (D → F) :=
    LinearMap.pi (fun d : D => (lcoeff F d.1) ∘ₗ (colPoly r) ∘ₗ W.subtype)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    have hx0 : (x : Fin r → F) ≠ 0 := fun h => hne (Subtype.ext h)
    have hmem : (colPoly r (x : Fin r → F)).natDegree ∈ D := by
      rw [hD, Finset.mem_filter, Finset.mem_range]
      exact ⟨natDegree_colPoly_lt hx0, x, x.2, hx0, rfl⟩
    have h1 := congrFun (LinearMap.mem_ker.mp hx) ⟨_, hmem⟩
    have hp : colPoly r (x : Fin r → F) ≠ 0 := by
      intro h
      exact hx0 (colPoly_injective r (h.trans (map_zero _).symm))
    have : (colPoly r (x : Fin r → F)).leadingCoeff = 0 := h1
    exact hp (leadingCoeff_eq_zero.mp this)
  have hcard : finrank F W ≤ D.card := by
    have := LinearMap.finrank_le_finrank_of_injective hφ
    simpa using this
  obtain ⟨E, hED, hE⟩ := Finset.exists_subset_card_eq hcard
  let d : Fin (finrank F W) ↪o ℕ := E.orderEmbOfFin hE
  have hdD : ∀ a, d a ∈ D := fun a => hED (E.orderEmbOfFin_mem hE a)
  have hex : ∀ a, ∃ w ∈ W, w ≠ 0 ∧ (colPoly r w).natDegree = d a := by
    intro a
    have := hdD a
    rw [hD, Finset.mem_filter] at this
    exact this.2
  choose w hwW hw0 hwd using hex
  refine ⟨w, hwW, hw0, ?_⟩
  intro a b hab
  simp only [hwd]
  exact d.strictMono hab

/-! ### The determinant computation -/

/-- If the nonzero polynomials `p a` (`a : Fin s`) have strictly increasing degrees, then the
`s × s` matrix with entries `p a (X^(i+1))` has nonzero determinant. -/
lemma det_comp_pow_ne_zero {s : ℕ} (p : Fin s → F[X]) (hp : ∀ a, p a ≠ 0)
    (hd : StrictMono (fun a => (p a).natDegree)) :
    (Matrix.of fun (i a : Fin s) => (p a).comp (X ^ ((i : ℕ) + 1))).det ≠ 0 := by
  classical
  set d : Fin s → ℕ := fun a => (p a).natDegree with hd_def
  have hdeg : ∀ i a : Fin s, ((p a).comp (X ^ ((i : ℕ) + 1))).natDegree = d a * ((i : ℕ) + 1) := by
    intro i a
    rw [natDegree_comp, natDegree_X_pow]
  have hlc : ∀ i a : Fin s, ((p a).comp (X ^ ((i : ℕ) + 1))).leadingCoeff = (p a).leadingCoeff := by
    intro i a
    rw [leadingCoeff_comp (by rw [natDegree_X_pow]; omega), leadingCoeff_X_pow, one_pow, mul_one]
  have hne : ∀ i a : Fin s, (p a).comp (X ^ ((i : ℕ) + 1)) ≠ 0 := by
    intro i a h
    have := hlc i a
    rw [h, leadingCoeff_zero] at this
    exact hp a (leadingCoeff_eq_zero.mp this.symm)
  -- degree of the term of a permutation
  have hterm : ∀ σ : Equiv.Perm (Fin s),
      (∏ a, (p a).comp (X ^ (((σ a : Fin s) : ℕ) + 1))).natDegree =
        ∑ a, d a * (((σ a : Fin s) : ℕ) + 1) := by
    intro σ
    rw [natDegree_prod _ _ (fun a _ => hne _ a)]
    exact Finset.sum_congr rfl fun a _ => hdeg _ a
  set N : ℕ := ∑ a, d a * ((a : ℕ) + 1) with hN
  -- strict rearrangement: every nonidentity permutation gives a strictly smaller degree
  have hlt : ∀ σ : Equiv.Perm (Fin s), σ ≠ 1 → ∑ a, d a * (((σ a : Fin s) : ℕ) + 1) < N := by
    intro σ hσ
    have hmono : Monovary d (fun a : Fin s => (a : ℕ) + 1) := by
      intro i j hij
      have : i < j := by
        have : (i : ℕ) < j := by simp only at hij; omega
        exact this
      exact (hd this).le
    have := (hmono.sum_mul_comp_perm_lt_sum_mul_iff (σ := σ)).mpr ?_
    · simpa using this
    intro hmv
    apply hσ
    have hsm : StrictMono σ := by
      intro i j hij
      by_contra hle
      have hle' : σ j < σ i := by
        rcases (not_lt.mp hle).lt_or_eq with h | h
        · exact h
        · exact absurd (σ.injective h) (ne_of_gt hij)
      have h1 : ((fun a : Fin s => (a : ℕ) + 1) ∘ σ) j < ((fun a : Fin s => (a : ℕ) + 1) ∘ σ) i := by
        have : ((σ j : Fin s) : ℕ) < σ i := hle'
        show ((σ j : Fin s) : ℕ) + 1 < (σ i : ℕ) + 1
        omega
      have := hmv h1
      exact absurd (hd hij) (not_lt.mpr this)
    ext x
    simp [congrFun hsm.eq_id x]
  intro hdet
  have hcoeff := congrArg (fun q : F[X] => q.coeff N) hdet
  simp only [Matrix.det_apply, Matrix.of_apply, finsetSum_coeff, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin s))] at hcoeff
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq] at hcoeff
    have hN' : (∏ a, (p a).comp (X ^ ((a : ℕ) + 1))).natDegree = N := by
      simpa using hterm 1
    rw [← hN', ← leadingCoeff, leadingCoeff_prod] at hcoeff
    refine (Finset.prod_ne_zero_iff.mpr fun a _ => ?_) hcoeff
    rw [hlc]
    exact leadingCoeff_ne_zero.mpr (hp a)
  · intro σ _ hσ
    rw [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_natDegree_lt, smul_zero]
    rw [hterm σ]
    exact hlt σ hσ
  · simp

/-! ### Main theorem -/

/-- Hard direction for an arbitrary finite family: `F`-independent columns, at most `k` of them,
stay independent over `F(z)` after compression. -/
theorem compress_linearIndependent_of {α : Type*} [Fintype α] {r k : ℕ} {v : α → Fin r → F}
    (hk : Fintype.card α ≤ k) (hv : LinearIndependent F v) :
    LinearIndependent (RatFunc F) (fun a => compressMap r k (v a)) := by
  classical
  set W : Submodule F (Fin r → F) := Submodule.span F (Set.range v) with hW
  have hWdim : finrank F W = Fintype.card α := finrank_span_eq_card hv
  obtain ⟨w, hwW, hw0, hwd⟩ := exists_distinct_degrees W
  have hsk : finrank F W ≤ k := hWdim ▸ hk
  -- the compressed `w` are independent (look at the first `s` rows)
  let M : Matrix (Fin (finrank F W)) (Fin (finrank F W)) F[X] :=
    Matrix.of fun (i a : Fin (finrank F W)) => (colPoly r (w a)).comp (X ^ ((i : ℕ) + 1))
  have hpne : ∀ a, colPoly r (w a) ≠ 0 := fun a h =>
    hw0 a (colPoly_injective r (h.trans (map_zero _).symm))
  have hMdet : M.det ≠ 0 := det_comp_pow_ne_zero _ hpne hwd
  have hMKdet : (M.map (algebraMap F[X] (RatFunc F))).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro h
    exact hMdet (RatFunc.algebraMap_injective F (h.trans (map_zero _).symm))
  have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hMKdet
  let restr : (Fin k → RatFunc F) →ₗ[RatFunc F] (Fin (finrank F W) → RatFunc F) :=
    LinearMap.funLeft (RatFunc F) (RatFunc F) (Fin.castLE hsk)
  have hw_ind : LinearIndependent (RatFunc F) (fun a => compressMap r k (w a)) := by
    refine LinearIndependent.of_comp restr ?_
    convert hcols using 1
    funext a i
    simp [restr, M, Matrix.col, compressMap_apply_eq]
  -- the compressed `w` lie in the `F(z)`-span of the compressed `v`
  set U : Submodule (RatFunc F) (Fin k → RatFunc F) :=
    Submodule.span (RatFunc F) (Set.range fun a => compressMap r k (v a)) with hU
  have hmem : ∀ a, compressMap r k (w a) ∈ U := by
    intro a
    have h1 : compressMap r k (w a) ∈ W.map (compressMap r k) := Submodule.mem_map_of_mem (hwW a)
    rw [hW, Submodule.map_span, ← Set.range_comp] at h1
    exact Submodule.span_le_restrictScalars F (RatFunc F) _ h1
  have hge : finrank F W ≤ finrank (RatFunc F) U := by
    have hind : LinearIndependent (RatFunc F) (fun a => (⟨_, hmem a⟩ : U)) :=
      LinearIndependent.of_comp U.subtype hw_ind
    simpa using hind.fintype_card_le_finrank
  have hle : finrank (RatFunc F) U ≤ Fintype.card α := finrank_range_le_card _
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card α = finrank (RatFunc F) U
  omega

/-- Easy direction: compression is `F`-linear, so a dependent set stays dependent. -/
theorem linearIndependent_of_compress {α : Type*} {r k : ℕ} {v : α → Fin r → F}
    (h : LinearIndependent (RatFunc F) (fun a => compressMap r k (v a))) :
    LinearIndependent F v := by
  have hF : LinearIndependent F (fun a => compressMap r k (v a)) :=
    h.restrict_scalars' F
  exact LinearIndependent.of_comp (compressMap r k) hF

/-- **Vandermonde compression** (note §6, "Linearization"). For every set `S` of at most `k`
labels, the columns on `S` are independent over `F` iff the compressed columns are independent
over `F(z)`. -/
theorem compress_linearIndependent_iff {ι : Type*} {r k : ℕ} (c : ι → Fin r → F)
    (S : Finset ι) (hS : S.card ≤ k) :
    LinearIndependent F (fun s : S => c s) ↔
      LinearIndependent (RatFunc F) (fun s : S => compressCol k c s) := by
  refine ⟨fun h => ?_, fun h => linearIndependent_of_compress h⟩
  exact compress_linearIndependent_of (by simpa using hS) h

/-- The empty set (`⋀^0`): trivially independent on both sides. -/
theorem compress_linearIndependent_empty {ι : Type*} {r k : ℕ} (c : ι → Fin r → F) :
    LinearIndependent F (fun s : (∅ : Finset ι) => c s) ∧
      LinearIndependent (RatFunc F) (fun s : (∅ : Finset ι) => compressCol k c s) :=
  ⟨linearIndependent_empty_type, linearIndependent_empty_type⟩

end FilteredWords
