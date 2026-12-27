module

public import Mathlib
public import Basic
public import CutDef
public import Rank
public import Scan
public import Orbit
public import Sharp
public import Band

@[expose] public section

/-!
# Border width (Theorem `th:border` of the paper)

Over an algebraically closed field `K`, `Det_d` is not in the Zariski closure, inside the space
`𝓟_D` of polynomials of degree at most `D` (`D ≥ d`), of the set `W` of polynomials of degree at
most `D` lying in the affine orbit of an ROABP of width less than
`max (binom (2r) r) (B_{⌊d/2⌋})`.

## The one external ingredient

The proof uses the main theorem of elimination theory for a product of Grassmannians
(Shafarevich, *Basic Algebraic Geometry 1*, Ch. 1 §5.2 Thm. 3, together with the fact that
Grassmannians and their products are projective varieties, Ch. 1 §4.1 and §5.1).  Mathlib does
not contain it in a usable concrete form, so it enters as the explicit hypothesis
`GrassmannElimination K`, a `Prop` passed as an argument to the main theorem (never an axiom).
It is stated in the concrete chart form of the classical theorem:

* a point of `A^M × Gr(h_1, ι → K) × ⋯ × Gr(h_k, ι → K)` is a coefficient vector `c : M → K`
  and a family of subspaces `U a` of `ι → K` with `dim U a = h a`;
* the standard affine charts of `Gr(h, ι → K)` are indexed by injections `e : Fin h ↪ ι`; the
  chart consists of the column spans of the `ι × h` matrices `Y` whose rows `e i` form the
  identity matrix (each such span has dimension `h`, every `h`-dimensional subspace lies in some
  chart, and the entries of `Y` outside the rows `e i` are the affine chart coordinates);
* a set `𝓘` (given by a predicate `P c U`) is closed if on every product of charts it is the
  common zero set of polynomials in the coordinates `c` and the matrix entries;
* the theorem: the projection `{c | ∃ U, (∀ a, dim U a = h a) ∧ P c U}` of a closed set is
  closed in `A^M`, i.e. it is the common zero set of a set of polynomials in `c`.

## Structure of this file

* `IsZeroSet` (Zariski closed subsets of `P → K`) and its closure properties: intersections,
  preimages under polynomial maps (`IsZeroSet.comp`), and the universal quantifier over a
  parameter (`isZeroSet_forall`, over an infinite field).
* `isZeroSet_sep`: if the coefficients of `g` are polynomials in parameters, then "`g` is a sum of
  at most `w` separated products" is a Zariski closed condition on the parameters
  (Lemma `le:rank`(d)), via the test minors `exists_testMinor_of_not_sep` and
  `Sep.card_le_of_testMinor`.
* `isZeroSet_cutLE_span`, `chart_cutLE`: `R_f(span A, span B) ≤ w` is Zariski closed in the
  coefficients of `f` and the entries of the matrices `A`, `B`; in particular it is closed on
  every product of charts of Grassmannians.  These are reusable for any system of subspaces
  (the Pfaffian border uses nested systems of six spaces).
* `cut_of_mem_borderW` (`W ⊆ 𝓙`), `not_cutLE_det` (`Det_d ∉ 𝓙`) and the main theorem `border`.
-/

universe u

namespace DetOrbit

open MvPolynomial Module
open scoped Matrix

/-! ### Zariski closed subsets of `P → K` -/

section ZeroSet

variable {K : Type*} [Field K]

/-- `s` is a Zariski closed subset of `P → K`: it is the common zero set of a set of
polynomials in the coordinates `P`. -/
def IsZeroSet {P : Type*} (s : (P → K) → Prop) : Prop :=
  ∃ T : Set (MvPolynomial P K), ∀ x, s x ↔ ∀ q ∈ T, eval x q = 0

theorem IsZeroSet.congr {P : Type*} {s t : (P → K) → Prop} (hs : IsZeroSet s)
    (h : ∀ x, s x ↔ t x) : IsZeroSet t := by
  obtain ⟨T, hT⟩ := hs
  exact ⟨T, fun x => (h x).symm.trans (hT x)⟩

/-- Intersections of Zariski closed sets are Zariski closed. -/
theorem IsZeroSet.iInter {P α : Type*} {s : α → (P → K) → Prop} (h : ∀ i, IsZeroSet (s i)) :
    IsZeroSet fun x => ∀ i, s i x := by
  choose T hT using h
  refine ⟨⋃ i, T i, fun x => ?_⟩
  simp only [Set.mem_iUnion]
  constructor
  · rintro hx q ⟨i, hq⟩
    exact (hT i x).1 (hx i) q hq
  · intro hx i
    exact (hT i x).2 fun q hq => hx q ⟨i, hq⟩

/-- Binary intersections of Zariski closed sets are Zariski closed. -/
theorem IsZeroSet.and {P : Type*} {s t : (P → K) → Prop} (hs : IsZeroSet s) (ht : IsZeroSet t) :
    IsZeroSet fun x => s x ∧ t x := by
  obtain ⟨T, hT⟩ := hs
  obtain ⟨T', hT'⟩ := ht
  refine ⟨T ∪ T', fun x => ?_⟩
  show (s x ∧ t x) ↔ _
  rw [hT, hT']
  constructor
  · rintro ⟨h1, h2⟩ q (hq | hq)
    exacts [h1 q hq, h2 q hq]
  · intro h
    exact ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩

/-- Preimages of Zariski closed sets under polynomial maps are Zariski closed. -/
theorem IsZeroSet.comp {P P' : Type*} {s : (P → K) → Prop} (hs : IsZeroSet s)
    (g : P → MvPolynomial P' K) : IsZeroSet fun y => s fun p => eval y (g p) := by
  obtain ⟨T, hT⟩ := hs
  refine ⟨bind₁ g '' T, fun y => ?_⟩
  show s (fun p => eval y (g p)) ↔ _
  rw [hT]
  have key : ∀ q, eval y (bind₁ g q) = eval (fun p => eval y (g p)) q := fun q =>
    eval₂Hom_bind₁ (RingHom.id K) y g q
  constructor
  · rintro h _ ⟨q, hq, rfl⟩
    rw [key]
    exact h q hq
  · intro h q hq
    rw [← key]
    exact h _ ⟨q, hq, rfl⟩

/-- **Universal quantification over a parameter** (over an infinite field).  If a condition on
`(z, p)` is Zariski closed, then so is the condition "for all `z`" on `p`: a polynomial in `z`
whose coefficients are polynomials in `p` vanishes for all `z` iff all its coefficients
vanish. -/
theorem isZeroSet_forall [Infinite K] {Q P : Type*} {φ : (Q → K) → (P → K) → Prop}
    (h : ∃ T : Set (MvPolynomial (Q ⊕ P) K), ∀ z p, φ z p ↔ ∀ q ∈ T, eval (Sum.elim z p) q = 0) :
    IsZeroSet fun p => ∀ z, φ z p := by
  obtain ⟨T, hT⟩ := h
  refine ⟨{r | ∃ q ∈ T, ∃ μ, r = (sumRingEquiv K Q P q).coeff μ}, fun p => ?_⟩
  have key : ∀ q z, eval (Sum.elim z p) q = eval z (map (eval p) (sumRingEquiv K Q P q)) := by
    intro q z
    induction q using MvPolynomial.induction_on with
    | C a => simp [sumRingEquiv_C]
    | add q r hq hr => simp only [map_add, hq, hr]
    | mul_X q s hq =>
      rcases s with s | s
      · simp [map_mul, hq, sumRingEquiv_X_inl]
      · simp [map_mul, hq, sumRingEquiv_X_inr]
  constructor
  · rintro hp r ⟨q, hq, μ, rfl⟩
    have h0 : map (eval p) (sumRingEquiv K Q P q) = 0 := MvPolynomial.funext fun z => by
      rw [← key, map_zero]
      exact (hT z p).1 (hp z) q hq
    have := congrArg (fun F : MvPolynomial Q K => F.coeff μ) h0
    simpa [coeff_map] using this
  · intro hp z
    refine (hT z p).2 fun q hq => ?_
    rw [key]
    have : map (eval p) (sumRingEquiv K Q P q) = 0 := by
      ext μ
      simpa [coeff_map] using hp _ ⟨q, hq, μ, rfl⟩
    rw [this, map_zero]

/-- **Lemma `le:rank`(d).**  If the coefficients of `G` are polynomials in parameters `p`, then
the set of parameter values at which the specialization of `G` is a sum of at most `w` separated
products across `S | Sᶜ` is Zariski closed: it is cut out by all `(w+1)`-minors of the generic
coefficient matrix. -/
theorem isZeroSet_sep {P τ : Type*} (S : Set τ) (G : MvPolynomial τ (MvPolynomial P K)) (w : ℕ) :
    IsZeroSet fun p => Sep S (map (eval p) G) w := by
  classical
  refine ⟨{q | ∃ μ ν : Fin (w + 1) → τ →₀ ℕ, (∀ i, ↑(μ i).support ⊆ S) ∧
      (∀ j, ↑(ν j).support ⊆ Sᶜ) ∧ q = (Matrix.of fun i j => G.coeff (μ i + ν j)).det},
    fun p => ?_⟩
  have key : ∀ μ ν : Fin (w + 1) → τ →₀ ℕ,
      eval p (Matrix.of fun i j => G.coeff (μ i + ν j)).det =
        (Matrix.of fun i j => (map (eval p) G).coeff (μ i + ν j)).det := by
    intro μ ν
    rw [RingHom.map_det]
    congr 1
  constructor
  · rintro hsep q ⟨μ, ν, hμ, hν, rfl⟩
    rw [key]
    by_contra hne
    have := hsep.card_le_of_testMinor μ ν hμ hν hne
    simp at this
  · intro h
    by_contra hns
    obtain ⟨μ, ν, hμ, hν, hdet⟩ := exists_testMinor_of_not_sep hns
    exact hdet (by rw [← key]; exact h _ ⟨μ, ν, hμ, hν, rfl⟩)

end ZeroSet

/-! ### The cut-rank condition is Zariski closed -/

section CutClosed

variable {K : Type*} [Field K] {M ι : Type*} [Fintype M]

/-- The polynomial with coefficient vector `c`, the coordinate `m ∈ M` being the coefficient of
the monomial `mon m`. -/
noncomputable def polyOf (mon : M → ι →₀ ℕ) (c : M → K) : MvPolynomial ι K :=
  ∑ m, monomial (mon m) (c m)

variable (M ι) in
/-- The parameters of the generic restriction: a translation `Z : ι → K`, a coefficient vector
`c : M → K` and two families of vectors `A : Fin m → ι → K`, `B : Fin m' → ι → K`. -/
abbrev RestrPar (m m' : ℕ) := ι ⊕ (M ⊕ ((Fin m × ι) ⊕ (Fin m' × ι)))

/-- The generic affine substitution `x ↦ Z_x + Σ_i a_i A_{i,x} + Σ_j b_j B_{j,x}`, with the
entries of `Z`, `A`, `B` as parameters. -/
noncomputable def genSubst (m m' : ℕ) (x : ι) :
    MvPolynomial (Fin m ⊕ Fin m') (MvPolynomial (RestrPar M ι m m') K) :=
  C (X (Sum.inl x)) + ∑ i, C (X (Sum.inr (Sum.inr (Sum.inl (i, x))))) * X (Sum.inl i) +
    ∑ j, C (X (Sum.inr (Sum.inr (Sum.inr (j, x))))) * X (Sum.inr j)

/-- The generic restriction `f (Z + Σ_i a_i A_i + Σ_j b_j B_j)` of the generic polynomial
`f = Σ_μ c_μ x^{mon μ}`: a polynomial in `a, b` whose coefficients are polynomials in the
parameters `Z, c, A, B`. -/
noncomputable def genRestr (mon : M → ι →₀ ℕ) (m m' : ℕ) :
    MvPolynomial (Fin m ⊕ Fin m') (MvPolynomial (RestrPar M ι m m') K) :=
  ∑ μ, C (X (Sum.inr (Sum.inl μ))) * (mon μ).prod fun x e => genSubst (K := K) (M := M) m m' x ^ e

/-- Specializing the generic restriction gives the restriction. -/
theorem map_genRestr (mon : M → ι →₀ ℕ) (m m' : ℕ) (x : RestrPar M ι m m' → K) :
    map (eval x) (genRestr mon m m') =
      restr (polyOf mon fun μ => x (Sum.inr (Sum.inl μ))) (fun y => x (Sum.inl y))
        (fun i y => x (Sum.inr (Sum.inr (Sum.inl (i, y)))))
        (fun j y => x (Sum.inr (Sum.inr (Sum.inr (j, y))))) := by
  rw [genRestr, restr, polyOf, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [aeval_monomial, map_mul, map_finsuppProd]
  simp only [map_pow, genSubst, map_add, map_sum, map_mul, map_C, map_X, eval_X,
    algebraMap_eq]

/-- **The cut-rank condition is Zariski closed** (the closedness step of the proof of
Theorem `th:border`).  Over an infinite field, the set of `(c, A, B)` such that the polynomial
`f` with coefficient vector `c` satisfies `R_f(span A, span B) ≤ w` is the common zero set of
polynomials in the entries of `c`, `A` and `B`. -/
theorem isZeroSet_cutLE_span [Infinite K] (mon : M → ι →₀ ℕ) (m m' w : ℕ) :
    IsZeroSet fun y : M ⊕ ((Fin m × ι) ⊕ (Fin m' × ι)) → K =>
      CutLE (polyOf mon fun μ => y (Sum.inl μ))
        (Submodule.span K (Set.range fun i x => y (Sum.inr (Sum.inl (i, x)))))
        (Submodule.span K (Set.range fun j x => y (Sum.inr (Sum.inr (j, x))))) w := by
  have hforall : IsZeroSet fun y : M ⊕ ((Fin m × ι) ⊕ (Fin m' × ι)) → K =>
      ∀ Z : ι → K, Sep (Set.range Sum.inl) (restr (polyOf mon fun μ => y (Sum.inl μ)) Z
        (fun i x => y (Sum.inr (Sum.inl (i, x)))) (fun j x => y (Sum.inr (Sum.inr (j, x))))) w := by
    refine isZeroSet_forall ?_
    obtain ⟨T, hT⟩ := isZeroSet_sep (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin m'))
      (genRestr (K := K) mon m m') w
    refine ⟨T, fun z p => ?_⟩
    rw [← hT]
    show _ ↔ Sep (Set.range Sum.inl) (map (eval (Sum.elim z p)) (genRestr mon m m')) w
    rw [map_genRestr]
    rfl
  refine hforall.congr fun y => ⟨fun h => cutLE_of_spanning _ _ rfl rfl h,
    fun h Z => h Z _ _ _ _ (fun i => Submodule.subset_span ⟨i, rfl⟩)
      (fun j => Submodule.subset_span ⟨j, rfl⟩)⟩

/-- The span of the columns of an `ι × h` matrix: the point of `Gr(h, ι → K)` given by a chart
matrix. -/
def chartSpan {k : ℕ} {h : Fin k → ℕ} (Y : (a : Fin k) → ι → Fin (h a) → K) (a : Fin k) :
    Submodule K (ι → K) :=
  Submodule.span K (Set.range fun j x => Y a x j)

/-- The coordinates of a point `(c, Y)` of `A^M × ∏_a (ι × h a matrices)`. -/
def chartPt {k : ℕ} {h : Fin k → ℕ} (c : M → K) (Y : (a : Fin k) → ι → Fin (h a) → K) :
    M ⊕ (Σ a : Fin k, ι × Fin (h a)) → K :=
  Sum.elim c fun s => Y s.1 s.2.1 s.2.2

/-- **The cut-rank condition is closed in charts.**  For a system of `k` subspaces given by
matrices `Y a` (in particular on every product of standard charts of Grassmannians) and two
indices `a, b`, the condition `R_f(U_a, U_b) ≤ w` on the coefficient vector `c` of `f` and the
matrices `Y` is the common zero set of polynomials in `c` and the entries of the `Y a`. -/
theorem chart_cutLE [Infinite K] (mon : M → ι →₀ ℕ) {k : ℕ} (h : Fin k → ℕ) (a b : Fin k)
    (w : ℕ) :
    ∃ T : Set (MvPolynomial (M ⊕ Σ a : Fin k, ι × Fin (h a)) K),
      ∀ (c : M → K) (Y : (a : Fin k) → ι → Fin (h a) → K),
        CutLE (polyOf mon c) (chartSpan Y a) (chartSpan Y b) w ↔
          ∀ q ∈ T, eval (chartPt c Y) q = 0 := by
  let g : M ⊕ ((Fin (h a) × ι) ⊕ (Fin (h b) × ι)) → MvPolynomial (M ⊕ Σ a : Fin k, ι × Fin (h a)) K :=
    Sum.elim (fun μ => X (Sum.inl μ))
      (Sum.elim (fun p => X (Sum.inr ⟨a, p.2, p.1⟩)) (fun p => X (Sum.inr ⟨b, p.2, p.1⟩)))
  obtain ⟨T, hT⟩ := (isZeroSet_cutLE_span (K := K) mon (h a) (h b) w).comp g
  refine ⟨T, fun c Y => ?_⟩
  have := hT (chartPt c Y)
  simpa only [g, chartPt, chartSpan, eval_X, Sum.elim_inl, Sum.elim_inr] using this

end CutClosed

/-! ### The main theorem of elimination theory, as a hypothesis -/

/-- **The main theorem of elimination theory for products of Grassmannians**, in concrete chart
form (Shafarevich, *Basic Algebraic Geometry 1*, Ch. 1 §5.2, Theorem 3: for a projective
variety `X` and any variety `Y`, the projection `X × Y → Y` maps closed sets to closed sets;
applied with `X = Gr(h_1, N) × ⋯ × Gr(h_k, N)`, projective by Ch. 1 §4.1 (Plücker embedding)
and §5.1 (Segre embedding), and `Y = A^M`).

Data: finite types `M` (coordinates of `A^M`) and `ι` (so `N = |ι|`), dimensions
`h : Fin k → ℕ`, and a predicate `P c U` on `c : M → K` and `U : Fin k → Submodule K (ι → K)`,
which describes the set `𝓘 = {(c, U) | (∀ a, dim U a = h a) ∧ P c U}` of
`A^M × ∏_a Gr(h a, ι → K)`.

Hypothesis (`𝓘` is closed): for every choice of standard charts, given by injections
`e a : Fin (h a) ↪ ι`, there is a set `T` of polynomials in the coordinates `c` and the matrix
entries `Y a x j` such that for all `c` and all matrices `Y` whose rows `e a i` form the identity
matrix (the points of the chart; the other entries are the affine chart coordinates), `P c` holds
at the column spans of the `Y a` iff all polynomials of `T` vanish at `(c, Y)`.  The standard
charts cover the product of Grassmannians, so this says exactly that `𝓘` is Zariski closed.

Conclusion: the projection `{c | ∃ U, (∀ a, dim U a = h a) ∧ P c U}` is Zariski closed in
`A^M`, i.e. it is the common zero set of a set of polynomials in `c`.

This is a true classical theorem for every algebraically closed field `K`; it is used only as an
explicit hypothesis (never as an axiom) of `border`. -/
def GrassmannElimination (K : Type u) [Field K] [IsAlgClosed K] : Prop :=
  ∀ (M ι : Type) [Fintype M] [Fintype ι] (k : ℕ) (h : Fin k → ℕ)
    (P : (M → K) → (Fin k → Submodule K (ι → K)) → Prop),
    (∀ e : (a : Fin k) → Fin (h a) ↪ ι,
      ∃ T : Set (MvPolynomial (M ⊕ Σ a : Fin k, ι × Fin (h a)) K),
        ∀ (c : M → K) (Y : (a : Fin k) → ι → Fin (h a) → K),
          (∀ a i j, Y a (e a i) j = if i = j then 1 else 0) →
          (P c (chartSpan Y) ↔ ∀ q ∈ T, eval (chartPt c Y) q = 0)) →
    IsZeroSet fun c : M → K =>
      ∃ U : Fin k → Submodule K (ι → K), (∀ a, finrank K (U a) = h a) ∧ P c U

/-! ### Coefficient vectors of polynomials of degree at most `D` -/

section Coeffs

variable {K : Type*} [Field K] {ι : Type*}

/-- The monomials of total degree at most `D`: the coordinates of `𝓟_D`. -/
abbrev Mon (ι : Type*) (D : ℕ) : Type _ := ↥{μ : ι →₀ ℕ | μ.degree ≤ D}

noncomputable instance [Finite ι] (D : ℕ) : Fintype (Mon ι D) :=
  (Finsupp.finite_of_degree_le D).fintype

/-- The coefficient vector of `f` in `𝓟_D`. -/
def coeffs (D : ℕ) (f : MvPolynomial ι K) : Mon ι D → K := fun μ => f.coeff μ.1

/-- A polynomial of degree at most `D` is recovered from its coefficient vector. -/
theorem polyOf_coeffs [Finite ι] {D : ℕ} {f : MvPolynomial ι K} (hf : f.totalDegree ≤ D) :
    polyOf (fun μ : Mon ι D => μ.1) (coeffs D f) = f := by
  classical
  have hS : ∀ x, x ∈ (Finsupp.finite_of_degree_le (σ := ι) D).toFinset ↔
      x ∈ {μ : ι →₀ ℕ | μ.degree ≤ D} := fun x => Set.Finite.mem_toFinset _
  show ∑ μ : Mon ι D, monomial μ.1 (f.coeff μ.1) = f
  rw [← Finset.sum_subtype _ hS (fun μ => monomial μ (f.coeff μ))]
  conv_rhs => rw [f.as_sum]
  symm
  refine Finset.sum_subset (fun μ hμ => ?_) (fun μ _ hμ => ?_)
  · rw [hS, Set.mem_ofPred_eq]
    refine le_trans ?_ (le_trans (le_totalDegree hμ) hf)
    rw [Finsupp.degree_apply]
    rfl
  · rw [notMem_support_iff.mp hμ, monomial_zero]

/-- `Det_d` is homogeneous of degree `d`. -/
theorem detPoly_isHomogeneous (d : ℕ) : (detPoly K d).IsHomogeneous d := by
  classical
  rw [detPoly, Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod : IsHomogeneous
      (∏ j, (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin d × Fin d) K)) (σ j) j)
      (∑ _j : Fin d, 1) :=
    IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X K _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hprod
  intro μ hμ
  apply hprod
  contrapose hμ
  rw [Units.smul_def, coeff_smul, hμ, smul_zero]

end Coeffs

/-! ### Restrictions to families indexed by finite types -/

section RestrI

variable {K : Type*} [Field K] {ι : Type*}

/-- `f (Z + Σ_i a_i A_i + Σ_j b_j B_j)` in the variables `α ⊕ β`, for families indexed by
arbitrary finite types. -/
noncomputable def restrI (f : MvPolynomial ι K) (Z : ι → K) {α β : Type*} [Fintype α]
    [Fintype β] (A : α → ι → K) (B : β → ι → K) : MvPolynomial (α ⊕ β) K :=
  aeval (fun x => C (Z x) + ∑ i, C (A i x) * X (Sum.inl i) + ∑ j, C (B j x) * X (Sum.inr j)) f

/-- `CutLE` tested on families indexed by arbitrary finite types. -/
theorem CutLE.sep_restrI {f : MvPolynomial ι K} {U V : Submodule K (ι → K)} {w : ℕ}
    (h : CutLE f U V w) (Z : ι → K) {α β : Type*} [Fintype α] [Fintype β] (A : α → ι → K)
    (B : β → ι → K) (hA : ∀ i, A i ∈ U) (hB : ∀ j, B j ∈ V) :
    Sep (Set.range Sum.inl) (restrI f Z A B) w := by
  classical
  let eA := Fintype.equivFin α
  let eB := Fintype.equivFin β
  have h1 := h Z _ _ (fun i => A (eA.symm i)) (fun j => B (eB.symm j)) (fun i => hA _)
    (fun j => hB _)
  let φ : Fin (Fintype.card α) ⊕ Fin (Fintype.card β) → MvPolynomial (α ⊕ β) K :=
    Sum.elim (fun i => X (Sum.inl (eA.symm i))) (fun j => X (Sum.inr (eB.symm j)))
  have h2 := h1.aeval φ (S' := Set.range Sum.inl) ?_ ?_
  · convert h2 using 1
    rw [restr, restrI, aeval_aeval']
    refine congrArg (fun g => aeval g f) (funext fun x => ?_)
    simp only [map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, φ, Sum.elim_inl,
      Sum.elim_inr]
    congr 2
    · exact (Equiv.sum_comp eA.symm (fun i => C (A i x) * X (Sum.inl i))).symm
    · exact (Equiv.sum_comp eB.symm (fun j => C (B j x) * X (Sum.inr j))).symm
  · rintro _ ⟨i, rfl⟩
    exact X_mem_supported.mpr ⟨_, rfl⟩
  · rintro s hs
    rcases s with i | j
    · exact absurd ⟨i, rfl⟩ hs
    · exact X_mem_supported.mpr (by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h)

end RestrI

/-! ### `Det_d` is not in the projection -/

section DetSide

variable {K : Type*} [Field K]

/-- `d × d` matrices as functions on the cells `Fin d × Fin d`. -/
def matCells (K : Type*) [Field K] (d : ℕ) : Matrix (Fin d) (Fin d) K ≃ₗ[K] (Fin d × Fin d → K) where
  toFun M c := M c.1 c.2
  invFun v := Matrix.of fun i j => v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem matCells_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) K) (c : Fin d × Fin d) :
    matCells K d M c = M c.1 c.2 := rfl

theorem finrank_comap_matCells {d : ℕ} (U : Submodule K (Fin d × Fin d → K)) :
    finrank K (U.comap (matCells K d).toLinearMap) = finrank K U := by
  rw [Submodule.comap_equiv_eq_map_symm]
  exact LinearEquiv.finrank_map_eq _ _

/-- The bridge from `CutLE` (on functions on cells) to `CutRankLE` (on matrices, tested on
`r × r` families), the form used by Proposition `pr:elementary`. -/
theorem cutRankLE_of_cutLE {d r w : ℕ} {U V : Submodule K (Fin d × Fin d → K)}
    (h : CutLE (detPoly K d) U V w) :
    CutRankLE (U.comap (matCells K d).toLinearMap) (V.comap (matCells K d).toLinearMap) r w := by
  intro Z A B hA hB
  have := h.sep_restrI (matCells K d Z) (fun c => matCells K d (A c))
    (fun c => matCells K d (B c)) hA hB
  convert this using 2
  rw [restrI, detPoly, AlgHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp [Matrix.add_apply, Matrix.sum_apply, mul_comm]

/-- The width bound of Theorem `th:main`: `max (binom (2r) r) (B_{⌊d/2⌋})` with
`r = d - ⌊√⌈d²/2⌉⌋`. -/
def borderBound (d : ℕ) : ℕ :=
  max ((2 * (d - Nat.sqrt ((d * d + 1) / 2))).choose (d - Nat.sqrt ((d * d + 1) / 2))) (B (d / 2))

/-- **`Det_d ∉ 𝓙`.**  Over an infinite field, for all subspaces `U, V` of dimension
`h = ⌊d²/2⌋`, `R_{Det_d}(U, V) ≥ max (binom (2r) r) (B_{⌊d/2⌋})` (Proposition `pr:elementary` and
Theorem `th:sharp`), so `R_{Det_d}(U, V) ≤ max(…) - 1` fails. -/
theorem not_cutLE_det [Infinite K] {d : ℕ} (hd : 2 ≤ d) {U V : Submodule K (Fin d × Fin d → K)}
    (hU : finrank K U = d * d / 2) (hV : finrank K V = d * d / 2) :
    ¬ CutLE (detPoly K d) U V (borderBound d - 1) := by
  intro h
  obtain ⟨hr1, hrd, hT⟩ := elementary_r_spec hd
  have h2 : 2 * (d / 2) ≤ d := by omega
  have hdt : d * (d / 2) ≤ d * d / 2 := by
    refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
    calc d * (d / 2) * 2 = d * (2 * (d / 2)) := by ring
      _ ≤ d * d := Nat.mul_le_mul_left _ h2
  have hs := sharp (by omega) h2 (by omega) (by rw [hU]; exact hdt) (by rw [hV]; exact hdt) h
  have hlt : (d - Nat.sqrt ((d * d + 1) / 2) - 1) * (2 * d - (d - Nat.sqrt ((d * d + 1) / 2)) + 1)
      < d * d / 2 := by
    refine Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by norm_num)).mpr ?_)
    linarith
  have he := choose_le_of_cutRankLE hr1 hrd (by rw [finrank_comap_matCells, hU]; exact hlt)
    (by rw [finrank_comap_matCells, hV]; exact hlt) (cutRankLE_of_cutLE h)
  have hB1 : 1 ≤ B (d / 2) := le_trans Nat.one_le_two_pow (two_pow_le_B _)
  have hm : B (d / 2) ≤ borderBound d := le_max_right _ _
  have hm2 : borderBound d ≤ borderBound d - 1 := max_le he hs
  omega

end DetSide

/-! ### `W ⊆ 𝓙` -/

section WSide

variable {K : Type*} [Field K]

/-- A subspace of dimension at least `n` contains a subspace of dimension `n`. -/
theorem exists_le_finrank_eq {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {V' : Submodule K E} {n : ℕ} (hn : n ≤ finrank K V') : ∃ V ≤ V', finrank K V = n := by
  let b := Module.finBasis K V'
  let v : Fin n → E := fun j => (b (Fin.castLE hn j) : E)
  have hli : LinearIndependent K v :=
    (b.linearIndependent.comp _ (Fin.castLE_injective hn)).map' V'.subtype V'.ker_subtype
  refine ⟨Submodule.span K (Set.range v), Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (b _).2
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Inverting the affine change of variables: if `g = f(Ax + b)` with `A` invertible, then
`f = g(A⁻¹x - A⁻¹b)`. -/
theorem aeval_affine_inv {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ K)
    (hA : IsUnit A) (b : σ → K) (g : MvPolynomial σ K) :
    aeval (fun x => C ((-(A⁻¹ *ᵥ b)) x) + ∑ s, C (A⁻¹ x s) * X s)
      (aeval (fun s => ∑ t, C (A s t) * X t + C (b s)) g) = g := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [aeval_aeval']
  conv_rhs => rw [← aeval_X_left_apply g]
  refine congrArg (fun φ => aeval φ g) (funext fun s => ?_)
  have h1 : ∀ u, ∑ t, A s t * A⁻¹ t u = if s = u then 1 else 0 := fun u => by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv A hdet) s) u
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have h2 : ∑ t, A s t * (-(A⁻¹ *ᵥ b)) t = - b s := by
    have := congrFun (show A *ᵥ (-(A⁻¹ *ᵥ b)) = -b by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mulVec]) s
    simpa [Matrix.mulVec, dotProduct] using this
  simp only [map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
  have h3 : ∑ t, C (A s t) * (C ((-(A⁻¹ *ᵥ b)) t) + ∑ u, C (A⁻¹ t u) * X u) =
      C (∑ t, A s t * (-(A⁻¹ *ᵥ b)) t) +
        ∑ u, C (∑ t, A s t * A⁻¹ t u) * (X u : MvPolynomial σ K) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, map_sum, map_mul,
      Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => by ring
  rw [h3, h2, Finset.sum_congr rfl fun u _ => by rw [h1 u]]
  simp [apply_ite C, ite_mul]

/-- The set `W` of Theorem `th:border`: polynomials of degree at most `D` in the affine orbit of
an ROABP over `K` on the `N = d²` variables (in any order) of width less than
`max (binom (2r) r) (B_{⌊d/2⌋})`: `f(x) = H(Ax + b)` with `A` invertible. -/
def borderW (K : Type*) [Field K] (d D : ℕ) : Set (MvPolynomial (Fin d × Fin d) K) :=
  {f | f.totalDegree ≤ D ∧ ∃ (w : ℕ) (H : Roabp K (Fin d × Fin d) (d * d) w)
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) K) (b : Fin d × Fin d → K),
    w < borderBound d ∧ IsUnit A ∧ f = aeval (fun s => ∑ t, C (A s t) * X t + C (b s)) H.eval}

/-- **`W ⊆ 𝓙`** (the cut lemma at position `h = ⌊N/2⌋`): every `f ∈ W` has a pair of subspaces
`U, V` of dimension `h` with `R_f(U, V) ≤ max(…) - 1`. -/
theorem cut_of_mem_borderW {d D : ℕ} (hd : 2 ≤ d) {f : MvPolynomial (Fin d × Fin d) K}
    (hf : f ∈ borderW K d D) :
    ∃ U V : Submodule K (Fin d × Fin d → K), finrank K U = d * d / 2 ∧
      finrank K V = d * d / 2 ∧ CutLE f U V (borderBound d - 1) := by
  classical
  obtain ⟨-, w, H, A, b, hw, hA, rfl⟩ := hf
  set g := aeval (fun s => ∑ t, C (A s t) * X t + C (b s)) H.eval with hg
  let L : Fin d × Fin d → Fin d × Fin d → K := fun s x => A⁻¹ x s
  let Z0 : Fin d × Fin d → K := -(A⁻¹ *ᵥ b)
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hL : Submodule.span K (Set.range L) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun v => ?_
    refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨A *ᵥ v, ?_⟩
    have hv : A⁻¹ *ᵥ (A *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    funext x
    have := congrFun hv x
    simp only [Matrix.mulVec, dotProduct] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L]
    rw [← this]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hH : H.eval = aeval (fun x => C (Z0 x) + ∑ s, C (L s x) * X s) g :=
    (aeval_affine_inv A hA b H.eval).symm
  have hcut := cutLE_prefix K g Z0 L hL H hH
  simp only [Algebra.algebraMap_self, map_id, RingHom.coe_id, Function.id_comp] at hcut
  have hfin : finrank K (Fin d × Fin d → K) = d * d := by simp
  have hdd : 2 ≤ d * d / 2 := by
    have : 4 ≤ d * d := by nlinarith
    omega
  obtain ⟨k, hk⟩ := exists_prefix_finrank H.order L hL (d * d / 2 - 1) (by rw [hfin]; omega)
  set Pre := H.order '' {i : Fin (d * d) | i.val < k}
  set U := Submodule.span K (L '' Pre)
  set V' := Submodule.span K (L '' Preᶜ)
  have hUV : U ⊔ V' = ⊤ := by
    rw [← Submodule.span_union, ← Set.image_union, Set.union_compl_self, Set.image_univ, hL]
  have hV' : d * d / 2 ≤ finrank K V' := by
    have := Submodule.finrank_add_le_finrank_add_finrank U V'
    rw [hUV, finrank_top, hfin, hk] at this
    omega
  obtain ⟨V, hVV, hV⟩ := exists_le_finrank_eq hV'
  exact ⟨U, V, by rw [hk]; omega, hV, (hcut k).mono le_rfl hVV (by omega)⟩

end WSide

/-! ### Theorem `th:border` -/

/-- **Theorem `th:border`.**  Let `K` be algebraically closed, `d ≥ 2`, `N = d²`, `D ≥ d`.
Assume the main theorem of elimination theory for products of Grassmannians
(`GrassmannElimination K`).  Represent `𝓟_D` by coefficient vectors indexed by the monomials of
degree at most `D` (`coeffs D`).  Then `Det_d` is not in the Zariski closure of `W` in `𝓟_D`:
some polynomial function `Φ` on `𝓟_D` vanishes on `W` but not at `Det_d`. -/
theorem border {K : Type u} [Field K] [IsAlgClosed K] (hG : GrassmannElimination K) {d D : ℕ}
    (hd : 2 ≤ d) (hD : d ≤ D) :
    ∃ Φ : MvPolynomial (Mon (Fin d × Fin d) D) K,
      (∀ f ∈ borderW K d D, eval (coeffs D f) Φ = 0) ∧ eval (coeffs D (detPoly K d)) Φ ≠ 0 := by
  classical
  let P : (Mon (Fin d × Fin d) D → K) → (Fin 2 → Submodule K (Fin d × Fin d → K)) → Prop :=
    fun c U => CutLE (polyOf Subtype.val c) (U 0) (U 1) (borderBound d - 1)
  have hchart : ∀ e : (a : Fin 2) → Fin ((fun _ => d * d / 2) a) ↪ Fin d × Fin d,
      ∃ T : Set (MvPolynomial (Mon (Fin d × Fin d) D ⊕
        Σ a : Fin 2, (Fin d × Fin d) × Fin ((fun _ => d * d / 2) a)) K),
        ∀ (c : Mon (Fin d × Fin d) D → K)
          (Y : (a : Fin 2) → Fin d × Fin d → Fin ((fun _ => d * d / 2) a) → K),
          (∀ a i j, Y a (e a i) j = if i = j then 1 else 0) →
          (P c (chartSpan Y) ↔ ∀ q ∈ T, eval (chartPt c Y) q = 0) := fun _ => by
    obtain ⟨T, hT⟩ := chart_cutLE (K := K) (Subtype.val : Mon (Fin d × Fin d) D → _)
      (fun _ : Fin 2 => d * d / 2) 0 1 (borderBound d - 1)
    exact ⟨T, fun c Y _ => hT c Y⟩
  obtain ⟨T, hT⟩ := hG (Mon (Fin d × Fin d) D) (Fin d × Fin d) 2 (fun _ => d * d / 2) P hchart
  have hdegdet : (detPoly K d).totalDegree ≤ D :=
    ((detPoly_isHomogeneous d).totalDegree_le).trans hD
  have hdet : ¬ ∀ q ∈ T, eval (coeffs D (detPoly K d)) q = 0 := by
    rw [← hT]
    rintro ⟨U, hU, hP⟩
    simp only [P, polyOf_coeffs hdegdet] at hP
    exact not_cutLE_det hd (hU 0) (hU 1) hP
  push Not at hdet
  obtain ⟨q, hq, hne⟩ := hdet
  refine ⟨q, fun f hf => (hT _).1 ?_ q hq, hne⟩
  obtain ⟨U, V, hU, hV, hc⟩ := cut_of_mem_borderW hd hf
  refine ⟨![U, V], fun a => ?_, ?_⟩
  · fin_cases a
    · exact hU
    · exact hV
  · simp only [P, polyOf_coeffs hf.1]
    exact hc

end DetOrbit
