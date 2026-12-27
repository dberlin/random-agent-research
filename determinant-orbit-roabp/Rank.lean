module

public import Mathlib
public import Basic
public import CutDef
public import Orbit

@[expose] public section

/-!
# Coefficient rank, degeneration and the torus degeneration

* `Sep.mono`, `exists_sep`, `exists_testMinor_of_not_sep`: Lemma `le:rank`(a) in the form
  "rank ≤ w iff every `(w+1)`-minor of the coefficient matrix vanishes".
* `sep_map_eval_zero`: the degeneration Lemma `le:R`(d) (core): a separation bound that holds
  for all `s ≠ 0` of a polynomial family holds at `s = 0`.
* `CutLE.mono`, `CutLE.symm`, `cutLE_of_spanning`: Lemma `le:R`(a),(b) for `CutLE`.
* `CutLE.map_toLin'`: Lemma `le:R`(c) and its congruence analogue: invariance of `CutLE` under a
  linear symmetry `f ∘ T = c • f` of `f`.
* `lead wt U`, `finrank_lead`, `lead_mono`, `cutLE_lead`: the torus degeneration Lemma
  `le:torus` (and the degeneration step of Lemma `le:pfshift`) for a weighted-homogeneous `f`.
-/

namespace DetOrbit

open MvPolynomial Module

/-! ### Lemma `le:rank`(a): test minors detect separation rank -/

section RankA

variable {K : Type*} [Field K] {σ : Type*}

/-- `Sep` is monotone in the number of products. -/
theorem Sep.mono {S : Set σ} {g : MvPolynomial σ K} {w w' : ℕ} (h : Sep S g w) (hw : w ≤ w') :
    Sep S g w' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
  obtain ⟨l, m, hl, hm, rfl⟩ := h
  refine ⟨Fin.append l 0, Fin.append m 0, fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hl i
    · simp
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hm i
    · simp
  · simp [Fin.sum_univ_add]

lemma monomial_mem_supported' {S : Set σ} {p : σ →₀ ℕ} (hp : ↑p.support ⊆ S) (a : K) :
    monomial p a ∈ supported K S := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  · rw [mem_supported, vars_monomial ha]
    exact hp

lemma sep_add_unique {S : Set σ} {p p' q q' : σ →₀ ℕ} (hp : ↑p.support ⊆ S)
    (hp' : ↑p'.support ⊆ S) (hq : ↑q.support ⊆ Sᶜ) (hq' : ↑q'.support ⊆ Sᶜ)
    (h : p + q = p' + q') : p = p' ∧ q = q' := by
  have key : ∀ x, p x = p' x ∧ q x = q' x := by
    intro x
    have hx := congrArg (fun f => f x) h
    simp only [Finsupp.add_apply] at hx
    by_cases hxS : x ∈ S
    · have h1 : q x = 0 := by
        by_contra h; exact hq (Finsupp.mem_support_iff.mpr h) hxS
      have h2 : q' x = 0 := by
        by_contra h; exact hq' (Finsupp.mem_support_iff.mpr h) hxS
      omega
    · have h1 : p x = 0 := by
        by_contra h; exact hxS (hp (Finsupp.mem_support_iff.mpr h))
      have h2 : p' x = 0 := by
        by_contra h; exact hxS (hp' (Finsupp.mem_support_iff.mpr h))
      omega
  exact ⟨Finsupp.ext fun x => (key x).1, Finsupp.ext fun x => (key x).2⟩

/-- The column space of the coefficient matrix with rows `P` and columns `Q`. -/
noncomputable def colSpace (g : MvPolynomial σ K) (P Q : Finset (σ →₀ ℕ)) :
    Submodule K (P → K) :=
  Submodule.span K (Set.range fun q : Q => fun p : P => g.coeff (↑p + ↑q))

/-- If the coefficient matrix (on row monomials `P` in `S` and column monomials `Q` in `Sᶜ`
covering the support) has rank at most `w`, then `g` is a sum of `w` separated products. -/
lemma sep_of_finrank_le {S : Set σ} {g : MvPolynomial σ K} {w : ℕ} {P Q : Finset (σ →₀ ℕ)}
    (hP : ∀ p ∈ P, ↑p.support ⊆ S) (hQ : ∀ q ∈ Q, ↑q.support ⊆ Sᶜ)
    (hsupp : ∀ μ ∈ g.support, ∃ p ∈ P, ∃ q ∈ Q, μ = p + q)
    (hrank : finrank K (colSpace g P Q) ≤ w) : Sep S g w := by
  classical
  refine Sep.mono ?_ hrank
  set W := colSpace g P Q
  let b := Module.finBasis K W
  have hcol : ∀ q : Q, (fun p : P => g.coeff (↑p + ↑q)) ∈ W := fun q =>
    Submodule.subset_span ⟨q, rfl⟩
  let c : Fin (finrank K W) → Q → K := fun k q => b.repr ⟨_, hcol q⟩ k
  have hrep : ∀ (p : P) (q : Q), g.coeff (↑p + ↑q) = ∑ k, c k q * (b k : P → K) p := by
    intro p q
    have h := congrArg (fun v : W => (v : P → K) p) (b.sum_repr ⟨_, hcol q⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    exact h.symm
  refine ⟨fun k => ∑ p : P, monomial (p : σ →₀ ℕ) ((b k : P → K) p),
    fun k => ∑ q : Q, monomial (q : σ →₀ ℕ) (c k q), fun k => ?_, fun k => ?_, ?_⟩
  · beta_reduce
    refine sum_mem fun p _ => ?_
    exact monomial_mem_supported' (hP _ p.2) _
  · beta_reduce
    refine sum_mem fun q _ => ?_
    exact monomial_mem_supported' (hQ _ q.2) _
  · have hsum : (∑ k, (∑ p : P, monomial (p : σ →₀ ℕ) ((b k : P → K) p)) *
        ∑ q : Q, monomial (q : σ →₀ ℕ) (c k q)) =
        ∑ p : P, ∑ q : Q, monomial ((p : σ →₀ ℕ) + (q : σ →₀ ℕ)) (g.coeff (↑p + ↑q)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial, hrep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← map_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hsum]
    ext ν
    simp only [coeff_sum, coeff_monomial]
    by_cases hν : ν ∈ g.support
    · obtain ⟨p0, hp0, q0, hq0, rfl⟩ := hsupp ν hν
      rw [Finset.sum_eq_single ⟨p0, hp0⟩, Finset.sum_eq_single ⟨q0, hq0⟩]
      · simp
      · intro q _ hq
        refine ite_eq_right_iff.mpr fun h => absurd ?_ hq
        exact (Subtype.ext (sep_add_unique (hP _ hp0) (hP _ hp0) (hQ _ q.2) (hQ _ hq0) h).2)
      · simp
      · intro p _ hp
        refine Finset.sum_eq_zero fun q _ => ?_
        refine ite_eq_right_iff.mpr fun h => absurd ?_ hp
        exact (Subtype.ext (sep_add_unique (hP _ p.2) (hP _ hp0) (hQ _ q.2) (hQ _ hq0) h).1)
      · simp
    · rw [notMem_support_iff.mp hν]
      symm
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      split_ifs with h
      · rw [h]; exact notMem_support_iff.mp hν
      · rfl

/-- From a family whose span has dimension at least `n`, one can extract `n` linearly
independent members. -/
lemma exists_linearIndependent_fin {α V : Type*} [Finite α] [AddCommGroup V] [Module K V]
    (v : α → V) {n : ℕ} (hn : n ≤ finrank K (Submodule.span K (Set.range v))) :
    ∃ e : Fin n → α, LinearIndependent K (v ∘ e) := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K v
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  rw [← hspan, finrank_span_eq_card hli] at hn
  let emb : Fin n ↪ κ := (Fin.castLEEmb hn).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨a ∘ emb, hli.comp emb emb.injective⟩

/-- If the column space has dimension greater than `w`, there is a nonsingular `(w+1)`-minor. -/
lemma exists_testMinor_of_lt_finrank {S : Set σ} {g : MvPolynomial σ K} {w : ℕ}
    {P Q : Finset (σ →₀ ℕ)}
    (hP : ∀ p ∈ P, ↑p.support ⊆ S) (hQ : ∀ q ∈ Q, ↑q.support ⊆ Sᶜ)
    (hrank : w + 1 ≤ finrank K (colSpace g P Q)) :
    ∃ μ ν : Fin (w + 1) → σ →₀ ℕ, (∀ i, ↑(μ i).support ⊆ S) ∧ (∀ j, ↑(ν j).support ⊆ Sᶜ) ∧
      (Matrix.of fun i j => g.coeff (μ i + ν j)).det ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := exists_linearIndependent_fin _ hrank
  let N : Matrix P (Fin (w + 1)) K := Matrix.of fun p j => g.coeff (↑p + ↑(e j))
  have hN : N.rank = w + 1 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have : N.col = (fun q : Q => fun p : P => g.coeff (↑p + ↑q)) ∘ e := by
      ext j p; rfl
    rw [this, finrank_span_eq_card he, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_row] at hN
  obtain ⟨e', he'⟩ := exists_linearIndependent_fin N.row hN.ge
  refine ⟨fun i => (e' i : σ →₀ ℕ), fun j => (e j : σ →₀ ℕ), fun i => hP _ (e' i).2,
    fun j => hQ _ (e j).2, ?_⟩
  have hrow : LinearIndependent K (Matrix.of fun i j => g.coeff (↑(e' i) + ↑(e j))).row := he'
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrow)).ne_zero

open Classical in
/-- Row monomials of `g` across `S`. -/
noncomputable def rowMons (S : Set σ) (g : MvPolynomial σ K) : Finset (σ →₀ ℕ) :=
  g.support.image fun μ => μ.filter (· ∈ S)

open Classical in
/-- Column monomials of `g` across `S`. -/
noncomputable def colMons (S : Set σ) (g : MvPolynomial σ K) : Finset (σ →₀ ℕ) :=
  g.support.image fun μ => μ.filter (· ∉ S)

lemma rowMons_spec {S : Set σ} {g : MvPolynomial σ K} : ∀ p ∈ rowMons S g, ↑p.support ⊆ S := by
  classical
  intro p hp
  simp only [rowMons, Finset.mem_image] at hp
  obtain ⟨μ, -, rfl⟩ := hp
  intro x hx
  simp only [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hx
  exact hx.2

lemma colMons_spec {S : Set σ} {g : MvPolynomial σ K} : ∀ q ∈ colMons S g, ↑q.support ⊆ Sᶜ := by
  classical
  intro q hq
  simp only [colMons, Finset.mem_image] at hq
  obtain ⟨μ, -, rfl⟩ := hq
  intro x hx
  simp only [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hx
  exact hx.2

lemma mons_cover {S : Set σ} {g : MvPolynomial σ K} :
    ∀ μ ∈ g.support, ∃ p ∈ rowMons S g, ∃ q ∈ colMons S g, μ = p + q := by
  classical
  intro μ hμ
  refine ⟨_, Finset.mem_image_of_mem _ hμ, _, Finset.mem_image_of_mem _ hμ, ?_⟩
  exact (Finsupp.filter_add_filter_not μ (· ∈ S)).symm

/-- Every polynomial is a finite sum of separated products. -/
theorem exists_sep (S : Set σ) (g : MvPolynomial σ K) : ∃ w, Sep S g w :=
  ⟨_, sep_of_finrank_le rowMons_spec colMons_spec mons_cover le_rfl⟩

/-- **Test minors, converse** (Lemma `le:rank`(a)).  If `g` is not a sum of `w` separated
products across `S | Sᶜ`, then its coefficient matrix has a nonsingular `(w+1)`-minor with rows
indexed by monomials in the variables of `S` and columns by monomials in the other variables. -/
theorem exists_testMinor_of_not_sep {S : Set σ} {g : MvPolynomial σ K} {w : ℕ}
    (h : ¬ Sep S g w) :
    ∃ μ ν : Fin (w + 1) → σ →₀ ℕ, (∀ i, ↑(μ i).support ⊆ S) ∧ (∀ j, ↑(ν j).support ⊆ Sᶜ) ∧
      (Matrix.of fun i j => g.coeff (μ i + ν j)).det ≠ 0 := by
  by_cases hr : finrank K (colSpace g (rowMons S g) (colMons S g)) ≤ w
  · exact absurd (sep_of_finrank_le rowMons_spec colMons_spec mons_cover hr) h
  · exact exists_testMinor_of_lt_finrank (g := g) (P := rowMons S g) (Q := colMons S g) rowMons_spec colMons_spec (by omega)

/-- `Sep` across `S` is the same as across `Sᶜ`. -/
lemma Sep.compl {S : Set σ} {g : MvPolynomial σ K} {w : ℕ} (h : Sep S g w) : Sep Sᶜ g w := by
  obtain ⟨l, m, hl, hm, rfl⟩ := h
  exact ⟨m, l, hm, by rwa [compl_compl], Finset.sum_congr rfl fun i _ => mul_comm _ _⟩

end RankA

/-! ### Lemma `le:R`(d): degeneration -/

section Degeneration

variable {K : Type*} [Field K] [Infinite K] {σ : Type*}

/-- **Degeneration** (core of Lemma `le:R`(d)).  Let `g` be a polynomial whose coefficients are
polynomials in a parameter `s`.  If for every `s ≠ 0` the specialization of `g` at `s` is a sum
of at most `w` separated products across `S | Sᶜ`, then so is the specialization at `s = 0`. -/
theorem sep_map_eval_zero {S : Set σ} {g : MvPolynomial σ (Polynomial K)} {w : ℕ}
    (h : ∀ s : K, s ≠ 0 → Sep S (MvPolynomial.map (Polynomial.evalRingHom s) g) w) :
    Sep S (MvPolynomial.map (Polynomial.evalRingHom 0) g) w := by
  classical
  by_contra hne
  obtain ⟨μ, ν, hμ, hν, hdet⟩ := exists_testMinor_of_not_sep hne
  set D : Polynomial K := (Matrix.of fun i j => g.coeff (μ i + ν j)).det with hDdef
  have hev : ∀ s, D.eval s = (Matrix.of fun i j =>
      (MvPolynomial.map (Polynomial.evalRingHom s) g).coeff (μ i + ν j)).det := by
    intro s
    rw [← Polynomial.coe_evalRingHom, hDdef, RingHom.map_det]
    congr 1
  have hD : D ≠ 0 := by
    intro h0
    apply hdet
    rw [← hev, h0, Polynomial.eval_zero]
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (insert 0 D.roots.toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hD,
    Polynomial.IsRoot.def] at hs
  have := (h s hs.1).card_le_of_testMinor μ ν hμ hν (by rw [← hev]; exact hs.2)
  simp at this

end Degeneration

/-! ### Lemma `le:R`(a),(b),(c) for `CutLE` -/

section Cut

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
lemma aeval_aeval' {τ υ : Type*} (φ : υ → MvPolynomial τ K) (ψ : ι → MvPolynomial υ K)
    (p : MvPolynomial ι K) : aeval φ (aeval ψ p) = aeval (fun x => aeval φ (ψ x)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

omit [Fintype ι] in
lemma X_inl_mem {m m' : ℕ} (i : Fin m) :
    (X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin m') K) ∈ supported K (Set.range Sum.inl) :=
  X_mem_supported.mpr ⟨i, rfl⟩

omit [Fintype ι] in
lemma X_inr_mem {m m' : ℕ} (j : Fin m') :
    (X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin m') K) ∈ supported K (Set.range Sum.inl)ᶜ := by
  rw [Set.compl_range_inl]
  exact X_mem_supported.mpr ⟨j, rfl⟩

omit [Fintype ι] in
/-- `CutLE` is monotone (Lemma `le:R`(b)). -/
theorem CutLE.mono {f : MvPolynomial ι K} {U V U' V' : Submodule K (ι → K)} {w w' : ℕ}
    (h : CutLE f U V w) (hU : U' ≤ U) (hV : V' ≤ V) (hw : w ≤ w') : CutLE f U' V' w' :=
  fun Z m m' A B hA hB => (h Z m m' A B (fun i => hU (hA i)) (fun j => hV (hB j))).mono hw

omit [Fintype ι] in
/-- `CutLE` is symmetric (Lemma `le:R`(a)). -/
theorem CutLE.symm {f : MvPolynomial ι K} {U V : Submodule K (ι → K)} {w : ℕ}
    (h : CutLE f U V w) : CutLE f V U w := by
  intro Z m m' A B hA hB
  have h1 := (h Z m' m B A hB hA).aeval
    (fun v => (X (Sum.swap v) : MvPolynomial (Fin m ⊕ Fin m') K)) (S' := Set.range Sum.inr)
    (by rintro _ ⟨i, rfl⟩; exact X_mem_supported.mpr ⟨i, rfl⟩)
    (by
      rintro s hs
      rcases s with i | j
      · exact absurd ⟨i, rfl⟩ hs
      · rw [Set.compl_range_inr]; exact X_mem_supported.mpr ⟨j, rfl⟩)
  have h2 := h1.compl
  rw [Set.compl_range_inr] at h2
  convert h2 using 1
  rw [restr, restr, aeval_aeval']
  refine congrArg (fun g => aeval g f) (funext fun x => ?_)
  simp only [map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Sum.swap_inl,
    Sum.swap_inr]
  exact add_right_comm _ _ _

omit [Fintype ι] in
/-- Testing `CutLE` on spanning families (Lemma `le:R`(a)): if `bU` spans `U` and `bV` spans
`V`, and the restriction of `f` to `Z + span bU + span bV` (in independent coordinates) is a sum
of `w` separated products for every `Z`, then `R_f(U, V) ≤ w`. -/
theorem cutLE_of_spanning {f : MvPolynomial ι K} {U V : Submodule K (ι → K)} {w k l : ℕ}
    (bU : Fin k → ι → K) (bV : Fin l → ι → K)
    (hU : Submodule.span K (Set.range bU) = U) (hV : Submodule.span K (Set.range bV) = V)
    (h : ∀ Z, Sep (Set.range Sum.inl) (restr f Z bU bV) w) : CutLE f U V w := by
  intro Z m m' A B hA hB
  have hA' : ∀ i, ∃ α : Fin k → K, ∑ a, α a • bU a = A i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (hU ▸ hA i)
  have hB' : ∀ j, ∃ β : Fin l → K, ∑ b, β b • bV b = B j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (hV ▸ hB j)
  choose α hα using hA'
  choose β hβ using hB'
  have hAx : ∀ i x, A i x = ∑ a, α i a * bU a x := by
    intro i x; rw [← hα i]; simp [Finset.sum_apply]
  have hBx : ∀ j x, B j x = ∑ b, β j b * bV b x := by
    intro j x; rw [← hβ j]; simp [Finset.sum_apply]
  let φ : Fin k ⊕ Fin l → MvPolynomial (Fin m ⊕ Fin m') K :=
    Sum.elim (fun a => ∑ i, C (α i a) * X (Sum.inl i)) (fun b => ∑ j, C (β j b) * X (Sum.inr j))
  have key : restr f Z A B = aeval φ (restr f Z bU bV) := by
    rw [restr, restr, aeval_aeval']
    refine congrArg (fun g => aeval g f) (funext fun x => ?_)
    simp only [map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, φ, Sum.elim_inl,
      Sum.elim_inr, hAx, hBx, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      ring
  rw [key]
  refine (h Z).aeval φ ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact sum_mem fun i _ => mul_mem (C_mem_supported _) (X_inl_mem i)
  · rintro s hs
    rcases s with a | b
    · exact absurd ⟨a, rfl⟩ hs
    · exact sum_mem fun j _ => mul_mem (C_mem_supported _) (X_inr_mem j)

lemma subst_mulVec [DecidableEq ι] {m m' : ℕ} (T : Matrix ι ι K) (Z : ι → K) (A : Fin m → ι → K)
    (B : Fin m' → ι → K) (x : ι) :
    (C ((T.mulVec Z) x) + ∑ i, C ((T.mulVec (A i)) x) * X (Sum.inl i) +
      ∑ j, C ((T.mulVec (B j)) x) * X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin m') K) =
    ∑ y, C (T x y) * (C (Z y) + ∑ i, C (A i y) * X (Sum.inl i) +
      ∑ j, C (B j y) * X (Sum.inr j)) := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
  · rw [Finset.sum_comm]
    simp_rw [mul_assoc]

/-- **Linear invariance** (Lemma `le:R`(c), and its congruence analogue for the Pfaffian).  If
`T` is invertible and `f (T v) = c f(v)`, then `R_f(T U, T V) ≤ w` whenever `R_f(U, V) ≤ w`. -/
theorem CutLE.map_toLin' [DecidableEq ι] {f : MvPolynomial ι K} {U V : Submodule K (ι → K)}
    {w : ℕ} (T : Matrix ι ι K) (hT : IsUnit T) (c : K)
    (hf : aeval (fun x => ∑ y, C (T x y) * X y) f = C c * f) (h : CutLE f U V w) :
    CutLE f (U.map (Matrix.toLin' T)) (V.map (Matrix.toLin' T)) w := by
  intro Z m m' A B hA hB
  choose A0 hA0 hA0' using hA
  choose B0 hB0 hB0' using hB
  obtain ⟨Ti, hTi⟩ : ∃ Ti, T * Ti = 1 := hT.exists_right_inv
  obtain ⟨Z0, rfl⟩ : ∃ Z0, T.mulVec Z0 = Z :=
    ⟨Ti.mulVec Z, by rw [Matrix.mulVec_mulVec, hTi, Matrix.one_mulVec]⟩
  obtain rfl : A = fun i => T.mulVec (A0 i) := funext fun i => by
    rw [← hA0' i, Matrix.toLin'_apply]
  obtain rfl : B = fun j => T.mulVec (B0 j) := funext fun j => by
    rw [← hB0' j, Matrix.toLin'_apply]
  have key : restr f (T.mulVec Z0) (fun i => T.mulVec (A0 i)) (fun j => T.mulVec (B0 j)) =
      C c * restr f Z0 A0 B0 := by
    set ψ : ι → MvPolynomial (Fin m ⊕ Fin m') K :=
      fun x => C (Z0 x) + ∑ i, C (A0 i x) * X (Sum.inl i) + ∑ j, C (B0 j x) * X (Sum.inr j)
    calc _ = aeval ψ (aeval (fun x => ∑ y, C (T x y) * X y) f) := by
          rw [restr, aeval_aeval']
          refine congrArg (fun g => aeval g f) (funext fun x => ?_)
          rw [subst_mulVec]
          simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, ψ]
      _ = _ := by rw [hf, map_mul, aeval_C, algebraMap_eq, restr]
  rw [key]
  exact (h Z0 m m' A0 B0 hA0 hB0).C_mul c

end Cut

/-! ### Coordinate spaces and leading coordinates -/

section Lead

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (wt : ι → ℕ)

open Classical in
/-- The leading coordinates of `U` for the weights `wt`: the coordinates `x` such that some
vector of `U` has coefficient one at `x` and all other coordinates of its support have larger
weight.  For injective `wt` these are exactly the weight-minimal coordinates of the supports of
the nonzero vectors of `U` (`mem_lead_iff_min`). -/
noncomputable def lead (U : Submodule K (ι → K)) : Finset ι :=
  Finset.univ.filter fun x => ∃ u ∈ U, u x = 1 ∧ ∀ y, u y ≠ 0 → y ≠ x → wt x < wt y

variable {wt}

omit [DecidableEq ι] in
/-- Membership in the leading coordinate set. -/
theorem mem_lead {U : Submodule K (ι → K)} {x : ι} :
    x ∈ lead wt U ↔ ∃ u ∈ U, u x = 1 ∧ ∀ y, u y ≠ 0 → y ≠ x → wt x < wt y := by
  simp [lead]

omit [DecidableEq ι] in
/-- For injective weights, the leading coordinates are the weight-minimal coordinates of the
supports of the nonzero vectors of `U`. -/
theorem mem_lead_iff_min (hwt : Function.Injective wt) {U : Submodule K (ι → K)} {x : ι} :
    x ∈ lead wt U ↔ ∃ u ∈ U, u x ≠ 0 ∧ ∀ y, u y ≠ 0 → wt x ≤ wt y := by
  rw [mem_lead]
  constructor
  · rintro ⟨u, hu, h1, hlt⟩
    refine ⟨u, hu, by simp [h1], fun y hy => ?_⟩
    by_cases hyx : y = x
    · rw [hyx]
    · exact (hlt y hy hyx).le
  · rintro ⟨u, hu, h0, hle⟩
    refine ⟨(u x)⁻¹ • u, U.smul_mem _ hu, by simp [h0], fun y hy hyx => ?_⟩
    have hy' : u y ≠ 0 := by
      intro h; apply hy; simp [h]
    exact lt_of_le_of_ne (hle y hy') fun h => hyx (hwt h).symm

omit [DecidableEq ι] in
/-- The leading coordinate set is monotone. -/
theorem lead_mono {U U' : Submodule K (ι → K)} (h : U ≤ U') : lead wt U ⊆ lead wt U' := by
  intro x hx
  obtain ⟨u, hu, h1, hlt⟩ := mem_lead.mp hx
  exact mem_lead.mpr ⟨u, h hu, h1, hlt⟩

omit [DecidableEq ι] in
/-- **Dimension of the leading coordinate set**: for injective weights it is the dimension of
`U` (the vectors witnessing the leading coordinates form an echelon basis of `U`). -/
theorem finrank_lead (hwt : Function.Injective wt) (U : Submodule K (ι → K)) :
    (lead wt U).card = finrank K U := by
  classical
  have hspec : ∀ x : lead wt U, ∃ u ∈ U, u x = 1 ∧ ∀ y, u y ≠ 0 → y ≠ x → wt x < wt y :=
    fun x => mem_lead.mp x.2
  choose v hvU hv1 hvlt using hspec
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hne
    push Not at hne
    obtain ⟨x1, hx1⟩ := hne
    obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun x => a x ≠ 0)
      (fun x : lead wt U => wt x) ⟨x1, by simp [hx1]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hmin
    have hev := congrArg (fun u : ι → K => u x0) ha
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single x0] at hev
    · rw [hv1, mul_one] at hev
      exact hx0 hev
    · intro x _ hx
      by_cases hax : a x = 0
      · rw [hax, zero_mul]
      · have hvx : v x x0 = 0 := by
          by_contra hvx
          have := hvlt x x0 hvx fun h => hx (Subtype.ext h).symm
          exact absurd (hmin x hax) (not_le.mpr this)
        rw [hvx, mul_zero]
    · simp
  let N : (ι → K) → ℕ := fun u => (Finset.univ.filter fun y => ∃ z, u z ≠ 0 ∧ wt z ≤ wt y).card
  have key : ∀ n, ∀ u ∈ U, N u = n → u ∈ Submodule.span K (Set.range v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro u hu hn
    by_cases h0 : u = 0
    · rw [h0]; exact zero_mem _
    obtain ⟨z0, hz0⟩ : ∃ z, u z ≠ 0 := by
      by_contra h
      push Not at h
      exact h0 (funext h)
    obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun z => u z ≠ 0) wt
      ⟨z0, by simp [hz0]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hmin
    have hlead : x0 ∈ lead wt U := (mem_lead_iff_min hwt).mpr ⟨u, hu, hx0, hmin⟩
    set x : lead wt U := ⟨x0, hlead⟩
    set u' := u - u x0 • v x with hu'def
    have hu' : u' ∈ U := sub_mem hu (U.smul_mem _ (hvU x))
    have hlt : ∀ z, u' z ≠ 0 → wt x0 < wt z := by
      intro z hz
      by_cases hzx : z = x0
      · subst hzx
        exfalso
        apply hz
        have h1 : v x z = 1 := hv1 x
        simp [u', h1]
      · by_cases huz : u z = 0
        · have hvz : v x z ≠ 0 := by
            intro h; apply hz; simp [u', huz, h]
          exact hvlt x z hvz hzx
        · exact lt_of_le_of_ne (hmin z huz) fun h => hzx (hwt h).symm
    have hsub : (Finset.univ.filter fun y => ∃ z, u' z ≠ 0 ∧ wt z ≤ wt y) ⊆
        Finset.univ.filter fun y => ∃ z, u z ≠ 0 ∧ wt z ≤ wt y := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨z, hz, hzy⟩ := hy
      exact ⟨x0, hx0, ((hlt z hz).trans_le hzy).le⟩
    have hNlt : N u' < N u := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨x0, ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x0, hx0, le_rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro z hz hzx
        exact absurd (hlt z hz) (not_lt.mpr hzx)
    have h1 := ih (N u') (hn ▸ hNlt) u' hu' rfl
    have hu_eq : u = u' + u x0 • v x := by simp [u']
    rw [hu_eq]
    exact add_mem h1 (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩))
  have hsp : Submodule.span K (Set.range v) = U := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun u hu => key _ u hu rfl
    rintro _ ⟨x, rfl⟩
    exact hvU x
  conv_rhs => rw [← hsp]
  rw [finrank_span_eq_card hli, Fintype.card_coe]

omit [Fintype ι] in
/-- Membership in a coordinate space. -/
theorem mem_coordSpace {D : Finset ι} {u : ι → K} : u ∈ coordSpace D ↔ ∀ y ∉ D, u y = 0 := by
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, hx, rfl⟩ := hv
      intro y hy
      have : y ≠ x := fun h => hy (h ▸ hx)
      simp [this]
    | zero => intro y _; rfl
    | add v v' _ _ hv hv' => intro y hy; simp [hv y hy, hv' y hy]
    | smul a v _ hv => intro y hy; simp [hv y hy]
  · intro hu
    have : u = ∑ y ∈ D, u y • (Pi.single y (1 : K) : ι → K) := by
      funext z
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hz
      · rfl
      · exact hu z hz
    rw [this]
    exact Submodule.sum_mem _ fun y hy =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, hy, rfl⟩)

omit [Fintype ι] in
theorem single_mem_coordSpace {D : Finset ι} {x : ι} (hx : x ∈ D) :
    (Pi.single x (1 : K) : ι → K) ∈ coordSpace D :=
  Submodule.subset_span ⟨x, hx, rfl⟩

omit [Fintype ι] in
/-- `coordSpace` is monotone. -/
theorem coordSpace_mono {D D' : Finset ι} (h : D ⊆ D') :
    (coordSpace D : Submodule K (ι → K)) ≤ coordSpace D' :=
  Submodule.span_mono (Set.image_mono (by exact_mod_cast h))

/-- The leading coordinate set of a coordinate space is its set of coordinates. -/
theorem lead_coordSpace (D : Finset ι) : lead wt (coordSpace D : Submodule K (ι → K)) = D := by
  ext x
  rw [mem_lead]
  constructor
  · rintro ⟨u, hu, h1, -⟩
    by_contra hx
    rw [mem_coordSpace.mp hu x hx] at h1
    exact zero_ne_one h1
  · intro hx
    refine ⟨Pi.single x 1, single_mem_coordSpace hx, by simp, fun y hy hyx => ?_⟩
    simp [hyx] at hy

/-- The dimension of a coordinate space. -/
theorem finrank_coordSpace (D : Finset ι) :
    finrank K (coordSpace D : Submodule K (ι → K)) = D.card := by
  have hwt : Function.Injective fun x => ((Fintype.equivFin ι x : Fin _) : ℕ) :=
    fun a b h => (Fintype.equivFin ι).injective (Fin.ext h)
  rw [← finrank_lead hwt, lead_coordSpace]

omit [Fintype ι] in
lemma span_single_fin (D : Finset ι) :
    Submodule.span K (Set.range fun a : Fin D.card => (Pi.single (D.equivFin.symm a : ι) (1 : K) :
      ι → K)) = coordSpace D := by
  unfold coordSpace
  congr 1
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, (D.equivFin.symm a).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨D.equivFin ⟨x, hx⟩, by simp⟩

end Lead

/-! ### Lemma `le:torus`: the torus degeneration -/

section Torus

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (wt : ι → ℕ)

variable {wt}

omit [DecidableEq ι] in
/-- A weighted-homogeneous polynomial of weighted degree `e` satisfies `f(D_s v) = s^e f(v)` for
the torus `D_s = diag(s^{wt x})`. -/
lemma aeval_torus {f : MvPolynomial ι K} {e : ℕ} (hf : ∀ μ ∈ f.support, ∑ x, μ x * wt x = e)
    (s : K) : aeval (fun x => C (s ^ wt x) * X x) f = C (s ^ e) * f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), monomial_eq,
    Finsupp.prod_fintype _ _ (by simp), ← hf μ hμ]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, algebraMap_eq]
  rw [show (∑ x, μ x * wt x) = ∑ x, wt x * μ x from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  ring

/-- The torus `D_s = diag(s^{wt x})` is a symmetry of a weighted-homogeneous `f` up to the factor
`s^e`, in the form required by `CutLE.map_toLin'`. -/
lemma aeval_diagonal_torus {f : MvPolynomial ι K} {e : ℕ}
    (hf : ∀ μ ∈ f.support, ∑ x, μ x * wt x = e) (s : K) :
    aeval (fun x => ∑ y, C (Matrix.diagonal (fun z => s ^ wt z) x y) * X y) f = C (s ^ e) * f := by
  rw [← aeval_torus hf s]
  congr 2
  funext x
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy])
    (by simp)]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- The specialization of a polynomial family of vectors at `s`. -/
lemma map_eval_restrP (s : K) (f : MvPolynomial ι K) (Z : ι → K) {m m' : ℕ}
    (A : Fin m → ι → Polynomial K) (B : Fin m' → ι → Polynomial K) :
    MvPolynomial.map (Polynomial.evalRingHom s)
      (aeval (fun x => C (Polynomial.C (Z x)) + ∑ i, C (A i x) * X (Sum.inl i) +
        ∑ j, C (B j x) * X (Sum.inr j)) (MvPolynomial.map Polynomial.C f)) =
      restr f Z (fun i x => (A i x).eval s) (fun j x => (B j x).eval s) := by
  rw [restr, map_aeval, coe_eval₂Hom, eval₂_map, aeval_def]
  congr 1
  · ext a
    simp
  · funext x
    simp [map_add, map_sum, map_mul]

omit [Fintype ι] in
lemma torusVec_eval_zero {u : ι → K} {c : ι} (hu1 : u c = 1)
    (hlt : ∀ y, u y ≠ 0 → y ≠ c → wt c < wt y) :
    (fun y => (Polynomial.C (u y) * Polynomial.X ^ (wt y - wt c)).eval 0) =
      (Pi.single c (1 : K) : ι → K) := by
  funext y
  by_cases hyc : y = c
  · subst hyc
    simp [hu1]
  · rw [Pi.single_eq_of_ne hyc]
    by_cases huy : u y = 0
    · simp [huy]
    · have := hlt y huy hyc
      simp [zero_pow (by omega : wt y - wt c ≠ 0)]

lemma torusVec_eval {u : ι → K} {c : ι} (hlt : ∀ y, u y ≠ 0 → y ≠ c → wt c < wt y)
    {s : K} (hs : s ≠ 0) :
    (fun y => (Polynomial.C (u y) * Polynomial.X ^ (wt y - wt c)).eval s) =
      Matrix.toLin' (Matrix.diagonal fun z => s ^ wt z) ((s ^ wt c)⁻¹ • u) := by
  funext y
  rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Pi.smul_apply, smul_eq_mul]
  by_cases huy : u y = 0
  · simp [huy]
  · have hle : wt c ≤ wt y := by
      by_cases hyc : y = c
      · rw [hyc]
      · exact (hlt y huy hyc).le
    rw [pow_sub₀ s hs hle]
    ring

/-- **Torus degeneration** (Lemma `le:torus`, and the degeneration step of Lemma `le:pfshift`).
Let `f` be weighted homogeneous for the weights `wt`.  If `R_f(U, V) ≤ w`, then also
`R_f(in U, in V) ≤ w` for the coordinate spaces of the leading coordinates. -/
theorem cutLE_lead [Infinite K] {f : MvPolynomial ι K}
    (hf : ∃ e, ∀ μ ∈ f.support, ∑ x, μ x * wt x = e) {U V : Submodule K (ι → K)} {w : ℕ}
    (h : CutLE f U V w) : CutLE f (coordSpace (lead wt U)) (coordSpace (lead wt V)) w := by
  classical
  obtain ⟨e, hf⟩ := hf
  have hspecU : ∀ x : lead wt U, ∃ u ∈ U, u x = 1 ∧ ∀ y, u y ≠ 0 → y ≠ x → wt x < wt y :=
    fun x => mem_lead.mp x.2
  choose uU huU hu1 hult using hspecU
  have hspecV : ∀ x : lead wt V, ∃ u ∈ V, u x = 1 ∧ ∀ y, u y ≠ 0 → y ≠ x → wt x < wt y :=
    fun x => mem_lead.mp x.2
  choose uV hvV hv1 hvlt using hspecV
  set eU := (lead wt U).equivFin.symm
  set eV := (lead wt V).equivFin.symm
  refine cutLE_of_spanning _ _ (span_single_fin _) (span_single_fin _) fun Z => ?_
  let AU : Fin (lead wt U).card → ι → Polynomial K := fun a y =>
    Polynomial.C (uU (eU a) y) * Polynomial.X ^ (wt y - wt (eU a : ι))
  let BV : Fin (lead wt V).card → ι → Polynomial K := fun b y =>
    Polynomial.C (uV (eV b) y) * Polynomial.X ^ (wt y - wt (eV b : ι))
  have h0 := sep_map_eval_zero (S := Set.range Sum.inl) (w := w)
    (g := aeval (fun x => C (Polynomial.C (Z x)) + ∑ i, C (AU i x) * X (Sum.inl i) +
        ∑ j, C (BV j x) * X (Sum.inr j)) (MvPolynomial.map Polynomial.C f)) ?_
  · rw [map_eval_restrP] at h0
    have eA : (fun i x => (AU i x).eval 0) = fun a => (Pi.single (eU a : ι) (1 : K) : ι → K) :=
      funext fun a => torusVec_eval_zero (hu1 _) (hult _)
    have eB : (fun j x => (BV j x).eval 0) = fun b => (Pi.single (eV b : ι) (1 : K) : ι → K) :=
      funext fun b => torusVec_eval_zero (hv1 _) (hvlt _)
    rwa [eA, eB] at h0
  · intro s hs
    rw [map_eval_restrP]
    have hunit : IsUnit (Matrix.diagonal fun z : ι => s ^ wt z) :=
      Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun z => (pow_ne_zero _ hs).isUnit)
    have hD := h.map_toLin' _ hunit (s ^ e) (aeval_diagonal_torus hf s)
    refine hD Z _ _ _ _ (fun a => ?_) (fun b => ?_)
    · rw [torusVec_eval (hult _) hs]
      exact Submodule.mem_map_of_mem (U.smul_mem _ (huU _))
    · rw [torusVec_eval (hvlt _) hs]
      exact Submodule.mem_map_of_mem (V.smul_mem _ (hvV _))

/-- **Torus degeneration after a symmetry** (Lemma `le:R`(c) followed by Lemma `le:torus`): for
an invertible `T` with `f ∘ T = c • f` and a weighted-homogeneous `f`, a bound
`R_f(D₁, D₂) ≤ w` on coordinate spaces gives the same bound on the leading coordinate spaces of
`T D₁` and `T D₂`. -/
theorem cutLE_lead_map [Infinite K] {f : MvPolynomial ι K}
    (hf : ∃ e, ∀ μ ∈ f.support, ∑ x, μ x * wt x = e) (T : Matrix ι ι K) (hT : IsUnit T) (c : K)
    (hTf : aeval (fun x => ∑ y, C (T x y) * X y) f = C c * f) {D₁ D₂ : Finset ι} {w : ℕ}
    (h : CutLE f (coordSpace D₁) (coordSpace D₂) w) :
    CutLE f (coordSpace (lead wt ((coordSpace D₁).map (Matrix.toLin' T))))
      (coordSpace (lead wt ((coordSpace D₂).map (Matrix.toLin' T)))) w :=
  cutLE_lead hf (h.map_toLin' T hT c hTf)

end Torus

end DetOrbit
