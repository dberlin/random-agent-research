module

public import Mathlib
public import Basic
public import Laplace
public import CutDef
public import Rank
public import Orbit
public import Scan
public import Sharp
public import Band

@[expose] public section

/-!
# Extras for the determinant: Lemma `le:sum` (upper half), Propositions `pr:rows`, `pr:slice`

* `laplace_sep_det`: a generalized Laplace expansion in separated form.  If the rows of a square
  matrix in a set `G` are sums `P i + Q i` of a row with entries in the variables of `S` and a row
  with entries in the other variables, and the remaining rows are unit rows `e_i`, then the
  determinant is a sum of at most `binom (2|G|) |G|` separated products.
* `laplace_sep_det_sumMat`, `laplace_rank_eq`: Lemma `le:sum`, `rk_{S|T} det (S + T) = binom (2r) r`.
* `rows_cutLE`, `rows_not_cutLE`, `rows_finrank`: Proposition `pr:rows`.
* `rows_odd_cutLE`: the remark after Proposition `pr:rows` (odd `d`).
* `slice_bound`: Proposition `pr:slice`.
-/

namespace DetOrbit

open MvPolynomial Matrix Finset Module

section LaplaceSep

variable {K : Type*} [Field K] {τ : Type*}

/-- A sum of products indexed by a finset is separated with that many products. -/
lemma laplace_sep_of_finset {S : Set τ} {α : Type*} (T : Finset α) (l m : α → MvPolynomial τ K)
    (hl : ∀ a ∈ T, l a ∈ supported K S) (hm : ∀ a ∈ T, m a ∈ supported K Sᶜ) :
    Sep S (∑ a ∈ T, l a * m a) T.card := by
  classical
  let e := T.equivFin
  refine ⟨fun i => l (e.symm i), fun i => m (e.symm i), fun i => hl _ (e.symm i).2,
    fun i => hm _ (e.symm i).2, ?_⟩
  rw [← Finset.sum_coe_sort T]
  exact (e.symm.sum_comp (fun a : T => l a * m a)).symm

/-- **Separation from a span of right factors.**  If `g = Σ_k l_k m_k` with `l_k` in the
variables of `S` and every `m_k` in the `K`-span of `|T| ≤ w` polynomials in the other
variables, then `g` is a sum of at most `w` separated products. -/
lemma laplace_sep_of_span {S : Set τ} {g : MvPolynomial τ K} {w : ℕ} {β : Type*}
    (T : Finset β) (n : β → MvPolynomial τ K) (hT : T.card ≤ w)
    (hn : ∀ b ∈ T, n b ∈ supported K Sᶜ) {κ : Type*} [Fintype κ] (l m : κ → MvPolynomial τ K)
    (hl : ∀ k, l k ∈ supported K S) (hm : ∀ k, m k ∈ Submodule.span K (n '' (T : Set β)))
    (hg : g = ∑ k, l k * m k) : Sep S g w := by
  classical
  have h1 : ∀ k, ∃ c : β → K, ∑ b ∈ T, c b • n b = m k := by
    intro k
    obtain ⟨c, hcT, hc⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp (hm k)
    refine ⟨c, ?_⟩
    rw [← hc, Finsupp.linearCombination_apply]
    refine (Finsupp.sum_of_support_subset c (fun b hb => ?_) (fun b a => a • n b) (fun b _ => zero_smul K (n b))).symm
    exact (Finsupp.mem_supported K c).mp hcT hb
  choose c hc using h1
  have hg' : g = ∑ b ∈ T, (∑ k, C (c k b) * l k) * n b := by
    rw [hg]
    simp_rw [← hc, smul_eq_C_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have := laplace_sep_of_finset (S := S) T (fun b => ∑ k, C (c k b) * l k)
    n (fun b _ => Subalgebra.sum_mem _ fun k _ =>
      Subalgebra.mul_mem _ (C_mem_supported _) (hl k)) hn
  rw [← hg'] at this
  exact this.mono hT

/-- A determinant of a matrix with entries in a subalgebra lies in the subalgebra. -/
lemma laplace_det_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Subalgebra K (MvPolynomial τ K)}
    (M : Matrix ι ι (MvPolynomial τ K)) (hM : ∀ i j, M i j ∈ A) : M.det ∈ A := by
  rw [Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  exact Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun i _ => hM _ _) _

/-- Pairs `(I, J)` of subsets of `G` of the same size. -/
noncomputable def laplacePairs {n : ℕ} (G : Finset (Fin n)) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (G.powerset ×ˢ G.powerset).filter fun p => p.1.card = p.2.card

lemma card_laplacePairs {n : ℕ} (G : Finset (Fin n)) :
    (laplacePairs G).card = (2 * G.card).choose G.card := by
  classical
  rw [laplacePairs, Finset.card_filter, Finset.sum_product]
  have h1 : ∀ I ∈ G.powerset,
      (∑ J ∈ G.powerset, if I.card = J.card then 1 else 0) = G.card.choose I.card := by
    intro I _
    rw [← Finset.card_filter]
    have : (G.powerset.filter fun J => I.card = J.card) = Finset.powersetCard I.card G := by
      ext J
      simp [Finset.mem_powersetCard, eq_comm]
    rw [this, Finset.card_powersetCard]
  rw [Finset.sum_congr rfl h1, Finset.sum_powerset_apply_card (fun k => G.card.choose k),
    ← Nat.sum_range_choose_sq]
  simp [sq]

/-- The coefficient chosen in row `i` of the expansion: `1` for the right part, `P i j` for
the `j`-th entry of the left part (zero outside `G`). -/
noncomputable def laplaceCoef {n : ℕ} (G : Finset (Fin n))
    (P : Matrix (Fin n) (Fin n) (MvPolynomial τ K)) (i : Fin n) :
    Option (Fin n) → MvPolynomial τ K
  | none => 1
  | some j => if i ∈ G then P i j else 0

/-- The row chosen in row `i` of the expansion: the right row `Q i` (or the unit row outside
`G`), or the unit row `e_j`. -/
noncomputable def laplaceRow {n : ℕ} (G : Finset (Fin n))
    (Q : Matrix (Fin n) (Fin n) (MvPolynomial τ K)) (i : Fin n) :
    Option (Fin n) → (Fin n → MvPolynomial τ K)
  | none => if i ∈ G then Q i else Pi.single i 1
  | some j => if i ∈ G then Pi.single j 1 else Pi.single i 1

/-- The normalized right factor attached to rows `I` and a permutation `π` sending the columns
`J` onto `I`: rows of `I` are the unit rows `e_{π⁻¹ i}`, the other rows of `G` are those of `Q`,
the rows outside `G` are unit rows. -/
noncomputable def laplaceRowN {n : ℕ} (G : Finset (Fin n))
    (Q : Matrix (Fin n) (Fin n) (MvPolynomial τ K)) (I : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin n → MvPolynomial τ K :=
  if i ∈ I then Pi.single (π.symm i) 1 else if i ∈ G then Q i else Pi.single i 1

/-- The spanning right factors, one for each pair `(I, J)` with `|I| = |J|`. -/
noncomputable def laplaceN {n : ℕ} (G : Finset (Fin n))
    (Q : Matrix (Fin n) (Fin n) (MvPolynomial τ K)) (p : Finset (Fin n) × Finset (Fin n)) :
    MvPolynomial τ K :=
  if h : p.1.card = p.2.card then
    (Matrix.of (laplaceRowN G Q p.1 (perm (⟨p, h⟩ : PairIdx n)))).det
  else 0

lemma laplace_single_mem {A : Subalgebra K (MvPolynomial τ K)} {n : ℕ} (j k : Fin n) :
    (Pi.single j (1 : MvPolynomial τ K) : Fin n → MvPolynomial τ K) k ∈ A := by
  rw [Pi.single_apply]
  split_ifs
  · exact A.one_mem
  · exact A.zero_mem

lemma laplaceN_mem {S : Set τ} {n : ℕ} (G : Finset (Fin n))
    (Q : Matrix (Fin n) (Fin n) (MvPolynomial τ K)) (hQ : ∀ i j, Q i j ∈ supported K Sᶜ)
    (p : Finset (Fin n) × Finset (Fin n)) : laplaceN G Q p ∈ supported K Sᶜ := by
  classical
  unfold laplaceN
  split_ifs with h
  · refine laplace_det_mem _ fun i k => ?_
    simp only [Matrix.of_apply, laplaceRowN]
    split_ifs
    · exact laplace_single_mem _ _
    · exact hQ _ _
    · exact laplace_single_mem _ _
  · exact zero_mem _

/-- Every right factor of the expansion is `0` or `±` a normalized one. -/
lemma laplace_mem_span {n : ℕ} (G : Finset (Fin n))
    (Q : Matrix (Fin n) (Fin n) (MvPolynomial τ K)) (φ : Fin n → Option (Fin n)) :
    (Matrix.of fun i => laplaceRow G Q i (φ i)).det ∈
      Submodule.span K (laplaceN G Q '' (laplacePairs G : Set _)) := by
  classical
  set I := G.filter fun i => (φ i).isSome with hIdef
  set φ' : Fin n → Fin n := fun i => (φ i).getD i with hφ'
  set R := Matrix.of fun i => laplaceRow G Q i (φ i) with hRdef
  have hIG : I ⊆ G := Finset.filter_subset _ _
  have hRI : ∀ i ∈ I, R i = Pi.single (φ' i) 1 := by
    intro i hi
    obtain ⟨hiG, hs⟩ := Finset.mem_filter.mp hi
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
    change laplaceRow G Q i (φ i) = Pi.single ((φ i).getD i) 1
    rw [hj]
    simp [laplaceRow, hiG]
  have hRn : ∀ i ∉ I, R i = if i ∈ G then Q i else Pi.single i 1 := by
    intro i hi
    by_cases hiG : i ∈ G
    · have : φ i = none := by
        by_contra h
        exact hi (Finset.mem_filter.mpr ⟨hiG, Option.ne_none_iff_isSome.mp h⟩)
      change laplaceRow G Q i (φ i) = _
      rw [this]
      simp [laplaceRow, hiG]
    · change laplaceRow G Q i (φ i) = _
      rcases φ i with _ | j <;> simp [laplaceRow, hiG]
  by_cases hout : ∃ i ∈ I, φ' i ∉ G
  · obtain ⟨i, hi, hj⟩ := hout
    have hiG : i ∈ G := hIG hi
    have hjI : φ' i ∉ I := fun h => hj (hIG h)
    have : R.det = 0 := Matrix.det_zero_of_row_eq (i := i) (j := φ' i)
      (by rintro h; exact hj (h ▸ hiG)) (by rw [hRI i hi, hRn _ hjI, ite_eq_right hj])
    rw [this]
    exact zero_mem _
  push Not at hout
  by_cases hinj : Set.InjOn φ' I
  swap
  · simp only [Set.InjOn, not_forall] at hinj
    obtain ⟨i, hi, i', hi', heq, hne⟩ := hinj
    have : R.det = 0 := Matrix.det_zero_of_row_eq hne (by rw [hRI i hi, hRI i' hi', heq])
    rw [this]
    exact zero_mem _
  set J := I.image φ' with hJdef
  have hcard : I.card = J.card := (Finset.card_image_of_injOn hinj).symm
  have hJG : J ⊆ G := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact hout i hi
  have hmem : (I, J) ∈ laplacePairs G := by
    simp only [laplacePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨hIG, hJG⟩, hcard⟩
  set π := perm (⟨(I, J), hcard⟩ : PairIdx n) with hπdef
  have hπ : ∀ j, j ∈ J ↔ π j ∈ I := fun j => perm_spec (⟨(I, J), hcard⟩ : PairIdx n) j
  let ρf : Fin n → Fin n := fun i => if i ∈ I then π (φ' i) else i
  have hρI : ∀ i ∈ I, ρf i ∈ I := by
    intro i hi
    simp only [ρf, ite_eq_left hi]
    exact (hπ _).mp (Finset.mem_image_of_mem _ hi)
  have hinjρ : Function.Injective ρf := by
    intro i i' h
    by_cases hi : i ∈ I <;> by_cases hi' : i' ∈ I
    · have h' : π (φ' i) = π (φ' i') := by simpa [ρf, hi, hi'] using h
      exact hinj hi hi' (π.injective h')
    · have := hρI i hi
      rw [h] at this
      simp only [ρf, ite_eq_right hi'] at this
      exact absurd this hi'
    · have := hρI i' hi'
      rw [← h] at this
      simp only [ρf, ite_eq_right hi] at this
      exact absurd this hi
    · simpa [ρf, hi, hi'] using h
  let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective ρf (Finite.injective_iff_bijective.mp hinjρ)
  have hR : R = (Matrix.of (laplaceRowN G Q I π)).submatrix ρ id := by
    funext i
    change R i = laplaceRowN G Q I π (ρf i)
    by_cases hi : i ∈ I
    · rw [hRI i hi, laplaceRowN, ite_eq_left (hρI i hi)]
      simp [ρf, hi]
    · rw [hRn i hi, laplaceRowN]
      simp [ρf, hi]
  have hN : laplaceN G Q (I, J) = (Matrix.of (laplaceRowN G Q I π)).det := by
    simp only [laplaceN, dite_eq_left hcard, hπdef]
  rw [hR, Matrix.det_permute, ← hN]
  have hx := Submodule.subset_span (R := K) (Set.mem_image_of_mem (laplaceN G Q) hmem)
  rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h
  · rw [h]
    simpa using hx
  · rw [h]
    simpa using neg_mem hx

/-- **Generalized Laplace expansion, separated form** (the upper half of Lemma `le:sum`, with
fixed unit rows).  Let `M` be a square matrix whose rows in `G` are `P i + Q i`, with the
entries of `P` polynomials in the variables of `S` and those of `Q` in the other variables, and
whose rows outside `G` are the unit rows `e_i`.  Then `det M` is a sum of at most
`binom (2|G|) |G|` products of a polynomial in the variables of `S` and one in the others. -/
theorem laplace_sep_det {S : Set τ} {n : ℕ} (G : Finset (Fin n))
    (P Q M : Matrix (Fin n) (Fin n) (MvPolynomial τ K))
    (hP : ∀ i j, P i j ∈ supported K S) (hQ : ∀ i j, Q i j ∈ supported K Sᶜ)
    (hM : ∀ i, M i = if i ∈ G then P i + Q i else Pi.single i 1) :
    Sep S M.det ((2 * G.card).choose G.card) := by
  classical
  have hrow : ∀ i, M i = ∑ o, laplaceCoef G P i o • laplaceRow G Q i o := by
    intro i
    rw [hM i, Fintype.sum_option]
    by_cases hi : i ∈ G
    · simp only [ite_eq_left hi, laplaceCoef, laplaceRow, one_smul]
      funext k
      simp [Finset.sum_apply, Pi.single_apply, add_comm]
    · simp [hi, laplaceCoef, laplaceRow]
  have hexp : M.det = ∑ φ : Fin n → Option (Fin n), (∏ i, laplaceCoef G P i (φ i)) *
      (Matrix.of fun i => laplaceRow G Q i (φ i)).det := by
    have h1 : M = Matrix.of fun i => ∑ o, laplaceCoef G P i o • laplaceRow G Q i o :=
      funext hrow
    rw [h1]
    change detRowAlternating (fun i => ∑ o, laplaceCoef G P i o • laplaceRow G Q i o) = _
    have hs := (detRowAlternating : (Fin n → MvPolynomial τ K) [⋀^Fin n]→ₗ[MvPolynomial τ K]
      MvPolynomial τ K).toMultilinearMap.map_sum
      (fun i (o : Option (Fin n)) => laplaceCoef G P i o • laplaceRow G Q i o)
    simp only [AlternatingMap.coe_multilinearMap] at hs
    rw [hs]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have := (detRowAlternating : (Fin n → MvPolynomial τ K) [⋀^Fin n]→ₗ[MvPolynomial τ K]
      MvPolynomial τ K).map_smul_univ (fun i => laplaceCoef G P i (φ i))
      (fun i => laplaceRow G Q i (φ i))
    rw [smul_eq_mul] at this
    exact this
  refine laplace_sep_of_span (laplacePairs G) (laplaceN G Q) (card_laplacePairs G).le
    (fun p _ => laplaceN_mem G Q hQ p) _ _ (fun φ => ?_) (fun φ => laplace_mem_span G Q φ) hexp
  refine Subalgebra.prod_mem _ fun i _ => ?_
  rcases h : φ i with _ | j
  · exact (supported K S).one_mem
  · simp only [laplaceCoef]
    split_ifs
    · exact hP _ _
    · exact (supported K S).zero_mem

/-- **Lemma `le:sum`, upper half.**  Over any field, `det (S + T)` for `r × r` matrices `S`, `T`
of independent variables is a sum of `binom (2r) r` products of a polynomial in the entries of
`S` and a polynomial in the entries of `T`. -/
theorem laplace_sep_det_sumMat (r : ℕ) :
    Sep (Set.range (Sum.inl : _ → SVar r)) (sumMat K r).det ((2 * r).choose r) := by
  classical
  have := laplace_sep_det (K := K) (S := Set.range (Sum.inl : _ → SVar r)) Finset.univ
    (Matrix.of fun i j => X (Sum.inl (i, j))) (Matrix.of fun i j => X (Sum.inr (i, j)))
    (sumMat K r) (fun i j => X_mem_supported.mpr ⟨_, rfl⟩)
    (fun i j => X_mem_supported.mpr (by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h))
    (fun i => by simp only [Finset.mem_univ, ite_true]; rfl)
  simpa using this

/-- **Lemma `le:sum`.**  Over any field, `rk_{S|T} det (S + T) = binom (2r) r`: `det (S + T)`
is a sum of `w` separated products exactly when `binom (2r) r ≤ w`. -/
theorem laplace_rank_eq (r w : ℕ) :
    Sep (Set.range (Sum.inl : _ → SVar r)) (sumMat K r).det w ↔ (2 * r).choose r ≤ w :=
  ⟨choose_le_of_sep_det_sumMat, fun h => (laplace_sep_det_sumMat r).mono h⟩

end LaplaceSep

section Rows

variable {K : Type*} [Field K]

/-- Linearly independent rows, indexed by `T`, extend to an invertible matrix. -/
lemma rows_extend {d : ℕ} (T : Finset (Fin d)) (Zm : Matrix (Fin d) (Fin d) K)
    (hli : LinearIndependent K (fun a : T => Zm a)) :
    ∃ Pm : Matrix (Fin d) (Fin d) K, IsUnit Pm ∧ ∀ a ∈ T, Pm a = Zm a := by
  classical
  let b := Basis.sumExtend hli
  have hb : ∀ a : T, b (Sum.inl a) = Zm a := by
    intro a
    simp only [b, Basis.sumExtend, Basis.reindex_apply, Basis.coe_extend]
    rfl
  let X := Basis.sumExtendIndex hli
  have : Finite (T ⊕ X) := Module.Finite.finite_basis b
  have : Finite X := Finite.of_injective (Sum.inr : X → T ⊕ X) Sum.inr_injective
  let : Fintype X := Fintype.ofFinite X
  have hcard : Fintype.card {a // a ∉ T} = Fintype.card X := by
    have h1 := Module.finrank_eq_nat_card_basis b
    rw [Module.finrank_fin_fun, Nat.card_eq_fintype_card, Fintype.card_sum] at h1
    have h2 := Fintype.card_subtype_compl (fun a : Fin d => a ∈ T)
    simp only [Fintype.card_fin] at h2
    have h3 : Fintype.card {a // a ∈ T} = T.card := Fintype.card_coe T
    rw [h2]
    simp only [Fintype.card_coe] at h1 ⊢
    change d - #T = Fintype.card ↑(Basis.sumExtendIndex hli)
    omega
  obtain ⟨e'⟩ := Fintype.card_eq.mp hcard
  let g : Fin d ≃ T ⊕ X :=
    (Equiv.sumCompl (fun a => a ∈ T)).symm.trans (Equiv.sumCongr (Equiv.refl _) e')
  refine ⟨Matrix.of fun a => b (g a), ?_, fun a ha => ?_⟩
  · refine Matrix.linearIndependent_row_iff_isUnit.mp ?_
    exact b.linearIndependent.comp g g.injective
  · have : g a = Sum.inl ⟨a, ha⟩ := by
      simp [g, Equiv.sumCompl_symm_apply_of_pos ha]
    change b (g a) = Zm a
    rw [this]
    exact hb ⟨a, ha⟩

/-- The cells of the first `t` rows (rows are `0`-indexed: the rows `i` with `i < t`). -/
def rowsCells (d t : ℕ) : Finset (Fin d × Fin d) := Finset.univ.filter fun c => c.1.val < t

/-- The space of `d × d` matrices supported on the first `t` rows. -/
noncomputable def rowsSpace (K : Type*) [Field K] (d t : ℕ) : Submodule K (Fin d × Fin d → K) :=
  coordSpace (rowsCells d t)

lemma rows_eq_zero {d t : ℕ} {u : Fin d × Fin d → K} (hu : u ∈ rowsSpace K d t) {a b : Fin d}
    (ha : t ≤ a.val) : u (a, b) = 0 :=
  mem_coordSpace.mp hu _ (by simp [rowsCells, ha])

/-- There are `t` indices below `t` in `Fin d`. -/
lemma rows_card_filter {d t : ℕ} (htd : t ≤ d) :
    (Finset.univ.filter fun a : Fin d => a.val < t).card = t := by
  have : (Finset.univ.filter fun a : Fin d => a.val < t) =
      (Finset.univ : Finset (Fin t)).map (Fin.castLEEmb htd) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.2⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `restr Det_d` is the determinant of the matrix of the substituted entries. -/
lemma rows_restr_eq {d m m' : ℕ} (Z : Fin d × Fin d → K) (A : Fin m → Fin d × Fin d → K)
    (B : Fin m' → Fin d × Fin d → K) :
    restr (detPoly K d) Z A B = (Matrix.of fun a b => C (Z (a, b)) +
      ∑ i, C (A i (a, b)) * X (Sum.inl i) + ∑ j, C (B j (a, b)) * X (Sum.inr j)).det := by
  rw [restr, detPoly, AlgHom.map_det]
  congr 1
  ext a b
  simp [AlgHom.mapMatrix_apply]

/-- **Proposition `pr:rows`, upper bound.**  Over any field, for `t ≤ d` and `U` the space of
matrices supported on the first `t` rows, `R_{Det_d}(U, U) ≤ binom (2t) t`. -/
theorem rows_cutLE {d t : ℕ} (htd : t ≤ d) :
    CutLE (detPoly K d) (rowsSpace K d t) (rowsSpace K d t) ((2 * t).choose t) := by
  classical
  intro Z m m' A B hA hB
  rw [rows_restr_eq]
  set G : Finset (Fin d) := Finset.univ.filter fun a => a.val < t with hGdef
  have hGcard : G.card = t := rows_card_filter htd
  set Eu : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m ⊕ Fin m') K) :=
    Matrix.of fun a b => C (Z (a, b)) + ∑ i, C (A i (a, b)) * X (Sum.inl i) with hEu
  set Ev : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m ⊕ Fin m') K) :=
    Matrix.of fun a b => ∑ j, C (B j (a, b)) * X (Sum.inr j) with hEv
  set Ent : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m ⊕ Fin m') K) :=
    Matrix.of fun a b => C (Z (a, b)) +
      ∑ i, C (A i (a, b)) * X (Sum.inl i) + ∑ j, C (B j (a, b)) * X (Sum.inr j) with hEnt
  have hE : Ent = Eu + Ev := by
    ext a b
    simp [hEnt, hEu, hEv]
  have hlow : ∀ a b, t ≤ a.val → Ent a b = C (Z (a, b)) := by
    intro a b ha
    simp [hEnt, rows_eq_zero (hA _) ha, rows_eq_zero (hB _) ha]
  set Zm : Matrix (Fin d) (Fin d) K := Matrix.of fun a b => Z (a, b) with hZm
  set T : Finset (Fin d) := Finset.univ.filter fun a => t ≤ a.val with hTdef
  by_cases hli : LinearIndependent K (fun a : T => Zm a)
  · obtain ⟨Pm, hPm, hrows⟩ := rows_extend T Zm hli
    have hdet : Pm.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Pm).mp hPm).ne_zero
    set Qm := Pm⁻¹ with hQm
    set Qc : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m ⊕ Fin m') K) := Qm.map C with hQc
    have hsep := laplace_sep_det (S := Set.range Sum.inl) G (Eu * Qc) (Ev * Qc) (Ent * Qc)
      (fun a b => by
        simp only [Matrix.mul_apply, hEu, hQc, Matrix.of_apply, Matrix.map_apply]
        exact Subalgebra.sum_mem _ fun c _ => Subalgebra.mul_mem _
          (add_mem (C_mem_supported _) (Subalgebra.sum_mem _ fun i _ =>
            Subalgebra.mul_mem _ (C_mem_supported _) (X_inl_mem i))) (C_mem_supported _))
      (fun a b => by
        simp only [Matrix.mul_apply, hEv, hQc, Matrix.of_apply, Matrix.map_apply]
        exact Subalgebra.sum_mem _ fun c _ => Subalgebra.mul_mem _
          (Subalgebra.sum_mem _ fun j _ =>
            Subalgebra.mul_mem _ (C_mem_supported _) (X_inr_mem j)) (C_mem_supported _))
      (fun a => by
        by_cases ha : a ∈ G
        · rw [ite_eq_left ha, hE, Matrix.add_mul]
          rfl
        · rw [ite_eq_right ha]
          have ha' : t ≤ a.val := by simpa [hGdef] using ha
          have haT : a ∈ T := by simp [hTdef, ha']
          funext b
          have h1 : (Ent * Qc) a b = C ((Pm * Qm) a b) := by
            simp only [Matrix.mul_apply, hlow a _ ha', hQc, Matrix.map_apply, ← map_mul,
              ← map_sum]
            congr 1
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hrows a haT]
            rfl
          rw [h1, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Pm).mp hPm),
            Matrix.one_apply, Pi.single_apply]
          split_ifs with h1 h2 h2
          · simp
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · simp)
    rw [hGcard, Matrix.det_mul, hQc, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hsep
    have := hsep.C_mul (Qm.det)⁻¹
    have hQdet : Qm.det ≠ 0 := by
      exact (Matrix.isUnit_nonsing_inv_det Pm ((Matrix.isUnit_iff_isUnit_det Pm).mp hPm)).ne_zero
    convert this using 1
    rw [mul_comm, mul_assoc, ← map_mul, mul_inv_cancel₀ hQdet, map_one, mul_one]
  · obtain ⟨c, hc, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hli
    have hzero : Ent.det = 0 := by
      refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨fun a => if h : a ∈ T then C (c ⟨a, h⟩) else 0,
        fun h => hi0 ?_, ?_⟩
      · have := congrFun h i0
        simpa using this
      · funext b
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
        rw [← Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ T)]
        have h2 : ∑ a : {a // a ∉ T}, (if h : (a : Fin d) ∈ T then C (c ⟨a, h⟩) else 0) *
            Ent (a : Fin d) b = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [dite_eq_right a.2, zero_mul]
        rw [h2, add_zero]
        have h3 : ∀ a : T, (if h : (a : Fin d) ∈ T then C (c ⟨a, h⟩) else 0) * Ent (a : Fin d) b =
            C (c a * Zm a b) := by
          intro a
          have ha' : t ≤ (a : Fin d).val := (Finset.mem_filter.mp a.2).2
          rw [dite_eq_left a.2, hlow _ _ ha', map_mul]
          rfl
        rw [Finset.sum_congr rfl fun a _ => h3 a, ← map_sum]
        have h4 : ∑ x : T, c x * Zm x b = 0 := by
          have := congrFun hc b
          simpa [Finset.sum_apply] using this
        convert (congrArg C h4).trans C_0 using 4
    show Sep _ Ent.det _
    rw [hzero]
    exact ⟨0, 0, fun _ => zero_mem _, fun _ => zero_mem _, by simp⟩

lemma rows_card_cells {d t : ℕ} (htd : t ≤ d) : (rowsCells d t).card = d * t := by
  have : rowsCells d t = (Finset.univ.filter fun a : Fin d => a.val < t) ×ˢ Finset.univ := by
    ext c
    simp [rowsCells]
  rw [this, Finset.card_product, rows_card_filter htd, Finset.card_univ, Fintype.card_fin,
    mul_comm]

/-- **Proposition `pr:rows`, dimension.**  The matrices supported on the first `t` rows form a
space of dimension `d t`. -/
theorem rows_finrank {d t : ℕ} (htd : t ≤ d) : finrank K (rowsSpace K d t) = d * t := by
  rw [rowsSpace, finrank_coordSpace, rows_card_cells htd]

/-- **Proposition `pr:rows`, dimension for `d = 2t`**: `⌊d²/2⌋`. -/
theorem rows_finrank_half {d t : ℕ} (hdt : d = 2 * t) :
    finrank K (rowsSpace K d t) = d * d / 2 := by
  rw [rows_finrank (by omega), hdt]
  rw [show 2 * t * (2 * t) = 2 * (2 * t * t) by ring, Nat.mul_div_cancel_left _ two_pos]

/-- If the rows of `M` with index `≥ t` are unit rows, `det M` is the determinant of the top-left
`t × t` block. -/
lemma rows_det_block {R : Type*} [CommRing R] {d t : ℕ} (htd : t ≤ d)
    (M : Matrix (Fin d) (Fin d) R) (hM : ∀ a : Fin d, t ≤ a.val → M a = Pi.single a 1) :
    M.det = (M.submatrix (Fin.castLE htd) (Fin.castLE htd)).det := by
  classical
  let e : Fin t ⊕ Fin (d - t) ≃ Fin d := finSumFinEquiv.trans (finCongr (by omega))
  have hel : ∀ i, e (Sum.inl i) = Fin.castLE htd i := fun i => by
    ext; simp [e]
  have her : ∀ j, t ≤ (e (Sum.inr j)).val := fun j => by
    simp [e]
  rw [← Matrix.det_submatrix_equiv_self e M]
  have : M.submatrix e e = Matrix.fromBlocks (M.submatrix (Fin.castLE htd) (Fin.castLE htd))
      (M.submatrix (Fin.castLE htd) (fun j => e (Sum.inr j))) 0 1 := by
    ext (i | i) (j | j)
    · simp [hel]
    · simp [hel]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [hM _ (her i), Pi.single_apply, ite_eq_right]
      intro h
      have := e.injective h
      simp at this
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      rw [hM _ (her i), Pi.single_apply]
      by_cases hij : i = j
      · simp [hij]
      · rw [ite_eq_right, ite_eq_right hij]
        intro h
        exact hij (Sum.inr_injective (e.injective h).symm)
  rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- **Proposition `pr:rows`, lower bound.**  Over any field, for `t ≤ d` and `U` the space of
matrices supported on the first `t` rows, `R_{Det_d}(U, U) ≥ binom (2t) t`: the translation
with last rows `(0 I)` and the matrix units of the top-left `t × t` block give `det (S + T)`. -/
theorem rows_not_cutLE {d t : ℕ} (htd : t ≤ d) :
    ¬ CutLE (detPoly K d) (rowsSpace K d t) (rowsSpace K d t) ((2 * t).choose t - 1) := by
  classical
  intro h
  let e : Fin (t * t) ≃ Fin t × Fin t := finProdFinEquiv.symm
  let cell : Fin (t * t) → Fin d × Fin d := fun k =>
    (Fin.castLE htd (e k).1, Fin.castLE htd (e k).2)
  let A : Fin (t * t) → Fin d × Fin d → K := fun k => Pi.single (cell k) 1
  let Z : Fin d × Fin d → K := fun c => if t ≤ c.1.val ∧ c.1 = c.2 then 1 else 0
  have hA : ∀ k, A k ∈ rowsSpace K d t := fun k =>
    single_mem_coordSpace (by simp [rowsCells, cell])
  have hsep := h Z (t * t) (t * t) A A hA hA
  rw [rows_restr_eq] at hsep
  set Ent : Matrix (Fin d) (Fin d) (MvPolynomial (Fin (t * t) ⊕ Fin (t * t)) K) :=
    Matrix.of fun a b => C (Z (a, b)) +
      ∑ i, C (A i (a, b)) * X (Sum.inl i) + ∑ j, C (A j (a, b)) * X (Sum.inr j) with hEnt
  have hcellv : ∀ k, (cell k).1.val < t := fun k => (e k).1.2
  have hrow : ∀ a : Fin d, t ≤ a.val → Ent a = Pi.single a 1 := by
    intro a ha
    funext b
    have h0 : ∀ k, A k (a, b) = 0 := by
      intro k
      simp only [A, Pi.single_apply]
      rw [ite_eq_right]
      intro hk
      have := hcellv k
      rw [← hk] at this
      simp only at this
      omega
    simp only [hEnt, Matrix.of_apply, h0, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Z, Pi.single_apply]
    by_cases hb : b = a
    · simp [hb, ha]
    · simp [hb, Ne.symm hb]
  let ψ : SVar t ≃ Fin (t * t) ⊕ Fin (t * t) := Equiv.sumCongr e.symm e.symm
  have hsum : ∀ (i j : Fin t) (f : Fin (t * t) → Fin (t * t) ⊕ Fin (t * t)),
      ∑ k, C (A k (Fin.castLE htd i, Fin.castLE htd j)) * X (f k) =
        (X (f (e.symm (i, j))) : MvPolynomial (Fin (t * t) ⊕ Fin (t * t)) K) := by
    intro i j f
    rw [Finset.sum_eq_single (e.symm (i, j))]
    · simp [A, cell]
    · intro k _ hk
      simp only [A, Pi.single_apply]
      rw [ite_eq_right, map_zero, zero_mul]
      intro hc
      apply hk
      have h1 : Fin.castLE htd i = Fin.castLE htd (e k).1 := congrArg Prod.fst hc
      have h2 : Fin.castLE htd j = Fin.castLE htd (e k).2 := congrArg Prod.snd hc
      rw [Equiv.eq_symm_apply]
      exact Prod.ext (Fin.castLE_injective htd h1).symm (Fin.castLE_injective htd h2).symm
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  have hsub : Ent.submatrix (Fin.castLE htd) (Fin.castLE htd) =
      (rename ψ).mapMatrix (sumMat K t) := by
    ext i j
    simp only [Matrix.submatrix_apply, hEnt, Matrix.of_apply, AlgHom.mapMatrix_apply,
      Matrix.map_apply, sumMat, map_add, rename_X, hsum]
    have hZ : Z (Fin.castLE htd i, Fin.castLE htd j) = 0 := by
      simp only [Z, Fin.val_castLE]
      rw [ite_eq_right]
      omega
    rw [hZ, map_zero, zero_add]
    rfl
  have hdet : Ent.det = rename ψ (sumMat K t).det := by
    rw [rows_det_block htd Ent hrow, hsub, ← AlgHom.map_det]
  rw [hdet] at hsep
  have hsep' : Sep (Set.range (Sum.inl : _ → SVar t)) (sumMat K t).det
      ((2 * t).choose t - 1) := by
    have := hsep.aeval (fun v => (X (ψ.symm v) : MvPolynomial (SVar t) K))
      (S' := Set.range Sum.inl) ?_ ?_
    · rwa [aeval_rename, show ((fun v => (X (ψ.symm v) : MvPolynomial (SVar t) K)) ∘ ψ) = X from
        funext fun x => by simp, aeval_X_left_apply] at this
    · rintro _ ⟨k, rfl⟩
      exact X_mem_supported.mpr ⟨e k, rfl⟩
    · rintro (k | k) hk
      · exact absurd ⟨k, rfl⟩ hk
      · exact X_mem_supported.mpr (by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h)
  have h1 := choose_le_of_sep_det_sumMat hsep'
  have h2 : 0 < (2 * t).choose t := Nat.choose_pos (by omega)
  omega

/-- **Proposition `pr:rows`.**  Over any field, for `t ≤ d` and `U` the space of matrices
supported on the first `t` rows, `R_{Det_d}(U, U) = binom (2t) t`. -/
theorem rows_rank_eq {d t : ℕ} (htd : t ≤ d) (w : ℕ) :
    CutLE (detPoly K d) (rowsSpace K d t) (rowsSpace K d t) w ↔ (2 * t).choose t ≤ w := by
  refine ⟨fun h => ?_, fun h => (rows_cutLE htd).mono le_rfl le_rfl h⟩
  by_contra hlt
  exact rows_not_cutLE htd (h.mono le_rfl le_rfl (by omega))

/-- **The remark after Proposition `pr:rows`.**  For `t = ⌊d/2⌋` (the case of interest is odd
`d`), there are spaces `U = V` of dimension `⌊d²/2⌋` with `R_{Det_d}(U, V) ≤ binom (2t+2) (t+1)`:
subspaces of the matrices supported on the first `t + 1` rows. -/
theorem rows_odd_cutLE {d : ℕ} (hd : 1 ≤ d) :
    ∃ U V : Submodule K (Fin d × Fin d → K), finrank K U = d * d / 2 ∧
      finrank K V = d * d / 2 ∧
      CutLE (detPoly K d) U V ((2 * (d / 2 + 1)).choose (d / 2 + 1)) := by
  classical
  have htd : d / 2 + 1 ≤ d := by omega
  have hcard : d * d / 2 ≤ (rowsCells d (d / 2 + 1)).card := by
    rw [rows_card_cells htd]
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' d
    · subst hk
      rw [show 2 * k * (2 * k) = 2 * (2 * k * k) by ring, Nat.mul_div_cancel_left _ two_pos,
        show 2 * k / 2 = k by omega]
      nlinarith
    · subst hk
      have : (2 * k + 1) / 2 = k := by omega
      rw [this, show (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 by ring]
      have : (2 * (2 * k * k + 2 * k) + 1) / 2 = 2 * k * k + 2 * k := by omega
      rw [this]
      nlinarith
  obtain ⟨D, hD, hDc⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨coordSpace D, coordSpace D, ?_, ?_, ?_⟩
  · rw [finrank_coordSpace, hDc]
  · rw [finrank_coordSpace, hDc]
  · exact (rows_cutLE htd).mono (coordSpace_mono hD) (coordSpace_mono hD) le_rfl

end Rows

section Slice

variable {F : Type*} [Field F]

/-- Injectivity of `x ↦ M x` survives the extension of scalars to `K`. -/
lemma slice_injective_map {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (K : Type*)
    [Field K] [Algebra F K] (M : Matrix ι κ F) (hM : Function.Injective M.mulVec) :
    Function.Injective (M.map (algebraMap F K)).mulVec := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' M)
    (LinearMap.ker_eq_bot.mpr hM)
  set L := LinearMap.toMatrix' g with hLdef
  have hL : L * M = 1 := by
    have : L * LinearMap.toMatrix' (Matrix.toLin' M) = 1 := by
      rw [hLdef, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
    rwa [LinearMap.toMatrix'_toLin'] at this
  have hLK : (L.map (algebraMap F K)) * (M.map (algebraMap F K)) = 1 := by
    rw [← Matrix.map_mul, hL, Matrix.map_one _ (map_zero _) (map_one _)]
  intro x y hxy
  have := congrArg (L.map (algebraMap F K)).mulVec hxy
  simpa [Matrix.mulVec_mulVec, hLK] using this

/-- The preimage of a subspace under an injective linear map: `dim f⁻¹(E) ≥ dim E + dim V -
dim W`. -/
lemma slice_finrank_comap {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) (E : Submodule K W) :
    finrank K E + finrank K V ≤ finrank K (E.comap f) + finrank K W := by
  have h1 : finrank K (E.comap f) = finrank K ((E.comap f).map f) :=
    (Submodule.equivMapOfInjective f hf _).finrank_eq
  have h2 : (E.comap f).map f = LinearMap.range f ⊓ E := Submodule.map_comap_eq f E
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) E
  have h4 : finrank K ↥(LinearMap.range f ⊔ E) ≤ finrank K W := Submodule.finrank_le _
  have h5 : finrank K (LinearMap.range f) = finrank K V := LinearMap.finrank_range_of_inj hf
  rw [h1, h2]
  omega

/-- The substitution `x ↦ φ(Z + Σ a_i A_i + Σ b_j B_j)` for an affine map `φ(X) = MX + c`. -/
lemma slice_subst {σ : Type*} {d m m' : ℕ} (K : Type*) [Field K] [Algebra F K]
    (M : Matrix σ (Fin d × Fin d) F) (c : σ → F) (Z : Fin d × Fin d → K)
    (A : Fin m → Fin d × Fin d → K) (B : Fin m' → Fin d × Fin d → K) (s : σ) :
    aeval (fun x => C (Z x) + ∑ i, C (A i x) * X (Sum.inl i) + ∑ j, C (B j x) * X (Sum.inr j) :
        Fin d × Fin d → MvPolynomial (Fin m ⊕ Fin m') K)
      (∑ ij, C (M s ij) * X ij + C (c s)) =
    C (((M.map (algebraMap F K)) *ᵥ Z) s + algebraMap F K (c s)) +
      ∑ i, C (((M.map (algebraMap F K)) *ᵥ A i) s) * X (Sum.inl i) +
      ∑ j, C (((M.map (algebraMap F K)) *ᵥ B j) s) * X (Sum.inr j) := by
  simp only [map_add, map_sum, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x i => C ((algebraMap F K) (M s x)) * (C (A i x) * X (Sum.inl i))),
    Finset.sum_comm (f := fun x j => C ((algebraMap F K) (M s x)) * (C (B j x) * X (Sum.inr j)))]
  simp only [← mul_assoc]
  ring

/-- **Proposition `pr:slice`.**  Let `F` be any field, `d ≥ 4`, `0 ≤ p ≤ d²/2`, and let `H` be an
ROABP over `F` of width `w` on `n = d² + p` variables `σ`, in any order.  Suppose that
`H (φ X) = λ Det_d (X)` for an injective affine map `φ(X) = M X + c` from `Mat_d(F)` to `F^σ`
and some `λ ≠ 0`.  Then `w ≥ B_t` with `t = ⌊(d² - p)/(2d)⌋`. -/
theorem slice_bound {σ : Type*} [Fintype σ] [DecidableEq σ] {d p n w : ℕ} (hd : 4 ≤ d)
    (hp : 2 * p ≤ d * d) (hn : n = d * d + p) (H : Roabp F σ n w)
    (M : Matrix σ (Fin d × Fin d) F) (hM : Function.Injective M.mulVec) (c : σ → F)
    (lam : F) (hlam : lam ≠ 0)
    (hH : aeval (fun s => ∑ ij, C (M s ij) * X ij + C (c s)) H.eval = C lam * detPoly F d) :
    B ((d * d - p) / (2 * d)) ≤ w := by
  classical
  set K := AlgebraicClosure F
  set t := (d * d - p) / (2 * d) with htdef
  set k := n / 2 with hkdef
  set MK : Matrix σ (Fin d × Fin d) K := M.map (algebraMap F K) with hMKdef
  have hMK : Function.Injective MK.mulVec := slice_injective_map K M hM
  set Pre : Finset σ := Finset.univ.filter fun s => (H.order.symm s).val < k with hPredef
  have hPre : ∀ s, s ∈ H.order '' {i | i.val < k} ↔ s ∈ Pre := by
    intro s
    simp only [hPredef, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image,
      Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨i, hi, rfl⟩; simpa using hi, fun h => ⟨_, h, by simp⟩⟩
  have hcardσ : Fintype.card σ = n := by
    rw [← Fintype.card_congr H.order, Fintype.card_fin]
  have hcardPre : Pre.card = k := by
    have : Pre = (Finset.univ.filter fun i : Fin n => i.val < k).map H.order.toEmbedding := by
      ext s
      simp only [hPredef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      exact ⟨fun h => ⟨_, h, by simp⟩, by rintro ⟨i, hi, rfl⟩; simpa using hi⟩
    rw [this, Finset.card_map, rows_card_filter (by omega)]
  have hcardSuf : Preᶜ.card = n - k := by
    rw [Finset.card_compl, hcardσ, hcardPre]
  set f : (Fin d × Fin d → K) →ₗ[K] (σ → K) := Matrix.toLin' MK with hfdef
  have hf : Function.Injective f := by
    intro x y h
    exact hMK (by simpa [hfdef] using h)
  set U := (coordSpace Pre : Submodule K (σ → K)).comap f with hUdef
  set V := (coordSpace Preᶜ : Submodule K (σ → K)).comap f with hVdef
  -- the cut
  have hcut : CutLE (detPoly K d) U V w := by
    intro Z m m' A B hA hB
    have hAz : ∀ i, ∀ s ∉ Pre, (MK *ᵥ A i) s = 0 := fun i s hs =>
      mem_coordSpace.mp (hA i) s hs
    have hBz : ∀ j, ∀ s ∈ Pre, (MK *ᵥ B j) s = 0 := fun j s hs =>
      mem_coordSpace.mp (hB j) s (by simpa using hs)
    let ent : Fin d × Fin d → MvPolynomial (Fin m ⊕ Fin m') K := fun x =>
      C (Z x) + ∑ i, C (A i x) * X (Sum.inl i) + ∑ j, C (B j x) * X (Sum.inr j)
    let g : σ → MvPolynomial (Fin m ⊕ Fin m') K := fun s =>
      aeval ent (∑ ij, C (M s ij) * X ij + C (c s))
    have hsep := (H.sep_cut k).aeval g (S' := Set.range Sum.inl) ?_ ?_
    · have heq : MvPolynomial.aeval g H.eval =
          C (algebraMap F K lam) * restr (detPoly K d) Z A B := by
        have h1 : MvPolynomial.aeval g H.eval = aeval ent
            (aeval (fun s => ∑ ij, C (M s ij) * X ij + C (c s)) H.eval) := by
          rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [h1, hH, map_mul, aeval_C, MvPolynomial.algebraMap_apply, restr, ← map_detPoly (F := F) K d,
          MvPolynomial.aeval_map_algebraMap]
      rw [heq] at hsep
      have := hsep.C_mul (algebraMap F K lam)⁻¹
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ((map_ne_zero _).mpr hlam), map_one,
        one_mul] at this
    · intro s hs
      rw [hPre] at hs
      simp only [g, ent, slice_subst, ← hMKdef]
      refine add_mem (add_mem (C_mem_supported _) (Subalgebra.sum_mem _ fun i _ =>
        mul_mem (C_mem_supported _) (X_inl_mem i))) (Subalgebra.sum_mem _ fun j _ => ?_)
      rw [hBz j s hs, map_zero, zero_mul]
      exact zero_mem _
    · intro s hs
      rw [hPre] at hs
      simp only [g, ent, slice_subst, ← hMKdef]
      refine add_mem (add_mem (C_mem_supported _) (Subalgebra.sum_mem _ fun i _ => ?_))
        (Subalgebra.sum_mem _ fun j _ => mul_mem (C_mem_supported _) (X_inr_mem j))
      rw [hAz i s hs, map_zero, zero_mul]
      exact zero_mem _
  -- dimensions
  have hMat : finrank K (Fin d × Fin d → K) = d * d := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
  have hσK : finrank K (σ → K) = n := by
    rw [Module.finrank_fintype_fun_eq_card, hcardσ]
  have hU := slice_finrank_comap f hf (coordSpace Pre)
  have hV := slice_finrank_comap f hf (coordSpace Preᶜ)
  rw [finrank_coordSpace, hcardPre, hMat, hσK, ← hUdef] at hU
  rw [finrank_coordSpace, hcardSuf, hMat, hσK, ← hVdef] at hV
  -- arithmetic
  have hd0 : 0 < 2 * d := by omega
  have hdd : 4 * d ≤ d * d := Nat.mul_le_mul_right d hd
  have hmul : t * (2 * d) ≤ d * d - p := Nat.div_mul_le_self _ _
  have hlt : d * d - p < t * (2 * d) + 2 * d := Nat.lt_div_mul_add hd0
  have hX : t * (2 * d) = 2 * (d * t) := by ring
  have ht1 : 1 ≤ t := by
    rw [htdef, Nat.le_div_iff_mul_le hd0]
    omega
  have h2t : 2 * t ≤ d := by
    by_contra hcon
    have h1 := Nat.mul_le_mul_right d (show d + 1 ≤ 2 * t by omega)
    have h2 : (d + 1) * d = d * d + d := by ring
    have h3 : 2 * t * d = 2 * (d * t) := by ring
    omega
  have hd4 : d ≤ 4 * (t + 1) := by
    by_contra hcon
    have h1 := Nat.mul_le_mul_right d (show 4 * (t + 1) + 1 ≤ d by omega)
    have h2 : (4 * (t + 1) + 1) * d = 4 * (d * t) + 5 * d := by ring
    omega
  have hUd : d * t ≤ finrank K U := by omega
  have hVd : d * t ≤ finrank K V := by omega
  exact sharp ht1 h2t hd4 hUd hVd hcut

end Slice

end DetOrbit
