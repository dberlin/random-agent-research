module

public import FilteredWords.Compress

@[expose] public section

/-! # The wedge test, tensor products, and the binomial lower bound (note §6)

* `wedgeTest_ne_zero_iff`: for a `p`-set `P` and a query `Y`, wedging the `p`-wedge of `P` with
  the wedge of `Y` is a linear test whose value is nonzero exactly when `P` is disjoint from `Y`
  and `P ∪ Y` is independent (repeated labels give zero).
* `finrank_wedgeSpace`: the `p`-wedges live in a space of dimension `D = binom(k, p)`.
* `compress_wedgeTest_ne_zero_iff`: combined with the Vandermonde compression of `Compress.lean`,
  the test on compressed columns over `F(z)` decides `Disjoint P Y ∧ (P ∪ Y independent over F)`
  whenever `|P| + |Y| ≤ k`.
* `tensorTest_ne_zero_iff`, `piTensorTest_ne_zero_iff` and the `finrank` lemmas: several
  representations over the same field, combined by tensor products (simultaneous success,
  product dimension).
* `binomial_records_lower_bound`: even constant relative error below one needs `binom(k, p)`
  records (all `p`-subsets of a basis, queried by complements).
-/

namespace FilteredWords

open Module

/-! ### Exterior products of families -/

section Wedge

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

/-- Over a field, the exterior product of a family of vectors is nonzero iff the family is
linearly independent. -/
theorem ιMulti_ne_zero_iff {n : ℕ} (w : Fin n → M) :
    ExteriorAlgebra.ιMulti K n w ≠ 0 ↔ LinearIndependent K w := by
  constructor
  · intro h
    by_contra hw
    exact h (AlternatingMap.map_linearDependent _ w hw)
  · intro hw
    have hli := exteriorPower.ιMulti_family_linearIndependent_field (n := n) hw
    let s0 : Set.powersetCard (Fin n) n :=
      Set.powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin n)).toOrderEmbedding
    have hne := hli.ne_zero s0
    have heq : exteriorPower.ιMulti_family K n w s0 = exteriorPower.ιMulti K n w := by
      simp only [exteriorPower.ιMulti_family, s0, Equiv.symm_apply_apply]
      rfl
    rw [heq] at hne
    intro h
    apply hne
    ext
    simpa using h

variable {ι : Type*} [LinearOrder ι]

/-- The `p`-wedge `u P` of a record `P` (a `p`-set of labels, in increasing order). -/
noncomputable def wedgeRec (v : ι → M) (p : ℕ) (P : Finset ι) (hP : P.card = p) :
    ⋀[K]^p M :=
  exteriorPower.ιMulti K p (fun a => v (P.orderEmbOfFin hP a))

/-- The linear test `ℓ Y` of a query `Y`: right multiplication by the wedge of `Y`. -/
noncomputable def wedgeTest (v : ι → M) (p : ℕ) (Y : Finset ι) :
    ⋀[K]^p M →ₗ[K] ExteriorAlgebra K M :=
  LinearMap.mulRight K (ExteriorAlgebra.ιMulti K Y.card (fun b => v (Y.orderEmbOfFin rfl b)))
    ∘ₗ (⋀[K]^p M).subtype

/-- The labels of `P` followed by those of `Y`. -/
noncomputable def appendLabels {p : ℕ} (P Y : Finset ι) (hP : P.card = p) :
    Fin (p + Y.card) → ι :=
  Fin.append (P.orderEmbOfFin hP) (Y.orderEmbOfFin rfl)

lemma wedgeTest_wedgeRec (v : ι → M) {p : ℕ} (P Y : Finset ι) (hP : P.card = p) :
    wedgeTest (K := K) v p Y (wedgeRec v p P hP) =
      ExteriorAlgebra.ιMulti K (p + Y.card) (v ∘ appendLabels P Y hP) := by
  simp only [wedgeTest, wedgeRec, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearMap.mulRight_apply, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
  congr 1
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [appendLabels]

lemma appendLabels_injective_iff {p : ℕ} (P Y : Finset ι) (hP : P.card = p) :
    Function.Injective (appendLabels P Y hP) ↔ Disjoint P Y := by
  constructor
  · intro hinj
    rw [Finset.disjoint_left]
    intro x hxP hxY
    have hx1 : x ∈ Set.range (P.orderEmbOfFin hP) := by
      rw [Finset.range_orderEmbOfFin]; exact hxP
    have hx2 : x ∈ Set.range (Y.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hxY
    obtain ⟨a, ha⟩ := hx1
    obtain ⟨b, hb⟩ := hx2
    have h := @hinj (Fin.castAdd Y.card a) (Fin.natAdd p b) (by simp [appendLabels, ha, hb])
    have := congrArg Fin.val h
    simp at this
    omega
  · intro hdis i j hij
    induction i using Fin.addCases with
    | left a =>
      induction j using Fin.addCases with
      | left a' =>
        simp only [appendLabels, Fin.append_left] at hij
        rw [(P.orderEmbOfFin hP).injective hij]
      | right b' =>
        simp only [appendLabels, Fin.append_left, Fin.append_right] at hij
        exact absurd (hij ▸ Y.orderEmbOfFin_mem rfl b')
          (Finset.disjoint_left.mp hdis (P.orderEmbOfFin_mem hP a))
    | right b =>
      induction j using Fin.addCases with
      | left a' =>
        simp only [appendLabels, Fin.append_left, Fin.append_right] at hij
        exact absurd (hij ▸ Y.orderEmbOfFin_mem rfl b)
          (Finset.disjoint_left.mp hdis (P.orderEmbOfFin_mem hP a'))
      | right b' =>
        simp only [appendLabels, Fin.append_right] at hij
        rw [(Y.orderEmbOfFin rfl).injective hij]

lemma range_appendLabels {p : ℕ} (P Y : Finset ι) (hP : P.card = p) :
    Set.range (appendLabels P Y hP) = ((P ∪ Y : Finset ι) : Set ι) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left a => simp [appendLabels, Finset.orderEmbOfFin_mem]
    | right b => simp [appendLabels, Finset.orderEmbOfFin_mem]
  · intro hx
    rw [Finset.coe_union, Set.mem_union] at hx
    rcases hx with hx | hx
    · rw [← Finset.range_orderEmbOfFin P hP] at hx
      obtain ⟨a, rfl⟩ := hx
      exact ⟨Fin.castAdd _ a, by simp [appendLabels]⟩
    · rw [← Finset.range_orderEmbOfFin Y rfl] at hx
      obtain ⟨b, rfl⟩ := hx
      exact ⟨Fin.natAdd _ b, by simp [appendLabels]⟩

/-- `v ∘ appendLabels` is independent iff the labels are disjoint and `v` is independent on
`P ∪ Y`. -/
lemma linearIndependent_append_iff (v : ι → M) {p : ℕ} (P Y : Finset ι) (hP : P.card = p) :
    LinearIndependent K (v ∘ appendLabels P Y hP) ↔
      Disjoint P Y ∧ LinearIndependent K (fun s : (P ∪ Y : Finset ι) => v s) := by
  have key : Function.Injective (appendLabels P Y hP) →
      (LinearIndependent K (v ∘ appendLabels P Y hP) ↔
        LinearIndependent K (fun s : (P ∪ Y : Finset ι) => v s)) := by
    intro hinj
    let e' : Fin (p + Y.card) → (P ∪ Y : Finset ι) := fun i =>
      ⟨appendLabels P Y hP i, by
        have : appendLabels P Y hP i ∈ Set.range (appendLabels P Y hP) := ⟨i, rfl⟩
        rw [range_appendLabels] at this
        exact this⟩
    have hbij : Function.Bijective e' := by
      refine ⟨fun i j h => hinj (congrArg Subtype.val h), fun s => ?_⟩
      have : (s : ι) ∈ Set.range (appendLabels P Y hP) := by
        rw [range_appendLabels]; exact s.2
      obtain ⟨i, hi⟩ := this
      exact ⟨i, Subtype.ext hi⟩
    have := linearIndependent_equiv (R := K) (Equiv.ofBijective e' hbij)
      (f := fun s : (P ∪ Y : Finset ι) => v s)
    exact this
  constructor
  · intro h
    have hinj : Function.Injective (appendLabels P Y hP) :=
      Function.Injective.of_comp h.injective
    exact ⟨(appendLabels_injective_iff P Y hP).mp hinj, (key hinj).mp h⟩
  · rintro ⟨hdis, h⟩
    exact (key ((appendLabels_injective_iff P Y hP).mpr hdis)).mpr h

/-- **The wedge test.** The linear test of `Y` is nonzero on the `p`-wedge of `P` iff `P` is
disjoint from `Y` and the vectors on `P ∪ Y` are linearly independent. -/
theorem wedgeTest_ne_zero_iff (v : ι → M) {p : ℕ} (P Y : Finset ι) (hP : P.card = p) :
    wedgeTest (K := K) v p Y (wedgeRec v p P hP) ≠ 0 ↔
      Disjoint P Y ∧ LinearIndependent K (fun s : (P ∪ Y : Finset ι) => v s) := by
  rw [wedgeTest_wedgeRec, ιMulti_ne_zero_iff, linearIndependent_append_iff]

/-- The `p`-wedges of vectors in `K^k` live in a space of dimension `binom(k, p)`. -/
theorem finrank_wedgeSpace (k p : ℕ) :
    finrank K (⋀[K]^p (Fin k → K)) = k.choose p := by
  rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]

end Wedge

/-! ### Wedge test on compressed columns -/

/-- **Wedge test after compression.** For columns `c` of a linear matroid over `F`, records `P`
of size `p` and queries `Y` with `p + |Y| ≤ k`, the wedge test on the compressed columns (over
`F(z)`, in `⋀^p F(z)^k`, of dimension `binom(k, p)`) is nonzero iff `P` is disjoint from `Y`
and `P ∪ Y` is independent in the original matroid. -/
theorem compress_wedgeTest_ne_zero_iff {F : Type*} [Field F] {ι : Type*} [LinearOrder ι]
    {r k p : ℕ} (c : ι → Fin r → F) (P Y : Finset ι) (hP : P.card = p) (hk : p + Y.card ≤ k) :
    wedgeTest (K := RatFunc F) (compressCol k c) p Y (wedgeRec (compressCol k c) p P hP) ≠ 0 ↔
      Disjoint P Y ∧ LinearIndependent F (fun s : (P ∪ Y : Finset ι) => c s) := by
  rw [wedgeTest_ne_zero_iff]
  have hcard : (P ∪ Y).card ≤ k := (Finset.card_union_le P Y).trans (hP ▸ hk)
  rw [compress_linearIndependent_iff c (P ∪ Y) hcard]

/-! ### Several representations: tensor products -/

section Tensor

variable {K : Type*} [Field K]

open TensorProduct

/-- Over a field, a pure tensor `x ⊗ y` is nonzero iff both factors are nonzero. -/
theorem tmul_ne_zero_iff {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (x : V) (y : W) : x ⊗ₜ[K] y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun hx => h (by simp [hx]), fun hy => h (by simp [hy])⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K hy
    intro h
    have := congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map f g) h
    simp [hf, hg] at this

/-- **Binary tensor test.** The tensor product of two linear tests applied to the tensor product
of two vectors is nonzero iff both tests succeed. -/
theorem tensorTest_ne_zero_iff {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂]
    [Module K W₂] (ℓ₁ : V₁ →ₗ[K] W₁) (ℓ₂ : V₂ →ₗ[K] W₂) (u₁ : V₁) (u₂ : V₂) :
    TensorProduct.map ℓ₁ ℓ₂ (u₁ ⊗ₜ u₂) ≠ 0 ↔ ℓ₁ u₁ ≠ 0 ∧ ℓ₂ u₂ ≠ 0 := by
  rw [TensorProduct.map_tmul, tmul_ne_zero_iff]

/-- The dimension of a binary tensor product is the product of dimensions. -/
theorem finrank_tensor {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
    [Module K V₂] : finrank K (V₁ ⊗[K] V₂) = finrank K V₁ * finrank K V₂ :=
  Module.finrank_tensorProduct

variable {ι : Type*} [Fintype ι]

/-- Over a field, a pure tensor `⨂ w i` of finitely many vectors is nonzero iff every factor is
nonzero. -/
theorem tprod_ne_zero_iff {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (w : ∀ i, V i) : PiTensorProduct.tprod K w ≠ 0 ↔ ∀ i, w i ≠ 0 := by
  constructor
  · intro h i hi
    exact h ((PiTensorProduct.tprod K).map_coord_zero i hi)
  · intro hw
    choose f hf using fun i => Module.Projective.exists_dual_eq_one K (hw i)
    intro h
    have := congrArg
      (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K ι K).compLinearMap f)) h
    simp [hf] at this

/-- **Tensor test for finitely many representations.** The tensor product of linear tests applied
to the tensor product of vectors is nonzero iff every test succeeds (simultaneous success). -/
theorem piTensorTest_ne_zero_iff {V W : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (ℓ : ∀ i, V i →ₗ[K] W i) (u : ∀ i, V i) :
    PiTensorProduct.map ℓ (PiTensorProduct.tprod K u) ≠ 0 ↔ ∀ i, ℓ i (u i) ≠ 0 := by
  rw [PiTensorProduct.map_tprod, tprod_ne_zero_iff]

/-- The dimension of a finite tensor product of finite-dimensional spaces is the product of the
dimensions (the dimension `D` is replaced by the product dimension). -/
theorem finrank_piTensor {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] :
    finrank K (⨂[K] i, V i) = ∏ i, finrank K (V i) := by
  classical
  let b := Basis.piTensorProduct (fun i => Module.Free.chooseBasis K (V i))
  rw [Module.finrank_eq_card_basis b, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => (Module.finrank_eq_card_chooseBasisIndex K (V i)).symm

end Tensor

/-! ### The binomial lower bound -/

section LowerBound

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/-- The extension mass of a query `Y`: the total weight of records `P` disjoint from `Y` with
`P ∪ Y` independent (the quantity the counters estimate). -/
noncomputable def extMass {V : Type*} [AddCommGroup V] [Module F V] (c : ι → V)
    (w : Finset ι → ℝ) (Y : Finset ι) : ℝ := by
  classical exact ∑ P : Finset ι,
    if Disjoint P Y ∧ LinearIndependent F (fun s : (P ∪ Y : Finset ι) => c s) then w P else 0

/-- **Binomial lower bound** (note §6). Take the standard basis of `F^k` as the `k` columns, all
`p`-subsets as records of weight one, and query each complement. Any reweighting
`est` supported on `p`-subsets (nonnegativity is not even needed) whose estimate is within relative error `ε < 1` of the true value
for every complement query has at least `binom(k, p)` records of nonzero weight. -/
theorem binomial_records_lower_bound {k p : ℕ} (est : Finset (Fin k) → ℝ)
    (hest_supp : ∀ P, est P ≠ 0 → P.card = p)
    {ε : ℝ} (hε : ε < 1)
    (herr : ∀ P : Finset (Fin k), P.card = p →
      |extMass (F := F) (fun i : Fin k => (Pi.single i (1 : F) : Fin k → F)) est Pᶜ -
        extMass (F := F) (fun i : Fin k => (Pi.single i (1 : F) : Fin k → F))
          (fun P' => if P'.card = p then 1 else 0) Pᶜ|
        ≤ ε * extMass (F := F) (fun i : Fin k => (Pi.single i (1 : F) : Fin k → F))
          (fun P' => if P'.card = p then 1 else 0) Pᶜ) :
    k.choose p ≤ (Finset.univ.filter fun P : Finset (Fin k) => est P ≠ 0).card := by
  classical
  set e : Fin k → (Fin k → F) := fun i => Pi.single i (1 : F) with he
  -- every family of standard basis vectors on distinct labels is independent
  have hind : ∀ S : Finset (Fin k), LinearIndependent F (fun s : S => e s) := by
    intro S
    have := (Pi.basisFun F (Fin k)).linearIndependent
    have h2 := this.comp (fun s : S => (s : Fin k)) Subtype.val_injective
    convert h2 using 1
    funext s
    simp [he]
  -- for a complement query, the extension mass is the weight of `P` itself
  have hmass : ∀ (w : Finset (Fin k) → ℝ) (P : Finset (Fin k)),
      (∀ P', w P' ≠ 0 → P'.card = P.card) → extMass (F := F) e w Pᶜ = w P := by
    intro w P hw
    unfold extMass
    rw [Finset.sum_eq_single P]
    · simp [hind, disjoint_compl_right]
    · intro P' _ hP'
      by_cases hd : Disjoint P' Pᶜ
      · have hsub : P' ⊆ P := by
          intro x hx
          by_contra hxP
          exact Finset.disjoint_left.mp hd hx (Finset.mem_compl.mpr hxP)
        by_cases hw0 : w P' = 0
        · simp [hw0]
        · exact absurd (Finset.eq_of_subset_of_card_le hsub (hw P' hw0).ge) hP'
      · simp [hd]
    · simp
  have key : ∀ P : Finset (Fin k), P.card = p → est P ≠ 0 := by
    intro P hP
    have h1 := herr P hP
    rw [hmass est P (fun P' h => (hest_supp P' h).trans hP.symm),
      hmass (fun P' => if P'.card = p then 1 else 0) P (by
        intro P' h
        by_contra hne
        rw [hP] at hne
        simp [hne] at h)] at h1
    simp only [hP, ite_true] at h1
    intro h0
    rw [h0] at h1
    norm_num at h1
    linarith
  have hsub : Finset.powersetCard p (Finset.univ : Finset (Fin k)) ⊆
      Finset.univ.filter fun P : Finset (Fin k) => est P ≠ 0 := by
    intro P hP
    rw [Finset.mem_powersetCard] at hP
    simpa using key P hP.2
  have := Finset.card_le_card hsub
  rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this

end LowerBound

end FilteredWords
