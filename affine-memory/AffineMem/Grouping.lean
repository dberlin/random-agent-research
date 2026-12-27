module

public import AffineMem.Defs

/-! # Grouped copies: ranks of products, uniform laws on subspaces, products of chains

"For the grouped target and budgets the price is `N D`, since all the ranks and capacities
scale by `N`."  Also general tools: the uniform law on a subspace and its push-forwards,
and closure properties of `chainLaws`. -/

@[expose] public section

namespace AffineMemory

open Finset Module

/-! ## Generic linear algebra -/

section Generic

variable {K : Type*} [Field K] {X X₀ Y Y₀ : Type*}
  [AddCommGroup X] [Module K X] [AddCommGroup X₀] [Module K X₀]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Y₀] [Module K Y₀]

/-- Rank–nullity for the restriction of a linear map to a subspace. -/
theorem grp_finrank_map_add_inf_ker [FiniteDimensional K X] (f : X →ₗ[K] Y)
    (V : Submodule K X) :
    finrank K (V.map f) + finrank K (V ⊓ LinearMap.ker f : Submodule K X) = finrank K V := by
  have h := (f.domRestrict V).finrank_range_add_finrank_ker
  have h1 : LinearMap.range (f.domRestrict V) = V.map f := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.domRestrict_apply,
      Subtype.exists, exists_prop]
  have h2 : (LinearMap.ker (f.domRestrict V)).map V.subtype = V ⊓ LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right,
      Submodule.mem_inf]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, h⟩
  have h3 : finrank K ((LinearMap.ker (f.domRestrict V)).map V.subtype) =
      finrank K (LinearMap.ker (f.domRestrict V)) :=
    (Submodule.equivMapOfInjective V.subtype V.injective_subtype _).finrank_eq.symm
  rw [h1] at h
  rw [← h2, h3, h]

variable {N : ℕ}

/-- The dimension of a product of subspaces, the product structure being given by a
jointly bijective family of coordinate maps. -/
theorem grp_finrank_iInf_comap [FiniteDimensional K X₀] (π : Fin N → X →ₗ[K] X₀)
    (hπ : Function.Bijective fun (x : X) (c : Fin N) => π c x)
    (V : Fin N → Submodule K X₀) :
    finrank K (⨅ c, (V c).comap (π c) : Submodule K X) = ∑ c, finrank K (V c) := by
  let L : (⨅ c, (V c).comap (π c) : Submodule K X) →ₗ[K] (∀ c, V c) :=
    { toFun := fun x c => ⟨π c x.1, by
        have := x.2
        rw [Submodule.mem_iInf] at this
        exact this c⟩
      map_add' := fun x y => by
        funext c
        exact Subtype.ext (map_add (π c) x.1 y.1)
      map_smul' := fun a x => by
        funext c
        exact Subtype.ext (map_smul (π c) a x.1) }
  have hL : Function.Bijective L := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply hπ.injective
      funext c
      exact congrArg Subtype.val (congrFun hxy c)
    · intro v
      obtain ⟨x, hx⟩ := hπ.surjective fun c => (v c).1
      refine ⟨⟨x, ?_⟩, ?_⟩
      · rw [Submodule.mem_iInf]
        intro c
        change π c x ∈ V c
        have := congrFun hx c
        simp only at this
        rw [this]
        exact (v c).2
      · funext c
        exact Subtype.ext (congrFun hx c)
  rw [(LinearEquiv.ofBijective L hL).finrank_eq, Module.finrank_pi_fintype]

/-- The image of a product of subspaces under a map acting coordinatewise. -/
theorem grp_map_iInf_comap (π : Fin N → X →ₗ[K] X₀) (π' : Fin N → Y →ₗ[K] Y₀)
    (hπ : Function.Surjective fun (x : X) (c : Fin N) => π c x)
    (hπ' : Function.Injective fun (y : Y) (c : Fin N) => π' c y)
    (f : X →ₗ[K] Y) (f₀ : X₀ →ₗ[K] Y₀) (hf : ∀ c x, π' c (f x) = f₀ (π c x))
    (V : Fin N → Submodule K X₀) :
    (⨅ c, (V c).comap (π c) : Submodule K X).map f =
      ⨅ c, ((V c).map f₀).comap (π' c) := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · rintro ⟨x, hx, rfl⟩ c
    exact ⟨π c x, hx c, (hf c x).symm⟩
  · intro h
    choose v hv hv' using h
    obtain ⟨x, hx⟩ := hπ v
    have hx' : ∀ c, π c x = v c := fun c => congrFun hx c
    refine ⟨x, fun c => by rw [hx' c]; exact hv c, ?_⟩
    apply hπ'
    funext c
    change π' c (f x) = π' c y
    rw [hf, hx' c, hv' c]

/-- Successive kernels of the coordinate maps: the dimension of `U` is the sum of the
dimensions of the graded pieces of the filtration by vanishing of earlier coordinates. -/
theorem grp_finrank_filtration [FiniteDimensional K X] (π : Fin N → X →ₗ[K] X₀)
    (hπ : Function.Injective fun (x : X) (c : Fin N) => π c x) (U : Submodule K X) :
    finrank K U = ∑ n : Fin N,
      finrank K ((U ⊓ ⨅ c : Fin N, ⨅ (_ : c < n), LinearMap.ker (π c)).map (π n)) := by
  set Fil : ℕ → Submodule K X := fun n =>
    U ⊓ ⨅ c : Fin N, ⨅ (_ : (c : ℕ) < n), LinearMap.ker (π c) with hFil
  have hstep : ∀ n : Fin N, finrank K (Fil n) =
      finrank K ((U ⊓ ⨅ c : Fin N, ⨅ (_ : c < n), LinearMap.ker (π c)).map (π n)) +
        finrank K (Fil (n + 1)) := by
    intro n
    have h := grp_finrank_map_add_inf_ker (π n) (Fil n)
    have e : Fil (n + 1) = Fil n ⊓ LinearMap.ker (π n) := by
      ext x
      simp only [hFil, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
      constructor
      · rintro ⟨hU, h⟩
        exact ⟨⟨hU, fun c hc => h c (Nat.lt_succ_of_lt hc)⟩, h n (Nat.lt_succ_self _)⟩
      · rintro ⟨⟨hU, h⟩, hn⟩
        refine ⟨hU, fun c hc => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h' | h'
        · exact h c h'
        · rw [Fin.ext h']
          exact hn
    rw [e, ← h]
    rfl
  have key : ∀ n : ℕ, n ≤ N → finrank K U = (∑ c : Fin N, if (c : ℕ) < n then
      finrank K ((U ⊓ ⨅ c' : Fin N, ⨅ (_ : c' < c), LinearMap.ker (π c')).map (π c)) else 0) +
        finrank K (Fil n) := by
    intro n
    induction n with
    | zero =>
      intro _
      have : Fil 0 = U := by
        simp [hFil]
      rw [this]
      simp
    | succ n ih =>
      intro hn
      have hn' : n < N := hn
      rw [ih hn'.le]
      have := hstep ⟨n, hn'⟩
      simp only at this
      rw [this, ← add_assoc]
      congr 1
      rw [← Finset.sum_erase_add _ _ (mem_univ (⟨n, hn'⟩ : Fin N)),
        ← Finset.sum_erase_add (f := fun c : Fin N => if (c : ℕ) < n + 1 then _ else 0) _
          (mem_univ (⟨n, hn'⟩ : Fin N))]
      simp only [lt_self_iff_false, ite_false, add_zero, Nat.lt_succ_self, ite_true]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      have hne : (c : ℕ) ≠ n := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
      have : (c : ℕ) < n + 1 ↔ (c : ℕ) < n := by omega
      simp only [this]
  have hN := key N le_rfl
  have hbot : Fil N = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    simp only [hFil, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    apply hπ
    funext c
    simp only [map_zero]
    exact hx.2 c c.2
  rw [hbot, finrank_bot, add_zero] at hN
  rw [hN]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp

end Generic

/-! ## Uniform laws -/

section Unif

variable {X : Type*} [Fintype X]

open Classical in
theorem grp_card_filter_mem (S : Set X) : (univ.filter fun x => x ∈ S).card = S.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

open Classical in
theorem grp_sum_unifOn (S : Set X) :
    ∑ x, unifOn S x = (S.ncard : ℝ) * ((S.ncard : ℝ))⁻¹ := by
  unfold unifOn
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, grp_card_filter_mem,
    nsmul_eq_mul]

omit [Fintype X] in
theorem unifOn_nonneg (S : Set X) (x : X) : 0 ≤ unifOn S x := by
  unfold unifOn
  split
  · positivity
  · exact le_rfl

/-- The uniform law on a nonempty set is a law. -/
theorem unifOn_isLaw {S : Set X} (hS : S.Nonempty) : IsLaw (unifOn S) where
  nonneg := unifOn_nonneg S
  sum_one := by
    rw [grp_sum_unifOn]
    have : S.ncard ≠ 0 := (Set.ncard_pos (Set.toFinite S)).mpr hS |>.ne'
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr this)

open Classical in
/-- The entropy of a uniform law is the logarithm of the size of its support. -/
theorem entropyBits_unifOn (S : Set X) :
    entropyBits (unifOn S) = Real.logb 2 (S.ncard : ℝ) := by
  unfold entropyBits unifOn Real.logb
  congr 1
  have : ∀ x, (if x ∈ S then ((S.ncard : ℝ))⁻¹ else 0) *
      Real.log (if x ∈ S then ((S.ncard : ℝ))⁻¹ else 0) =
      if x ∈ S then ((S.ncard : ℝ))⁻¹ * Real.log ((S.ncard : ℝ))⁻¹ else 0 := by
    intro x
    split <;> simp
  simp only [this]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, grp_card_filter_mem,
    nsmul_eq_mul, Real.log_inv]
  rcases Nat.eq_zero_or_pos S.ncard with h | h
  · simp [h]
  · have : (S.ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
    field_simp

end Unif

section UnifSub

variable {M M' : Type*} [AddCommGroup M] [Module (ZMod 2) M]
  [AddCommGroup M'] [Module (ZMod 2) M']

/-- A subspace of dimension `d` over `𝔽₂` has `2^d` elements. -/
theorem grp_ncard_submodule [Finite M] (V : Submodule (ZMod 2) M) :
    (V : Set M).ncard = 2 ^ finrank (ZMod 2) V := by
  rw [← Nat.card_coe_set_eq]
  have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)
  rw [Nat.card_zmod] at this
  exact this

theorem entropyBits_unifOn_submodule' [Fintype M] (V : Submodule (ZMod 2) M) :
    entropyBits (unifOn (V : Set M)) = finrank (ZMod 2) V := by
  rw [entropyBits_unifOn, grp_ncard_submodule]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

open Classical in
/-- The push-forward of the uniform law on a subspace along a linear map is the uniform law
on the image. -/
theorem pushLaw_unifOn_submodule [Fintype M] [Fintype M'] (f : M →ₗ[ZMod 2] M')
    (V : Submodule (ZMod 2) M) :
    pushLaw f (unifOn (V : Set M)) = unifOn ((V.map f : Submodule (ZMod 2) M') : Set M') := by
  funext y
  have hsum : pushLaw f (unifOn (V : Set M)) y =
      (({x : M | f x = y ∧ x ∈ V}).ncard : ℝ) * (((V : Set M).ncard : ℝ))⁻¹ := by
    unfold pushLaw unifOn
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      Finset.filter_filter, ← Set.ncard_coe_finset]
    congr 3
    ext x
    simp
  rw [hsum]
  unfold unifOn
  split
  · rename_i hy
    obtain ⟨x0, hx0, rfl⟩ := hy
    have hset : {x : M | f x = f x0 ∧ x ∈ V} =
        (fun x => x + x0) '' ((V ⊓ LinearMap.ker f : Submodule (ZMod 2) M) : Set M) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, Submodule.mem_inf,
        LinearMap.mem_ker]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨x - x0, ⟨V.sub_mem h2 hx0, by rw [map_sub, h1, sub_self]⟩, sub_add_cancel _ _⟩
      · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
        exact ⟨by rw [map_add, hz0, zero_add], V.add_mem hz hx0⟩
    rw [hset, Set.ncard_image_of_injective _ (add_left_injective x0), grp_ncard_submodule,
      grp_ncard_submodule, grp_ncard_submodule, ← grp_finrank_map_add_inf_ker f V]
    push_cast
    rw [pow_add]
    have h2 : ((2 : ℝ) ^ finrank (ZMod 2) (V ⊓ LinearMap.ker f : Submodule (ZMod 2) M)) ≠ 0 := by
      positivity
    have h3 : ((2 : ℝ) ^ finrank (ZMod 2) (V.map f)) ≠ 0 := by positivity
    field_simp
  · rename_i hy
    have : {x : M | f x = y ∧ x ∈ V} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl hx
      exact hy ⟨x, hx, rfl⟩
    rw [this]
    simp

end UnifSub

/-! ## Copies -/

section Copies

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

theorem copyMap_bijective (N : ℕ) (κ : Fin s → Type) :
    Function.Bijective fun (y : Blocks (κN N κ)) (c : Fin N) => copyMap N κ c y := by
  constructor
  · intro y y' h
    funext i ⟨c, a⟩
    exact congrFun (congrFun (congrFun h c) i) a
  · intro v
    exact ⟨fun i p => v p.1 i p.2, rfl⟩

/-- Extract copy `c` from a projected grouped word. -/
def copyB (N : ℕ) (κ : Fin s → Type) (B : Finset (Fin s)) (c : Fin N) :
    (∀ i : B, κN N κ i → ZMod 2) →ₗ[ZMod 2] (∀ i : B, κ i → ZMod 2) where
  toFun y := fun i a => y i (c, a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem copyB_bijective (N : ℕ) (κ : Fin s → Type) (B : Finset (Fin s)) :
    Function.Bijective fun (y : ∀ i : B, κN N κ i → ZMod 2) (c : Fin N) => copyB N κ B c y := by
  constructor
  · intro y y' h
    funext i ⟨c, a⟩
    exact congrFun (congrFun (congrFun h c) i) a
  · intro v
    exact ⟨fun i p => v p.1 i p.2, rfl⟩

theorem copyB_projB (N : ℕ) (κ : Fin s → Type) (B : Finset (Fin s)) (c : Fin N)
    (y : Blocks (κN N κ)) :
    copyB N κ B c (projB (κN N κ) B y) = projB κ B (copyMap N κ c y) := rfl

variable {N : ℕ} (V : Fin N → Submodule (ZMod 2) (Blocks κ))

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem powN_eq_prodN (N : ℕ) (C : Submodule (ZMod 2) (Blocks κ)) :
    powN N C = prodN (fun _ : Fin N => C) := rfl

omit [∀ i, DecidableEq (κ i)] in
theorem finrank_prodN : finrank (ZMod 2) (prodN V) = ∑ c, finrank (ZMod 2) (V c) :=
  grp_finrank_iInf_comap (copyMap N κ) (copyMap_bijective N κ) V

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem map_projB_prodN (B : Finset (Fin s)) :
    (prodN V).map (projB (κN N κ) B) =
      ⨅ c, ((V c).map (projB κ B)).comap (copyB N κ B c) :=
  grp_map_iInf_comap (copyMap N κ) (copyB N κ B) (copyMap_bijective N κ).surjective
    (copyB_bijective N κ B).injective _ _ (copyB_projB N κ B) V

omit [∀ i, DecidableEq (κ i)] in
theorem rankB_prodN (B : Finset (Fin s)) : rankB B (prodN V) = ∑ c, rankB B (V c) := by
  unfold rankB
  rw [map_projB_prodN]
  exact grp_finrank_iInf_comap (copyB N κ B) (copyB_bijective N κ B) _

omit [∀ i, DecidableEq (κ i)] in
theorem gapJ_prodN (J : Finset ℕ) : gapJ J (prodN V) = ∑ c, gapJ J (V c) := by
  unfold gapJ
  simp only [rankB_prodN, finrank_prodN, Nat.cast_sum]
  rw [Finset.sum_comm, Finset.sum_sub_distrib]

theorem wsum_wN (N : ℕ) (w : ℕ → ℕ) (J : Finset ℕ) : wsum (wN N w) J = N * wsum w J := by
  unfold wsum wN
  rw [Finset.mul_sum]

omit [∀ i, DecidableEq (κ i)] in
theorem gapJ_powN (J : Finset ℕ) (C : Submodule (ZMod 2) (Blocks κ)) (N : ℕ) :
    gapJ J (powN N C) = N * gapJ J C := by
  rw [powN_eq_prodN, gapJ_prodN]
  simp

omit [∀ i, DecidableEq (κ i)] in
theorem priceD_powN (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ) (N : ℕ) :
    priceD (powN N C) (wN N w) = N * priceD C w := by
  unfold priceD
  have hmono : Monotone fun z : ℤ => (N : ℤ) * z := fun a b h =>
    mul_le_mul_of_nonneg_left h (Int.natCast_nonneg N)
  refine Eq.trans ?_ (Finset.apply_sup'_eq_sup'_comp ⟨∅, empty_mem_cutSets s⟩
    (fun z : ℤ => (N : ℤ) * z) (fun a b => hmono.map_sup a b)).symm
  refine Finset.sup'_congr _ rfl fun J _ => ?_
  simp only [Function.comp_apply, gapJ_powN, wsum_wN]
  push_cast
  ring

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem prodN_le_powN {C : Submodule (ZMod 2) (Blocks κ)} (h : ∀ c, V c ≤ C) :
    prodN V ≤ powN N C :=
  iInf_mono fun c => Submodule.comap_mono (h c)

omit [∀ i, DecidableEq (κ i)] in
theorem ncard_submodule (V : Submodule (ZMod 2) (Blocks κ)) :
    (V : Set (Blocks κ)).ncard = 2 ^ finrank (ZMod 2) V :=
  grp_ncard_submodule V

theorem srcLaw_isLaw (C : Submodule (ZMod 2) (Blocks κ)) : IsLaw (srcLaw C) :=
  unifOn_isLaw ⟨0, C.zero_mem⟩

theorem entropyBits_unifOn_submodule (V : Submodule (ZMod 2) (Blocks κ)) :
    entropyBits (unifOn (V : Set (Blocks κ))) = finrank (ZMod 2) V :=
  entropyBits_unifOn_submodule' V

/-- The marginal of a uniform law on a subspace is uniform on the projection. -/
theorem margB_unifOn_submodule (B : Finset (Fin s)) (V : Submodule (ZMod 2) (Blocks κ)) :
    margB B (unifOn (V : Set (Blocks κ))) =
      unifOn ((V.map (projB κ B) : Submodule (ZMod 2) (∀ i : B, κ i → ZMod 2)) :
        Set (∀ i : B, κ i → ZMod 2)) :=
  pushLaw_unifOn_submodule (projB κ B) V

theorem entropyBits_margB_unifOn (B : Finset (Fin s)) (V : Submodule (ZMod 2) (Blocks κ)) :
    entropyBits (margB B (unifOn (V : Set (Blocks κ)))) = rankB B V := by
  rw [margB_unifOn_submodule, entropyBits_unifOn_submodule']
  rfl

end Copies

/-! ## Operations on chains -/

section Chains

variable {s : ℕ}

/-- Larger budgets allow more chains. -/
theorem chainLaws_mono {Z : Fin s → Type} [∀ i, Fintype (Z i)] {w w' : ℕ → ℕ}
    (h : ∀ j, w j ≤ w' j) : chainLaws Z w ⊆ chainLaws Z w' := by
  rintro _ ⟨c, rfl⟩
  exact ⟨{ m := c.m, m_zero := c.m_zero, m_last := c.m_last
           m_le := fun j h0 hs =>
             (c.m_le j h0 hs).trans (Nat.pow_le_pow_right (by norm_num) (h j))
           K := c.K, K_nonneg := c.K_nonneg, K_sum := c.K_sum }, rfl⟩

/-- Chain laws are invariant under blockwise bijections of the output alphabets. -/
theorem chainLaws_equiv {Z Z' : Fin s → Type} [∀ i, Fintype (Z i)] [∀ i, Fintype (Z' i)]
    {w : ℕ → ℕ} (e : ∀ i, Z i ≃ Z' i) {Q : (∀ i, Z i) → ℝ} (h : Q ∈ chainLaws Z w) :
    (fun y' : ∀ i, Z' i => Q (fun i => (e i).symm (y' i))) ∈ chainLaws Z' w := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨{ m := c.m, m_zero := c.m_zero, m_last := c.m_last, m_le := c.m_le
            K := fun i u y t => c.K i u ((e i).symm y) t
            K_nonneg := fun i u y t => c.K_nonneg i u _ t
            K_sum := fun i u => ?_ }, rfl⟩
  rw [← c.K_sum i u]
  exact Fintype.sum_equiv (e i).symm _ _ (fun y => rfl)

theorem grp_sum4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → C → ℝ) (g : B → D → ℝ) :
    ∑ y : A × B, ∑ t : C × D, f y.1 t.1 * g y.2 t.2 =
      (∑ a, ∑ c, f a c) * (∑ b, ∑ d, g b d) := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Products of chains on independent groups of coordinates: state cardinalities multiply,
so budgets add. -/
theorem chainLaws_prod {Z₁ Z₂ : Fin s → Type} [∀ i, Fintype (Z₁ i)] [∀ i, Fintype (Z₂ i)]
    {w₁ w₂ : ℕ → ℕ} {Q₁ : (∀ i, Z₁ i) → ℝ} (h₁ : Q₁ ∈ chainLaws Z₁ w₁)
    {Q₂ : (∀ i, Z₂ i) → ℝ} (h₂ : Q₂ ∈ chainLaws Z₂ w₂) :
    (fun y : ∀ i, Z₁ i × Z₂ i => Q₁ (fun i => (y i).1) * Q₂ (fun i => (y i).2)) ∈
      chainLaws (fun i => Z₁ i × Z₂ i) (fun j => w₁ j + w₂ j) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  refine ⟨{ m := fun j => c₁.m j * c₂.m j
            m_zero := by rw [c₁.m_zero, c₂.m_zero]
            m_last := by rw [c₁.m_last, c₂.m_last]
            m_le := fun j h0 hs => by
              rw [pow_add]
              exact Nat.mul_le_mul (c₁.m_le j h0 hs) (c₂.m_le j h0 hs)
            K := fun i u y t =>
              c₁.K i (finProdFinEquiv.symm u).1 y.1 (finProdFinEquiv.symm t).1 *
                c₂.K i (finProdFinEquiv.symm u).2 y.2 (finProdFinEquiv.symm t).2
            K_nonneg := fun i u y t => mul_nonneg (c₁.K_nonneg _ _ _ _) (c₂.K_nonneg _ _ _ _)
            K_sum := fun i u => ?_ }, ?_⟩
  · have hre : ∀ y : Z₁ i × Z₂ i,
        (∑ t : Fin (c₁.m i.succ * c₂.m i.succ),
          c₁.K i (finProdFinEquiv.symm u).1 y.1 (finProdFinEquiv.symm t).1 *
            c₂.K i (finProdFinEquiv.symm u).2 y.2 (finProdFinEquiv.symm t).2) =
        ∑ t : Fin (c₁.m i.succ) × Fin (c₂.m i.succ),
          c₁.K i (finProdFinEquiv.symm u).1 y.1 t.1 *
            c₂.K i (finProdFinEquiv.symm u).2 y.2 t.2 := fun y =>
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun t => rfl)
    simp only [hre]
    rw [grp_sum4 (fun a c => c₁.K i (finProdFinEquiv.symm u).1 a c)
      (fun b d => c₂.K i (finProdFinEquiv.symm u).2 b d), c₁.K_sum, c₂.K_sum, mul_one]
  · funext y
    let E : (∀ j : Fin (s + 1), Fin (c₁.m j * c₂.m j)) ≃
        (∀ j : Fin (s + 1), Fin (c₁.m j)) × (∀ j : Fin (s + 1), Fin (c₂.m j)) :=
      { toFun := fun τ => (fun j => (finProdFinEquiv.symm (τ j)).1,
          fun j => (finProdFinEquiv.symm (τ j)).2)
        invFun := fun p j => finProdFinEquiv (p.1 j, p.2 j)
        left_inv := fun τ => by
          funext j
          exact finProdFinEquiv.apply_symm_apply (τ j)
        right_inv := fun p => by
          simp only [Equiv.symm_apply_apply] }
    change (∑ τ : (∀ j : Fin (s + 1), Fin (c₁.m j * c₂.m j)), ∏ i : Fin s,
        (c₁.K i (finProdFinEquiv.symm (τ i.castSucc)).1 (y i).1
            (finProdFinEquiv.symm (τ i.succ)).1 *
          c₂.K i (finProdFinEquiv.symm (τ i.castSucc)).2 (y i).2
            (finProdFinEquiv.symm (τ i.succ)).2)) =
      c₁.law (fun i => (y i).1) * c₂.law (fun i => (y i).2)
    unfold Chain.law
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    simp only [← Finset.prod_mul_distrib]
    exact Fintype.sum_equiv E _ _ fun τ => rfl

end Chains

end AffineMemory

end
