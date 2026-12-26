module

public import TwoFlags
public import CoverEnergy
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-! Transport of covers on rectangular coefficient tables. Both the alphabet and
its basis labels can vary with the axis and can be empty. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport
open Classical Module Finset TwoFlags

variable {I F : Type*} [Fintype I] [Field F]
  {X Y Z J K H : I → Type*}

section Action
variable [∀ i, Fintype (X i)]

/-- Apply independent linear maps to the axes, in the original coordinates. -/
def act (L : ∀ i, (X i → F) →ₗ[F] (Y i → F)) :
    ((∀ i, X i) → F) →ₗ[F] ((∀ i, Y i) → F) where
  toFun T y := ∑ x, T x * ∏ i, L i (Pi.basisFun F (X i) (x i)) (y i)
  map_add' T U := by funext y; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c T := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum, mul_assoc]

private theorem basisFun_prod (F : Type*) [Field F] (x : ∀ i, X i) :
    Pi.basisFun F (∀ i, X i) x = fun y => ∏ i, Pi.basisFun F (X i) (x i) (y i) := by
  funext y
  by_cases h : y = x
  · subst y; simp [Pi.basisFun_apply]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [Pi.basisFun_apply, Pi.single_eq_of_ne h]
  exact (prod_eq_zero (mem_univ i) (by rw [Pi.basisFun_apply, Pi.single_eq_of_ne hi])).symm

theorem act_pure (L : ∀ i, (X i → F) →ₗ[F] (Y i → F)) (v : ∀ i, X i → F) :
    act L (fun x => ∏ i, v i (x i)) = fun y => ∏ i, L i (v i) (y i) := by
  funext y
  have axis (i : I) : L i (v i) (y i) = ∑ j, v i j * L i (Pi.basisFun F (X i) j) (y i) := by
    have e := congrArg (fun f => L i f (y i)) ((Pi.basisFun F (X i)).sum_repr (v i))
    simpa only [Pi.basisFun_repr, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply,
      smul_eq_mul] using e.symm
  simp_rw [axis]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]
  rfl

/-- Coordinate restriction and relabelling, with no surjectivity requirement. -/
theorem act_funLeft (f : ∀ i, Y i → X i) (T : (∀ i, X i) → F) :
    act (fun i => LinearMap.funLeft F F (f i)) T = fun y => T (fun i => f i (y i)) := by
  have eq : act (fun i => LinearMap.funLeft F F (f i)) =
      LinearMap.funLeft F F (fun y : ∀ i, Y i => fun i => f i (y i)) := by
    apply (Pi.basisFun F (∀ i, X i)).ext
    intro x
    rw [basisFun_prod, act_pure]
    rfl
  exact DFunLike.congr_fun eq T

theorem act_id (T : (∀ i, X i) → F) : act (fun _ => LinearMap.id) T = T :=
  act_funLeft (fun _ => id) T

variable [∀ i, Fintype (Y i)]

theorem act_comp (L : ∀ i, (X i → F) →ₗ[F] (Y i → F))
    (M : ∀ i, (Y i → F) →ₗ[F] (Z i → F)) :
    (act M).comp (act L) = act (fun i => (M i).comp (L i)) := by
  apply (Pi.basisFun F (∀ i, X i)).ext
  intro x
  rw [LinearMap.comp_apply, basisFun_prod, act_pure, act_pure, act_pure]
  rfl

theorem act_inverse (e : ∀ i, (X i → F) ≃ₗ[F] (Y i → F)) :
    (act (fun i => (e i).toLinearMap)).comp
      (act (fun i => (e i).symm.toLinearMap)) = LinearMap.id := by
  have h : (fun i => (e i).toLinearMap.comp (e i).symm.toLinearMap) =
      fun _ => LinearMap.id := by
    funext i
    exact LinearMap.ext (e i).apply_symm_apply
  rw [act_comp, h]
  exact LinearMap.ext act_id

def actEquiv (e : ∀ i, (X i → F) ≃ₗ[F] (Y i → F)) :
    ((∀ i, X i) → F) ≃ₗ[F] ((∀ i, Y i) → F) :=
  LinearEquiv.ofLinearMap (act (fun i => (e i).toLinearMap))
    (act (fun i => (e i).symm.toLinearMap)) (act_inverse e)
    (act_inverse (fun i => (e i).symm))

end Action

section Coordinates
variable [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]

/-- The basis of the entire table space formed by products of axis basis vectors. -/
def productBasis (a : ∀ i, Basis (J i) F (X i → F)) :
    Basis (∀ i, J i) F ((∀ i, X i) → F) :=
  (Pi.basisFun F (∀ i, J i)).map (actEquiv (fun i => (a i).equivFun)).symm

theorem productBasis_apply (a : ∀ i, Basis (J i) F (X i → F)) (j : ∀ i, J i) :
    productBasis a j = fun x => ∏ i, a i (j i) (x i) := by
  rw [productBasis, Basis.map_apply, basisFun_prod]
  change act (fun i => (a i).equivFun.symm.toLinearMap) _ = _
  rw [act_pure]
  funext x
  apply prod_congr rfl
  intro i _
  have h : (a i).equivFun (a i (j i)) = Pi.basisFun F (J i) (j i) := by
    funext k
    simp [Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  rw [LinearEquiv.coe_coe, ← h, LinearEquiv.symm_apply_apply]

/-- Actual coefficients, not a choice of representation or an abstract support. -/
def coeff (a : ∀ i, Basis (J i) F (X i → F)) (T : (∀ i, X i) → F) (j : ∀ i, J i) : F :=
  (productBasis a).repr T j

theorem coeff_pure (a : ∀ i, Basis (J i) F (X i → F)) (v : ∀ i, X i → F) (j : ∀ i, J i) :
    coeff a (fun x => ∏ i, v i (x i)) j = ∏ i, (a i).repr (v i) (j i) := by
  rw [coeff, productBasis, Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr]
  change act (fun i => (a i).equivFun.toLinearMap) _ j = _
  rw [act_pure]
  simp only [LinearEquiv.coe_coe, Basis.equivFun_apply]

theorem expand (a : ∀ i, Basis (J i) F (X i → F)) (T : (∀ i, X i) → F) :
    (∑ j, coeff a T j • productBasis a j) = T := (productBasis a).sum_repr T

variable [∀ i, Fintype (Y i)] [∀ i, Fintype (K i)]

/-- Product change-of-coordinates formula, including noninvertible axis maps. -/
theorem coeff_act (a : ∀ i, Basis (J i) F (X i → F)) (b : ∀ i, Basis (K i) F (Y i → F))
    (L : ∀ i, (X i → F) →ₗ[F] (Y i → F)) (T : (∀ i, X i) → F) (k : ∀ i, K i) :
    coeff b (act L T) k = ∑ j, coeff a T j * ∏ i, (b i).repr (L i (a i (j i))) (k i) := by
  conv_lhs => rw [← expand a T]
  change (productBasis b).equivFun (act L _) k = _
  rw [map_sum, map_sum, Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, productBasis_apply, act_pure]
  exact congrArg (coeff a T j * ·) (coeff_pure b _ k)

theorem support_act (a : ∀ i, Basis (J i) F (X i → F)) {b : ∀ i, Basis (K i) F (Y i → F)}
    {L : ∀ i, (X i → F) →ₗ[F] (Y i → F)} {T : (∀ i, X i) → F} {k : ∀ i, K i}
    (hk : coeff b (act L T) k ≠ 0) :
    ∃ j, coeff a T j ≠ 0 ∧ ∀ i, (b i).repr (L i (a i (j i))) (k i) ≠ 0 := by
  rw [coeff_act a] at hk
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hk
  obtain ⟨hne, hp⟩ := mul_ne_zero_iff.mp hj
  exact ⟨j, hne, fun i => prod_ne_zero_iff.mp hp i (mem_univ i)⟩

end Coordinates

section Covers
variable [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]

/-- A real threshold allows trimming and rescaling before transport. -/
def Covers (a : ∀ i, Basis (J i) F (X i → F)) (T : (∀ i, X i) → F)
    (w : ∀ i, J i → ℝ) (r : ℝ) : Prop :=
  0 ≤ w ∧ ∀ j, coeff a T j ≠ 0 → r ≤ ∑ i, w i (j i)

def cost (g : ℝ → ℝ) (w : ∀ i, J i → ℝ) : ℝ := ∑ i, ∑ j, g (w i j)

def surviving (g : ℝ → ℝ) (L : ∀ i, (X i → F) →ₗ[F] (Y i → F))
    (a : ∀ i, Basis (J i) F (X i → F)) (w : ∀ i, J i → ℝ) : ℝ :=
  ∑ i, ∑ j with L i (a i j) ≠ 0, g (w i j)

/-- Positive levels of the new basis are exactly the projected old levels. -/
def Along (L : ∀ i, (X i → F) →ₗ[F] (Y i → F))
    (a : ∀ i, Basis (J i) F (X i → F)) (w : ∀ i, J i → ℝ)
    (b : ∀ i, Basis (K i) F (Y i → F)) (u : ∀ i, K i → ℝ) : Prop :=
  ∀ i, Transport (L i ∘ a i) (w i) (b i) (u i)

variable {a : ∀ i, Basis (J i) F (X i → F)} {T : (∀ i, X i) → F}
  {w : ∀ i, J i → ℝ} {r : ℝ} {L : ∀ i, (X i → F) →ₗ[F] (Y i → F)}
  {b : ∀ i, Basis (K i) F (Y i → F)} {u : ∀ i, K i → ℝ}

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (J i)] in
theorem Along.level (h : Along L a w b u) (i : I) {t : ℝ} (ht : 0 < t) :
    levelSpan F (b i) (u i) t = (levelSpan F (a i) (w i) t).map (L i) := by
  rw [map_levelSpan]; exact (h i).span_eq _ ht

variable [∀ i, Fintype (K i)]

omit [∀ i, Fintype (X i)] in
theorem Along.cost_le (h : Along L a w b u) (hw : 0 ≤ w) (g : ℝ → ℝ)
    (g0 : g 0 = 0) (hg : ∀ x, 0 < x → 0 ≤ g x) :
    cost g u ≤ surviving g L a w :=
  sum_le_sum fun i _ => (h i).sum_le (hw i) g g0 hg

omit [∀ i, Fintype (X i)] in
theorem Along.cost_eq {b : ∀ i, Basis (K i) F (X i → F)}
    (h : Along (fun _ => LinearMap.id) a w b u) (hw : 0 ≤ w) (g : ℝ → ℝ)
    (g0 : g 0 = 0) (hg : ∀ x, 0 < x → 0 ≤ g x) : cost g u = cost g w :=
  sum_congr rfl fun i _ => Transport.sum_eq (a := a i) (h i) (hw i) g g0 hg

variable [∀ i, Fintype (Y i)]

theorem Covers.transport (hc : Covers a T w r) (h : Along L a w b u) :
    Covers b (act L T) u r := by
  refine ⟨fun i => (h i).nonneg, fun k hk => ?_⟩
  obtain ⟨j, hj, hne⟩ := support_act a hk
  exact (hc.2 j hj).trans (sum_le_sum fun i _ => (h i).le_of_repr_ne_zero (i := j i) (hne i))

/-- Only positive steps have to be adapted. At level zero, the image
can be a proper subspace not spanned by any subset of the target basis. -/
theorem Covers.adapted (hc : Covers a T w r)
    (hb : ∀ i, Adapted (b i) (fun t : {t : ℝ // 0 < t} => levelSpan F (L i ∘ a i) (w i) t)) :
    ∃ u, Along L a w b u ∧ Covers b (act L T) u r ∧
      ∀ g : ℝ → ℝ, g 0 = 0 → (∀ x, 0 < x → 0 ≤ g x) → cost g u ≤ surviving g L a w := by
  choose u hu he using fun i j => exists_level F (L i ∘ a i) (w i) ((b i).ne_zero j)
  have h : Along L a w b u := by
    intro i
    refine ⟨hu i, fun t ht => ?_⟩
    have eq : {j | t ≤ u i j} = {j | b i j ∈ levelSpan F (L i ∘ a i) (w i) t} :=
      Set.ext fun j => (he i j t ht).symm
    rw [levelSpan, eq]
    exact hb i ⟨t, ht⟩
  exact ⟨u, h, hc.transport h, h.cost_le hc.1⟩

/-- After choosing the bases independently axis by axis, an unchanged
table still has a cover at the original threshold. -/
theorem Covers.changeBasis {b : ∀ i, Basis (K i) F (X i → F)} (hc : Covers a T w r)
    (h : ∀ i, Transport (a i) (w i) (b i) (u i)) : Covers b T u r := by
  have h' : Along (fun _ => LinearMap.id) a w b u := h
  simpa only [act_id] using hc.transport h'

/-- Two source tables can use unrelated alphabets and basis labels. Their
images must agree as tables, not merely have equal cost. -/
theorem Covers.common [∀ i, Fintype (Z i)] [∀ i, Fintype (H i)]
    {c : ∀ i, Basis (H i) F (Z i → F)} {S : (∀ i, Z i) → F} {v : ∀ i, H i → ℝ} {s : ℝ}
    {M : ∀ i, (Z i → F) →ₗ[F] (Y i → F)} (hc : Covers a T w r) (hd : Covers c S v s)
    (eq : act L T = act M S) (ref : ∀ i, Basis (K i) F (Y i → F)) :
    ∃ (b : ∀ i, Basis (K i) F (Y i → F)) (u u' : ∀ i, K i → ℝ),
      Along L a w b u ∧ Along M c v b u' ∧ Covers b (act L T) u r ∧ Covers b (act L T) u' s := by
  choose b u u' hu hu' using fun i => exists_common_transport (ref i)
    (L i ∘ a i) (w i) (M i ∘ c i) (v i)
  exact ⟨b, u, u', hu, hu', hc.transport hu, eq.symm ▸ hd.transport hu'⟩

theorem Covers.exists_transport (hc : Covers a T w r)
    (L : ∀ i, (X i → F) →ₗ[F] (Y i → F)) (ref : ∀ i, Basis (K i) F (Y i → F)) :
    ∃ (b : ∀ i, Basis (K i) F (Y i → F)) (u : ∀ i, K i → ℝ),
      Along L a w b u ∧ Covers b (act L T) u r := by
  obtain ⟨b, u, _, h, _, cov, _⟩ := hc.common hc (show act L T = act L T from rfl) ref
  exact ⟨b, u, h, cov⟩

end Covers

section Comparison
variable [∀ i, Fintype (J i)] {w v : ∀ i, J i → ℝ}

def average (w v : ∀ i, J i → ℝ) (i : I) (j : J i) : ℝ := (w i j + v i j) / 2

theorem Covers.average [∀ i, Fintype (X i)] {a : ∀ i, Basis (J i) F (X i → F)}
    {T : (∀ i, X i) → F} {r s : ℝ} (hw : Covers a T w r) (hv : Covers a T v s) :
    Covers a T (average w v) ((r + s) / 2) := by
  refine ⟨fun i j => div_nonneg (add_nonneg (hw.1 i j) (hv.1 i j)) zero_le_two,
    fun j hj => ?_⟩
  simp only [TensorTransport.average, div_eq_mul_inv, ← Finset.sum_mul, sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (add_le_add (hw.2 j hj) (hv.2 j hj))
    (inv_nonneg.mpr zero_le_two)

/-- Once the two images use common coordinates, any lower bound for the
average cover charges all the Jensen gaps at once. -/
theorem gap_le {g : ℝ → ℝ} {A B : ℝ} (hw : cost g w ≤ A) (hv : cost g v ≤ A)
    (hm : B ≤ cost g (average w v)) :
    (∑ i, ∑ j, ((g (w i j) + g (v i j)) / 2 - g ((w i j + v i j) / 2))) ≤ A - B := by
  simp only [cost, average, sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, sum_add_distrib] at *
  rw [← div_eq_mul_inv]
  linarith only [hw, hv, hm]

theorem surviving_le [∀ i, Fintype (X i)] (g : ℝ → ℝ)
    (L : ∀ i, (X i → F) →ₗ[F] (Y i → F)) (a : ∀ i, Basis (J i) F (X i → F))
    (hw : 0 ≤ w) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) : surviving g L a w ≤ cost g w :=
  sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun j _ _ => hg _ (hw i j))

end Comparison

section Incidence

/-- Tagged basis positions keep repeated labels on different axes distinct. -/
def edge (j : ∀ i, J i) : Finset (Σ i, J i) :=
  univ.map ⟨fun i => ⟨i, j i⟩, fun _ _ e => congrArg Sigma.fst e⟩

theorem card_edge (j : ∀ i, J i) : (edge j).card = Fintype.card I := by
  rw [edge, card_map, card_univ]

theorem mem_edge (j : ∀ i, J i) (i : I) (x : J i) : (⟨i, x⟩ : Σ i, J i) ∈ edge j ↔ j i = x := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := mem_map.mp h
    have e : (⟨k, j k⟩ : Σ i, J i) = ⟨i, x⟩ := hk
    obtain rfl : k = i := congrArg Sigma.fst e
    exact sigma_mk_injective e
  rintro rfl
  exact mem_map.mpr ⟨i, mem_univ _, rfl⟩

theorem sum_edge (j : ∀ i, J i) (w : (Σ i, J i) → ℝ) :
    ∑ x ∈ edge j, w x = ∑ i, w ⟨i, j i⟩ := by rw [edge, sum_map]; rfl

variable [∀ i, Fintype (J i)] [∀ i, Fintype (X i)]
  (a : ∀ i, Basis (J i) F (X i → F)) (T : (∀ i, X i) → F)

abbrev Supported := {j // coeff a T j ≠ 0}

def incidence (e : Supported a T) : Finset (Σ i, J i) := edge e.val

theorem covers_iff (w : ∀ i, J i → ℝ) : Covers a T w 1 ↔
    CoverEnergy.Covers (incidence a T) (fun j => w j.1 j.2) := by
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨fun j => hw j.1 j.2, fun e => ?_⟩
    rw [incidence, sum_edge]
    exact h e.val e.property
  rintro ⟨hw, h⟩
  refine ⟨fun i j => hw ⟨i, j⟩, fun j hj => ?_⟩
  simpa only [incidence, sum_edge] using h ⟨j, hj⟩

theorem cost_sq (w : ∀ i, J i → ℝ) :
    cost (fun x => x ^ 2) w = CoverEnergy.cost 1 (fun j : Σ i, J i => w j.1 j.2) := by
  simp only [cost, CoverEnergy.cost, Fintype.sum_sigma, Pi.one_apply, div_one]

theorem marginal_axis (μ : Supported a T → ℝ) (i : I) :
    ∑ j, CoverEnergy.marginal (incidence a T) μ ⟨i, j⟩ = ∑ e, μ e := by
  unfold CoverEnergy.marginal
  rw [sum_comm]
  simp only [incidence, mem_edge, Fintype.sum_ite_eq]

/-- The nonempty-axis assumption is needed only here: a nonzero scalar
on the empty product would contribute one empty, uncoverable edge. -/
theorem exists_optimal [Nonempty I] :
    ∃ μ, CoverEnergy.Optimal (incidence a T) 1 μ := by
  apply CoverEnergy.exists_optimal
  · intro e
    rw [incidence, ← card_pos, card_edge]
    exact Fintype.card_pos
  exact fun _ => zero_lt_one

include a in
/-- Any cost that attains its minimum on each fixed support also attains
it over all bases with the given index sets. The field can be infinite. -/
theorem exists_minimum (g : ℝ → ℝ) (r : ℝ)
    (h : ∀ b : ∀ i, Basis (J i) F (X i → F), ∃ w, Covers b T w r ∧
      ∀ v, Covers b T v r → cost g w ≤ cost g v) :
    ∃ (b : ∀ i, Basis (J i) F (X i → F)) (w : ∀ i, J i → ℝ), Covers b T w r ∧
      ∀ (c : ∀ i, Basis (J i) F (X i → F)) v, Covers c T v r → cost g w ≤ cost g v := by
  let pat (b : ∀ i, Basis (J i) F (X i → F)) := univ.filter (fun j => coeff b T j ≠ 0)
  choose rep hrep using fun p : Set.range pat => p.property
  choose w hw hm using fun p => h (rep p)
  let _ : Fintype (Set.range pat) := Fintype.ofFinite _
  have hn : (univ : Finset (Set.range pat)).Nonempty :=
    ⟨⟨pat a, Set.mem_range_self a⟩, mem_univ _⟩
  obtain ⟨p, _, hp⟩ := univ.exists_min_image (fun q => cost g (w q)) hn
  refine ⟨rep p, w p, hw p, fun c v hv => ?_⟩
  let q : Set.range pat := ⟨pat c, Set.mem_range_self c⟩
  refine (hp q (mem_univ q)).trans (hm q _ ⟨hv.1, fun j hj => hv.2 j ?_⟩)
  have hj' : j ∈ pat (rep q) := mem_filter.mpr ⟨mem_univ j, hj⟩
  rw [hrep] at hj'
  exact (mem_filter.mp (show j ∈ pat c from hj')).2

include a in
theorem exists_quadratic_minimum [Nonempty I] :
    ∃ (b : ∀ i, Basis (J i) F (X i → F)) (w : ∀ i, J i → ℝ), Covers b T w 1 ∧
      ∀ (c : ∀ i, Basis (J i) F (X i → F)) v, Covers c T v 1 →
        cost (fun x => x ^ 2) w ≤ cost (fun x => x ^ 2) v := by
  refine exists_minimum a T (fun x => x ^ 2) 1 ?_
  intro b
  obtain ⟨μ, hμ⟩ := exists_optimal b T
  refine ⟨fun i j => CoverEnergy.weight (incidence b T) 1 μ ⟨i, j⟩,
    (covers_iff b T _).mpr hμ.cover, fun v hv => ?_⟩
  rw [cost_sq, cost_sq]
  exact hμ.isMin (fun _ => zero_lt_one) ((covers_iff b T _).mp hv)

/-- Every minimum quadratic cover on this support is realized by marginals,
including after an optimal basis is replaced by an adapted one. -/
theorem minimum_marginals [Nonempty I] {w : ∀ i, J i → ℝ}
    (hw : Covers a T w 1)
    (hm : ∀ v, Covers a T v 1 → cost (fun x => x ^ 2) w ≤ cost (fun x => x ^ 2) v) :
    ∃ μ, CoverEnergy.Optimal (incidence a T) 1 μ ∧
      ∀ i j, w i j = CoverEnergy.marginal (incidence a T) μ ⟨i, j⟩ := by
  obtain ⟨μ, hμ⟩ := exists_optimal a T
  let v := CoverEnergy.weight (incidence a T) 1 μ
  have hv : Covers a T (fun i j => v ⟨i, j⟩) 1 := (covers_iff a T _).mpr hμ.cover
  have he := hm _ hv
  rw [cost_sq, cost_sq] at he
  have hc := (covers_iff a T w).mp hw
  have pos : ∀ j : Σ i, J i, 0 < (1 : (Σ i, J i) → ℝ) j := fun _ => zero_lt_one
  have eq := hμ.unique_cover pos hc (le_antisymm he (hμ.isMin pos hc))
  refine ⟨μ, hμ, fun i j => ?_⟩
  simpa only [CoverEnergy.weight, Pi.one_apply, one_mul] using congrFun eq ⟨i, j⟩

/-- Each individual axis has total optimal weight equal to the full
quadratic cost, even if the support is empty. -/
theorem minimum_axis_sum [Nonempty I] {w : ∀ i, J i → ℝ}
    (hw : Covers a T w 1)
    (hm : ∀ u, Covers a T u 1 → cost (fun x => x ^ 2) w ≤ cost (fun x => x ^ 2) u)
    (i : I) : ∑ j, w i j = cost (fun x => x ^ 2) w := by
  obtain ⟨μ, hμ, he⟩ := minimum_marginals a T hw hm
  have eq : (fun j : Σ i, J i => w j.1 j.2) = CoverEnergy.weight (incidence a T) 1 μ := by
    funext j
    simp only [he, CoverEnergy.weight, Pi.one_apply, one_mul]
  rw [cost_sq, eq, hμ.cost_eq_mass (fun _ => zero_lt_one)]
  simp_rw [he]
  exact marginal_axis a T μ i

/-- A fixed-basis quadratic deletion estimate stated entirely in terms
of supported tuples. The competitor need only cover those avoiding `x`. -/
theorem deletion_le [Nonempty I] {w v : ∀ i, J i → ℝ}
    (hw : Covers a T w 1)
    (hm : ∀ u, Covers a T u 1 → cost (fun x => x ^ 2) w ≤ cost (fun x => x ^ 2) u)
    (i : I) (x : J i)
    (hv : ∀ j, coeff a T j ≠ 0 → j i ≠ x → 1 ≤ ∑ k, v k (j k)) :
    cost (fun x => x ^ 2) w - cost (fun x => x ^ 2) v ≤ (Fintype.card I : ℝ) * w i x ^ 2 := by
  obtain ⟨μ, hμ, he⟩ := minimum_marginals a T hw hm
  have pos : ∀ j : Σ i, J i, 0 < (1 : (Σ i, J i) → ℝ) j := fun _ => zero_lt_one
  have eq : (fun j : Σ i, J i => w j.1 j.2) = CoverEnergy.weight (incidence a T) 1 μ := by
    funext j
    simp only [he, CoverEnergy.weight, Pi.one_apply, one_mul]
  rw [cost_sq, cost_sq, eq, hμ.cost_eq_mass pos, he]
  apply hμ.deletion_vertex pos (fun _ => le_rfl) (fun e => (card_edge e.val).le) ⟨i, x⟩
  intro e h
  rw [incidence, sum_edge]
  exact hv e.val e.property (fun heq => h ((mem_edge _ _ _).mpr heq))

end Incidence

end SliceCore.TensorTransport
