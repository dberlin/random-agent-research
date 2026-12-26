module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Basic.Real.Basic

/-! Common coordinates for two flags and transport of weighted generators. -/
@[expose] public section
noncomputable section
namespace SliceCore.TwoFlags
open Classical Module Submodule

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {ι κ I J : Type*}

/-- Every space is spanned by the basis vectors it contains. -/
def Adapted (b : Basis κ F V) (U : I → Submodule F V) : Prop :=
  ∀ i, span F (b '' {j | b j ∈ U i}) = U i

theorem Adapted.mem_of_repr_ne_zero {b : Basis κ F V} {U : I → Submodule F V}
    (h : Adapted b U) {i : I} {j : κ} {y : V} (hy : y ∈ U i) (hj : b.repr y j ≠ 0) :
    b j ∈ U i := by
  rw [← h i] at hy
  exact b.mem_span_image.mp hy (Finsupp.mem_support_iff.mpr hj)

section Construction
variable [FiniteDimensional F V]

/-- Inside `A`, choose a line in the first nonzero step of the first flag.
A functional taking value one on its generator may be chosen to vanish on
all steps of the second flag missing that line. -/
private theorem split_line (U W : Set (Submodule F V)) (hU : IsChain (· ≤ ·) U)
    (hW : IsChain (· ≤ ·) W) (A : Submodule F V) (hA : A ≠ ⊥) :
    ∃ x ∈ A, ∃ f : V →ₗ[F] F, f x = 1 ∧
      ∀ P ∈ insert ⊤ (U ∪ W), x ∈ P ∨ A ⊓ P ≤ LinearMap.ker f := by
  obtain ⟨B, ⟨hB, hAB⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun B => B ∈ insert ⊤ U ∧ A ⊓ B ≠ ⊥) ⟨⊤, Set.mem_insert _ _, by simpa using hA⟩
  obtain ⟨x, ⟨hAx, hBx⟩, hx⟩ := exists_mem_ne_zero_of_ne_bot hAB
  obtain ⟨C, ⟨hC, hCx⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun C => C ∈ insert ⊥ W ∧ x ∉ C) ⟨⊥, Set.mem_insert _ _, by simpa using hx⟩
  obtain ⟨f, hf, hfx⟩ := LinearMap.exists_extend_of_notMem (0 : C →ₗ[F] F) hCx 1
  refine ⟨x, hAx, f, hfx, ?_⟩
  rintro P (rfl | hP | hP)
  · exact Or.inl mem_top
  · by_cases h : A ⊓ P = ⊥
    · exact Or.inr (h ▸ bot_le)
    have cmp : B ≤ P ∨ P ≤ B := by
      rcases hB with rfl | hB
      · exact Or.inr le_top
      exact hU.total hB hP
    exact Or.inl ((cmp.elim id (hmin ⟨Set.mem_insert_of_mem _ hP, h⟩)) hBx)
  · by_cases h : x ∈ P
    · exact Or.inl h
    have cmp : P ≤ C ∨ C ≤ P := by
      rcases hC with rfl | hC
      · exact Or.inr bot_le
      exact hW.total hP hC
    have le : P ≤ C := cmp.elim id (hmax ⟨Set.mem_insert_of_mem _ hP, h⟩)
    refine Or.inr (inf_le_right.trans (le.trans ?_))
    intro y hy
    exact DFunLike.congr_fun hf (⟨y, hy⟩ : C)

/-- Recurse in the hyperplane. Subtracting `f y • x` preserves membership
in each flag step, so adjoining `x` restores all the required spans. -/
private theorem common_set (U W : Set (Submodule F V)) (hU : IsChain (· ≤ ·) U)
    (hW : IsChain (· ≤ ·) W) (A : Submodule F V) :
    ∃ s : Set V, s ⊆ A ∧ LinearIndepOn F id s ∧
      ∀ P ∈ insert ⊤ (U ∪ W), A ⊓ P ≤ span F ((P : Set V) ∩ s) := by
  induction A using WellFoundedLT.induction with
  | ind A ih =>
    by_cases hA : A = ⊥
    · exact ⟨∅, Set.empty_subset _, linearIndepOn_empty _ _, by simp [hA]⟩
    obtain ⟨x, hx, f, hfx, split⟩ := split_line U W hU hW A hA
    have hn : x ∉ LinearMap.ker f := by simp [LinearMap.mem_ker, hfx]
    have lt : A ⊓ LinearMap.ker f < A :=
      lt_of_le_not_ge inf_le_left fun h => hn (h hx).2
    obtain ⟨s, hs, li, spans⟩ := ih _ lt
    have hk : span F s ≤ LinearMap.ker f := span_le.mpr fun _ hy => (hs hy).2
    refine ⟨insert x s, Set.insert_subset hx (fun _ hy => (hs hy).1),
      li.insert (by simpa using (show x ∉ span F s from fun h => hn (hk h))), ?_⟩
    intro P hP y hy
    have mul : f y • x ∈ P ∧ f y • x ∈ span F ((P : Set V) ∩ insert x s) := by
      rcases split P hP with h | h
      · exact ⟨P.smul_mem _ h, smul_mem _ _ (subset_span ⟨h, Set.mem_insert _ _⟩)⟩
      · rw [LinearMap.mem_ker.mp (h hy), zero_smul]
        exact ⟨zero_mem _, zero_mem _⟩
    have sub : y - f y • x ∈ (A ⊓ LinearMap.ker f) ⊓ P := by
      refine ⟨⟨A.sub_mem hy.1 (A.smul_mem _ hx), ?_⟩, P.sub_mem hy.2 mul.1⟩
      simp [LinearMap.mem_ker, hfx]
    have incl : (P : Set V) ∩ s ⊆ (P : Set V) ∩ insert x s :=
      fun _ h => ⟨h.1, Set.mem_insert_of_mem _ h.2⟩
    exact (sub_add_cancel y (f y • x)) ▸
      add_mem (span_mono incl (spans P hP sub)) mul.2

/-- Two flags have a common adapted basis, indexed as prescribed by any
reference basis. The indices need not be ordered, and steps may repeat. -/
theorem exists_common_basis (ref : Basis κ F V) (U : I → Submodule F V)
    (W : J → Submodule F V) (hU : ∀ i j, U i ≤ U j ∨ U j ≤ U i)
    (hW : ∀ i j, W i ≤ W j ∨ W j ≤ W i) :
    ∃ b : Basis κ F V, Adapted b U ∧ Adapted b W := by
  obtain ⟨s, _, li, spans⟩ := common_set (Set.range U) (Set.range W)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hU i j)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hW i j) ⊤
  have hr : Set.range (fun x : s => (x : V)) = s := by ext; simp
  have hs : ⊤ ≤ span F (Set.range (fun x : s => (x : V))) := by
    rw [hr]
    simpa using spans ⊤ (Set.mem_insert _ _)
  let a : Basis s F V := Basis.mk li hs
  let b := a.reindex (a.indexEquiv ref)
  have hb : Set.range b = s := by
    have he : ⇑a = fun x : s => (x : V) := Basis.coe_mk (v := fun x : s => (x : V)) li hs
    unfold b
    rw [Basis.range_reindex, he, hr]
  have eq (P : Submodule F V) (hP : P ∈ Set.range U ∪ Set.range W) :
      span F (b '' {j | b j ∈ P}) = P := by
    change span F (b '' (b ⁻¹' (P : Set V))) = P
    rw [Set.image_preimage_eq_inter_range, hb]
    exact le_antisymm (span_le.mpr Set.inter_subset_left)
      (by simpa using spans P (Set.mem_insert_of_mem _ hP))
  exact ⟨b, fun i => eq _ (Or.inl ⟨i, rfl⟩), fun j => eq _ (Or.inr ⟨j, rfl⟩)⟩

theorem exists_adapted_basis (U : I → Submodule F V) (W : J → Submodule F V)
    (hU : ∀ i j, U i ≤ U j ∨ U j ≤ U i) (hW : ∀ i j, W i ≤ W j ∨ W j ≤ W i) :
    ∃ b : Basis (Fin (finrank F V)) F V, Adapted b U ∧ Adapted b W :=
  exists_common_basis (finBasis F V) U W hU hW

end Construction

section Levels

/-- Threshold span of a finite weighted family, which can be the images
of the old basis vectors. In particular, generators can be zero. -/
def levelSpan (F : Type*) [Field F] [Module F V] (v : ι → V) (w : ι → ℝ) (t : ℝ) :
    Submodule F V := span F (v '' {i | t ≤ w i})

theorem map_levelSpan {E : Type*} [AddCommGroup E] [Module F E]
    (L : E →ₗ[F] V) (v : ι → E) (w : ι → ℝ) (t : ℝ) :
    (levelSpan F v w t).map L = levelSpan F (L ∘ v) w t := by
  rw [levelSpan, map_span, Set.image_image]
  rfl

theorem levelSpan_antitone (v : ι → V) (w : ι → ℝ) :
    Antitone (levelSpan F v w) :=
  fun _ _ h => span_mono (Set.image_mono fun _ hx => h.trans hx)

/-- Positive threshold spans determine transport, including at maps
which need not be surjective. No condition at threshold zero is needed. -/
structure Transport (v : ι → V) (w : ι → ℝ) (b : Basis κ F V) (u : κ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ u j
  span_eq : ∀ t, 0 < t → levelSpan F b u t = levelSpan F v w t

variable {v : ι → V} {w : ι → ℝ} {b : Basis κ F V} {u : κ → ℝ}

theorem Transport.le_of_mem {t : ℝ} (h : Transport v w b u) {j : κ}
    (hj : b j ∈ levelSpan F v w t) : t ≤ u j := by
  by_cases ht : 0 < t
  · rw [← h.span_eq t ht, levelSpan, b.mem_span_image] at hj
    exact hj (show j ∈ (b.repr (b j)).support by simp)
  exact (le_of_not_gt ht).trans (h.nonneg j)

theorem Transport.mem_iff (h : Transport v w b u) {t : ℝ} (ht : 0 < t) (j : κ) :
    b j ∈ levelSpan F v w t ↔ t ≤ u j := by
  refine ⟨fun hj => h.le_of_mem hj, fun hj => ?_⟩
  rw [← h.span_eq t ht]
  exact subset_span ⟨j, hj, rfl⟩

/-- Each possible nonzero contribution to a new coefficient has at least
the weight of the old coefficient in this axis. -/
theorem Transport.le_of_repr_ne_zero (h : Transport v w b u) {i : ι} {j : κ}
    (hne : b.repr (v i) j ≠ 0) : w i ≤ u j := by
  by_cases hi : 0 < w i
  · have hm : v i ∈ levelSpan F v w (w i) :=
      subset_span ⟨i, le_refl (w i), rfl⟩
    rw [← h.span_eq _ hi, levelSpan, b.mem_span_image] at hm
    exact hm (Finsupp.mem_support_iff.mpr hne)
  exact (le_of_not_gt hi).trans (h.nonneg j)

variable [Fintype ι]

/-- A nonzero vector is given the highest threshold it reaches, or zero.
Zero itself belongs to all the threshold spans. -/
theorem exists_level (F : Type*) [Field F] [Module F V] (v : ι → V) (w : ι → ℝ)
    {x : V} (hne : x ≠ 0) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ t : ℝ, 0 < t → (x ∈ levelSpan F v w t ↔ t ≤ a) := by
  let S := insert 0 ((Finset.univ.image w).filter fun r => x ∈ levelSpan F v w r)
  have hS : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨S.max' hS, S.le_max' _ (Finset.mem_insert_self _ _), ?_⟩
  intro t ht
  constructor
  · intro hx
    let A := Finset.univ.filter fun i => t ≤ w i
    by_cases hA : A.Nonempty
    · obtain ⟨i, hi, hmin⟩ := A.exists_min_image w hA
      have hle : levelSpan F v w t ≤ levelSpan F v w (w i) :=
        span_mono (Set.image_mono fun j hj =>
          hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
      exact (Finset.mem_filter.mp hi).2.trans (S.le_max' _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hle hx⟩)))
    · have emp : {i | t ≤ w i} = ∅ := Set.eq_empty_of_forall_notMem fun i hi =>
        hA ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      exact False.elim (hne (by simpa [levelSpan, emp] using hx))
  · intro ha
    rcases Finset.mem_insert.mp (S.max'_mem hS) with h | h
    · exact False.elim (ht.not_ge (ha.trans h.le))
    exact levelSpan_antitone v w ha (Finset.mem_filter.mp h).2

theorem Adapted.exists_transport (h : Adapted b (levelSpan F v w)) :
    ∃ u, Transport v w b u := by
  choose a ha he using fun j => exists_level F v w (b.ne_zero j)
  refine ⟨a, ha, fun t ht => ?_⟩
  have eq : {j | t ≤ a j} = {j | b j ∈ levelSpan F v w t} := by
    ext j
    exact (he j t ht).symm
  rw [levelSpan, eq]
  exact h t

/-- Two weighted families on the same destination, such as two mapped
bases, can be transported into one common basis. -/
theorem exists_common_transport [FiniteDimensional F V] [Fintype J]
    (ref : Basis κ F V) (v : ι → V) (w : ι → ℝ) (v' : J → V) (w' : J → ℝ) :
    ∃ (b : Basis κ F V) (u u' : κ → ℝ), Transport v w b u ∧ Transport v' w' b u' := by
  obtain ⟨b, hb, hb'⟩ := exists_common_basis ref (levelSpan F v w) (levelSpan F v' w')
    (fun i j => (le_total j i).imp (fun h => levelSpan_antitone v w h)
      (fun h => levelSpan_antitone v w h))
    (fun i j => (le_total j i).imp (fun h => levelSpan_antitone v' w' h)
      (fun h => levelSpan_antitone v' w' h))
  obtain ⟨u, hu⟩ := hb.exists_transport
  obtain ⟨u', hu'⟩ := hb'.exists_transport
  exact ⟨b, u, u', hu, hu'⟩

end Levels

section Multiplicity
open Finset
variable [Fintype ι] [Fintype κ]

private theorem rank_image_le (v : ι → V) (p : ι → Prop) [DecidablePred p] :
    finrank F (span F (v '' {i | p i})) ≤ #{i | p i} := by
  rw [← Set.range_domRestrict]
  exact (finrank_range_le_card _).trans (Fintype.card_subtype p).le

theorem rank_basis_image (b : Basis κ F V) (p : κ → Prop) [DecidablePred p] :
    finrank F (span F (b '' {j | p j})) = #{j | p j} := by
  rw [← Set.range_domRestrict]
  exact (finrank_span_eq_card (b.linearIndependent.comp
    (fun x : {j | p j} => (x : κ)) Subtype.val_injective)).trans (Fintype.card_subtype p)

variable {v : ι → V} {w : ι → ℝ} {b : Basis κ F V} {u : κ → ℝ}

omit [Fintype ι] in
theorem Transport.card_ge_eq_finrank (h : Transport v w b u) {t : ℝ} (ht : 0 < t) :
    #{j | t ≤ u j} = finrank F (levelSpan F v w t) := by
  rw [← h.span_eq _ ht]
  exact (rank_basis_image b _).symm

/-- At each positive threshold the surviving old generators pay for all
the new basis vectors at or above it. -/
theorem Transport.card_ge_le (h : Transport v w b u) {t : ℝ} (ht : 0 < t) :
    #{j | t ≤ u j} ≤ #{i | t ≤ w i ∧ v i ≠ 0} := by
  have := Module.Finite.of_basis b
  rw [h.card_ge_eq_finrank ht]
  refine (finrank_mono ?_).trans (rank_image_le v _)
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  by_cases hv : v i = 0
  · rw [hv]; exact zero_mem _
  exact subset_span ⟨i, ⟨hi, hv⟩, rfl⟩

private theorem card_split (u : κ → ℝ) (t : ℝ) :
    #{j | t < u j} + #{j | u j = t} = #{j | t ≤ u j} := by
  have dis : Disjoint ({j | t < u j} : Finset κ) ({j | u j = t} : Finset κ) := by
    exact disjoint_left.mpr fun j hj hj' =>
      (mem_filter.mp hj).2.ne (mem_filter.mp hj').2.symm
  rw [← card_union_of_disjoint dis]
  apply congrArg Finset.card
  ext j
  simp [le_iff_lt_or_eq, eq_comm]

/-- In fact each *individual* positive weight has at most its surviving
old multiplicity. Strictly higher source weights already lie in the
strictly higher destination span, so only equal weights can pay the jump. -/
theorem Transport.multiplicity_le (h : Transport v w b u) {t : ℝ} (ht : 0 < t) :
    #{j | u j = t} ≤ #{i | w i = t ∧ v i ≠ 0} := by
  have := Module.Finite.of_basis b
  let B := span F (b '' {j | t < u j})
  let C := span F (v '' {i | w i = t ∧ v i ≠ 0})
  have incl : levelSpan F v w t ≤ B ⊔ C := by
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    by_cases hv : v i = 0
    · rw [hv]; exact zero_mem _
    rcases (show t ≤ w i from hi).lt_or_eq with lt | eq
    · apply (show B ≤ B ⊔ C from le_sup_left)
      apply b.mem_span_image.mpr
      exact fun j hj => lt.trans_le (h.le_of_repr_ne_zero (Finsupp.mem_support_iff.mp hj))
    exact (show C ≤ B ⊔ C from le_sup_right) (subset_span ⟨i, ⟨eq.symm, hv⟩, rfl⟩)
  apply Nat.le_of_add_le_add_left (a := #{j | t < u j})
  rw [card_split, h.card_ge_eq_finrank ht]
  exact (finrank_mono incl).trans ((finrank_add_le_finrank_add_finrank B C).trans
    (Nat.add_le_add (rank_basis_image b _).le (rank_image_le v _)))

/-- Any nonnegative separable cost vanishing at zero contracts, with
killed generators omitted. Monotonicity of the cost is unnecessary. -/
theorem Transport.sum_le (h : Transport v w b u) (hw : ∀ i, 0 ≤ w i)
    (g : ℝ → ℝ) (g0 : g 0 = 0) (hg : ∀ x, 0 < x → 0 ≤ g x) :
    ∑ j, g (u j) ≤ ∑ i with v i ≠ 0, g (w i) := by
  let S := univ.image u ∪ univ.image w
  have hu : ∀ j ∈ univ, u j ∈ S := fun j hj => mem_union_left _ (mem_image_of_mem u hj)
  have hv : ∀ i ∈ univ.filter (fun i => v i ≠ 0), w i ∈ S :=
    fun i _ => mem_union_right _ (mem_image_of_mem w (mem_univ i))
  rw [← sum_fiberwise_of_maps_to' hu g, ← sum_fiberwise_of_maps_to' hv g]
  apply sum_le_sum
  intro t ht
  have hn : 0 ≤ t := by
    rcases mem_union.mp ht with ht | ht
    · obtain ⟨j, _, rfl⟩ := mem_image.mp ht
      exact h.nonneg j
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact hw i
  rcases hn.eq_or_lt with rfl | ht'
  · simp [g0]
  simp only [sum_const, nsmul_eq_mul, filter_filter]
  apply mul_le_mul_of_nonneg_right _ (hg t ht')
  exact Nat.cast_le.mpr (by simpa only [and_comm] using h.multiplicity_le ht')

omit [Fintype ι] [Fintype κ] in
/-- An unchanged axis permits transport in both directions. -/
theorem Transport.symm {a : Basis ι F V} (h : Transport a w b u) (hw : ∀ i, 0 ≤ w i) :
    Transport b u a w :=
  ⟨hw, fun t ht => (h.span_eq t ht).symm⟩

theorem Transport.sum_eq {a : Basis ι F V} (h : Transport a w b u) (hw : ∀ i, 0 ≤ w i)
    (g : ℝ → ℝ) (g0 : g 0 = 0) (hg : ∀ x, 0 < x → 0 ≤ g x) :
    ∑ j, g (u j) = ∑ i, g (w i) := by
  apply le_antisymm
  · simpa [a.ne_zero] using h.sum_le hw g g0 hg
  · simpa [b.ne_zero] using (h.symm hw).sum_le h.nonneg g g0 hg

/-- For two bases this also preserves the full weight multiset, including
the zero weight. -/
theorem Transport.multiplicity_eq {a : Basis ι F V} (h : Transport a w b u)
    (hw : ∀ i, 0 ≤ w i) (t : ℝ) : #{j | u j = t} = #{i | w i = t} := by
  by_cases ht : t = 0
  · subst t
    have he := h.sum_eq hw (fun x => if x ≠ 0 then 1 else 0) (by simp)
      (fun x hx => by simp [hx.ne'])
    have hc : #{j | u j ≠ 0} = #{i | w i ≠ 0} := by
      simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] using he
    have hu := card_filter_add_card_filter_not (s := univ) (fun j => u j = 0)
    have hv := card_filter_add_card_filter_not (s := univ) (fun i => w i = 0)
    have hn := Fintype.card_congr (b.indexEquiv a)
    rw [card_univ] at hu hv
    exact Nat.add_right_cancel (((hu.trans hn).trans hv.symm).trans
      (congrArg (#{i | w i = 0} + ·) hc.symm))
  · have he := h.sum_eq hw (fun x => if x = t then 1 else 0) (by simp [Ne.symm ht])
      (fun x _ => by split <;> simp)
    simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] using he

end Multiplicity

end SliceCore.TwoFlags
