module

public import PachDeletion

/-! Ordered Gram products for the forced rows and their good projections in §7.3. -/

@[expose] public section

namespace PachSelection

open Matrix Finset WithLp

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def sp (f : Fin d → V) (I : Finset (Fin d)) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun j : I => f j.val)

def prev (τ : Fin d → ℕ) (I : Finset (Fin d)) (j : Fin d) : Finset (Fin d) :=
  I.filter fun l => τ l < τ j

noncomputable def gramOn (f : Fin d → V) (I : Finset (Fin d)) : Matrix I I ℝ :=
  Matrix.gram ℝ (fun j : I => f j.val)

variable [FiniteDimensional ℝ V]

noncomputable def res (f : Fin d → V) (τ : Fin d → ℕ) (I : Finset (Fin d)) (j : Fin d) : V :=
  (sp f (prev τ I j))ᗮ.starProjection (f j)

/-- Eliminate a single row by its projection coefficients, even for a singular old Gram. -/
private theorem det_gram_sum (m : Type*) [Unique m] [Fintype m] [DecidableEq m]
    {n : Type*} [Fintype n] [DecidableEq n] (x : V) (g : n → V) :
    (Matrix.gram ℝ (Sum.elim (fun _ : m => x) g)).det =
      ‖(Submodule.span ℝ (Set.range g))ᗮ.starProjection x‖ ^ 2 * (Matrix.gram ℝ g).det := by
  let L := Submodule.span ℝ (Set.range g)
  let z := Lᗮ.starProjection x
  let v := Sum.elim (fun _ : m => x) g
  let H := Matrix.gram ℝ v
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (L.starProjection_apply_mem x)
  let T : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 1 (Matrix.of fun _ j => -c j) 0 1
  have hT : T.det = 1 := by simp [T]
  have hz := (Submodule.mem_orthogonal' L z).mp (Lᗮ.starProjection_apply_mem x)
  have hrow (i : m) (j : m ⊕ n) : (T * H) (Sum.inl i) j = inner ℝ z (v j) := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [T, H, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.of_apply,
      Matrix.one_apply, ite_eq_left (Subsingleton.elim i default), one_mul, gram_apply,
      neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    unfold z
    rw [Submodule.starProjection_orthogonal_val, inner_sub_left, ← hc, sum_inner]
    simp only [v, Sum.elim_inl, Sum.elim_inr, real_inner_smul_left]
  have hbot (i : n) (j : m ⊕ n) : (T * H) (Sum.inr i) j = H (Sum.inr i) j := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, T, Matrix.one_apply]
  have hblock : T * H = fromBlocks (Matrix.of fun _ _ : m => ‖z‖ ^ 2) 0 H.toBlocks₂₁
      (Matrix.gram ℝ g) := by
    ext i j
    cases i with
    | inl i =>
      rw [hrow]
      cases j with
      | inl j =>
        change inner ℝ z x = ‖z‖ ^ 2
        have hx : z + L.starProjection x = x := by
          simp [z, Submodule.starProjection_orthogonal_val]
        conv_lhs => rhs; rw [← hx]
        rw [inner_add_right, hz _ (L.starProjection_apply_mem x), add_zero,
          real_inner_self_eq_norm_sq]
      | inr j => exact hz (g j) (Submodule.subset_span ⟨j, rfl⟩)
    | inr i => rw [hbot]; cases j <;> rfl
  have hdet := congrArg Matrix.det hblock
  rw [det_mul, hT, one_mul, det_fromBlocks_zero₁₂, det_unique (n := m)] at hdet
  exact hdet

variable {I J : Finset (Fin d)} {i : Fin d} {τ : Fin d → ℕ}

theorem det_gramOn_insert (f : Fin d → V) (hi : i ∉ J) :
    (gramOn f (insert i J)).det = ‖(sp f J)ᗮ.starProjection (f i)‖ ^ 2 * (gramOn f J).det := by
  rw [← singleton_union]
  let e := Equiv.Finset.union {i} J (disjoint_singleton_left.mpr hi)
  rw [← det_submatrix_equiv_self e]
  have he : (gramOn f ({i} ∪ J)).submatrix e e =
      Matrix.gram ℝ (Sum.elim (fun _ : ({i} : Finset (Fin d)) => f i) (fun j : J => f j)) := by
    have hv (a : _ ⊕ J) : f (e a).val =
        Sum.elim (fun _ : ({i} : Finset (Fin d)) => f i) (fun j : J => f j) a := by
      cases a with
      | inl a => exact congrArg f (mem_singleton.mp a.property)
      | inr a => rfl
    ext a b
    simp only [gramOn, submatrix_apply, gram_apply, hv]
  rw [he, det_gram_sum]
  rfl

/-- The order need only distinguish the retained colors. -/
theorem det_gramOn_eq_prod (f : Fin d → V) (hτ : Set.InjOn τ (↑I : Set (Fin d))) :
    (gramOn f I).det = ∏ j ∈ I, ‖res f τ I j‖ ^ 2 := by
  induction I using Finset.eraseInduction with
  | H I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hI
    · rw [Matrix.det_isEmpty, prod_empty]
    obtain ⟨i, hi, hmax⟩ := I.exists_max_image τ hI
    have hp : prev τ I i = I.erase i := by
      ext l
      rw [prev, mem_filter, mem_erase]
      exact ⟨fun h => ⟨ne_of_apply_ne τ h.2.ne, h.1⟩,
        fun h => ⟨h.2, (hmax l h.2).lt_of_ne (fun e => h.1 (hτ h.2 hi e))⟩⟩
    have hins := det_gramOn_insert f (notMem_erase i I)
    rw [insert_erase hi] at hins
    rw [hins, ih i hi (hτ.mono (show ↑(I.erase i) ⊆ (↑I : Set (Fin d)) from
      fun _ h => mem_of_mem_erase h)), ← mul_prod_erase I _ hi]
    congr 1
    · exact congrArg (fun J => ‖(sp f J)ᗮ.starProjection (f i)‖ ^ 2) hp.symm
    · refine prod_congr rfl fun j hj => ?_
      have he : prev τ (I.erase i) j = prev τ I j := by
        ext l
        simp only [prev, mem_filter, mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨ne_of_apply_ne τ
          (h.2.trans_le (hmax j (mem_of_mem_erase hj))).ne, h.1⟩, h.2⟩⟩
      exact congrArg (fun J => ‖(sp f J)ᗮ.starProjection (f j)‖ ^ 2) he

theorem rowGram_eq_gramOn {κ : Type*} [Fintype κ] (y : Fin d → κ → ℝ) (I : Finset (Fin d)) :
    rowGram y I = gramOn (fun j => toLp 2 (y j)) I := by
  ext i j
  change y i ⬝ᵥ y j = inner ℝ (toLp 2 (y i)) (toLp 2 (y j))
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

theorem det_rowGram_eq_prod_sq {κ : Type*} [Fintype κ] (y : Fin d → κ → ℝ)
    (hτ : Set.InjOn τ (↑I : Set (Fin d))) :
    (rowGram y I).det = (∏ j ∈ I, ‖res (fun l => toLp 2 (y l)) τ I j‖) ^ 2 := by
  rw [rowGram_eq_gramOn, det_gramOn_eq_prod _ hτ, prod_pow]

variable {f : Fin d → V} {t : ℝ}

theorem pow_card_le_prod_res (ht : 0 ≤ t) (h : ∀ j ∈ I, t ≤ ‖res f τ I j‖) :
    t ^ I.card ≤ ∏ j ∈ I, ‖res f τ I j‖ := by
  simpa only [prod_const] using prod_le_prod₀ (fun _ _ => ht) h

theorem sq_pow_card_le_det_gramOn (hτ : Set.InjOn τ (↑I : Set (Fin d))) (ht : 0 ≤ t)
    (h : ∀ j ∈ I, t ≤ ‖res f τ I j‖) : (t ^ I.card) ^ 2 ≤ (gramOn f I).det := by
  rw [det_gramOn_eq_prod _ hτ, prod_pow]
  exact pow_le_pow_left₀ (pow_nonneg ht _) (pow_card_le_prod_res ht h) _

/-- For a good subfamily, it suffices to separate each projected row from the
image of the full earlier span. No condition on the other projections is needed. -/
theorem sq_pow_card_le_det_projected {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (P : U →ₗ[ℝ] V) {X u : Fin d → U}
    (hJI : J ⊆ I) (hτ : Set.InjOn τ (↑I : Set (Fin d))) (ht : 0 ≤ t)
    (hu : ∀ j ∈ J, ∀ l ∈ prev τ J j, u l ∈ sp X (prev τ I j))
    (hg : ∀ j ∈ J, ∀ b ∈ (sp X (prev τ I j)).map P, t ≤ ‖P (u j) - b‖) :
    (t ^ J.card) ^ 2 ≤ (gramOn (P ∘ u) J).det := by
  refine sq_pow_card_le_det_gramOn (τ := τ) (hτ.mono (fun _ h => hJI h)) ht ?_
  intro j hj
  have hle : sp (P ∘ u) (prev τ J j) ≤ (sp X (prev τ I j)).map P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    exact ⟨u l, hu j hj l l.property, rfl⟩
  rw [res, Submodule.starProjection_orthogonal_val]
  exact hg j hj _ (hle (Submodule.starProjection_apply_mem _ _))

end PachSelection
