module

public import Mathlib

@[expose] public section

namespace PachSelection
open Matrix Finset

variable {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}

private theorem spectral_coordinates (h : A.IsHermitian) (x : Fin d → ℝ) :
    let U : Matrix (Fin d) (Fin d) ℝ := h.eigenvectorUnitary
    let p := Tuple.sort h.eigenvalues
    let y := fun i => (Uᵀ *ᵥ x) (p i)
    (∑ i, (y i)^2) = x ⬝ᵥ x ∧
    (∑ i, h.eigenvalues (p i) * (y i)^2) = x ⬝ᵥ A *ᵥ x := by
  let U : Matrix (Fin d) (Fin d) ℝ := h.eigenvectorUnitary
  have he : U * Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hd : U * diagonal h.eigenvalues * Uᵀ = A := by
    have h' := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at h'
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h'.symm
  constructor
  · trans ∑ j, ((Uᵀ *ᵥ x) j)^2
    · exact Equiv.sum_comp (Tuple.sort h.eigenvalues) (fun j => ((Uᵀ *ᵥ x) j)^2)
    · simp only [sq]
      change (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = _
      rw [mulVec_transpose, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, he, one_mulVec]
  · trans ∑ j, h.eigenvalues j * ((Uᵀ *ᵥ x) j)^2
    · exact Equiv.sum_comp (Tuple.sort h.eigenvalues) (fun j => h.eigenvalues j * ((Uᵀ *ᵥ x) j)^2)
    · trans (Uᵀ *ᵥ x) ⬝ᵥ diagonal h.eigenvalues *ᵥ (Uᵀ *ᵥ x)
      · unfold dotProduct
        refine sum_congr rfl fun i _ => ?_
        rw [mulVec_diagonal]; ring
      · rw [mulVec_transpose, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
          mulVec_mulVec, hd]

/-- The forbidden low and high spectral coordinates give only d-1 linear
conditions. A nonzero joint solution compares the two Rayleigh quotients. -/
theorem sorted_eigenvalues_dominate (hA : A.IsHermitian) (hB : B.IsHermitian)
    {γ : ℝ} (hγ : 0 ≤ γ) (h : (A - γ • B).PosSemidef) (i : Fin d) :
    γ * hB.eigenvalues (Tuple.sort hB.eigenvalues i) ≤
      hA.eigenvalues (Tuple.sort hA.eigenvalues i) := by
  let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
  let V : Matrix (Fin d) (Fin d) ℝ := hB.eigenvectorUnitary
  let p := Tuple.sort hA.eigenvalues
  let q := Tuple.sort hB.eigenvalues
  let T : (Fin d → ℝ) →ₗ[ℝ] ((↥(Ioi i) → ℝ) × (↥(Iio i) → ℝ)) :=
    (LinearMap.pi fun j : ↥(Ioi i) => (LinearMap.proj (p j.val)).comp Uᵀ.mulVecLin).prod
      (LinearMap.pi fun j : ↥(Iio i) => (LinearMap.proj (q j.val)).comp Vᵀ.mulVecLin)
  have hk : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe, Fintype.card_coe, Fin.card_Ioi, Fin.card_Iio, Fintype.card_fin]
    omega
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  rw [LinearMap.mem_ker] at hx
  have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (sum_nonneg fun j _ => mul_self_nonneg (x j))
    (fun he => hne (dotProduct_self_eq_zero.mp he.symm))
  obtain ⟨ha, ha'⟩ := spectral_coordinates hA x
  obtain ⟨hb, hb'⟩ := spectral_coordinates hB x
  have hlow : hB.eigenvalues (q i) * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x := by
    rw [← hb, ← hb', Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rcases le_or_gt i j with hij | hji
    · exact mul_le_mul_of_nonneg_right (Tuple.monotone_sort hB.eigenvalues hij) (sq_nonneg _)
    · have he : (Vᵀ *ᵥ x) (q j) = 0 := congrFun (congrArg Prod.snd hx) ⟨j, mem_Iio.mpr hji⟩
      change _ * ((Vᵀ *ᵥ x) (q j))^2 ≤ _ * ((Vᵀ *ᵥ x) (q j))^2
      rw [he]; simp
  have hhigh : x ⬝ᵥ A *ᵥ x ≤ hA.eigenvalues (p i) * (x ⬝ᵥ x) := by
    rw [← ha, ← ha', Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rcases le_or_gt j i with hji | hij
    · exact mul_le_mul_of_nonneg_right (Tuple.monotone_sort hA.eigenvalues hji) (sq_nonneg _)
    · have he : (Uᵀ *ᵥ x) (p j) = 0 := congrFun (congrArg Prod.fst hx) ⟨j, mem_Ioi.mpr hij⟩
      change _ * ((Uᵀ *ᵥ x) (p j))^2 ≤ _ * ((Uᵀ *ᵥ x) (p j))^2
      rw [he]; simp
  have hmid := h.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hmid
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hlow hγ).trans (hmid.trans hhigh)

end PachSelection

namespace PachSelection

open Matrix Finset

variable {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}

/-- Count in sorted coordinates, including multiplicity. -/
noncomputable def weakCount (hA : A.IsHermitian) (τ : ℝ) : ℕ :=
  (univ.filter fun i => hA.eigenvalues (Tuple.sort hA.eigenvalues i) < τ).card

theorem weakCount_cut (hA : A.IsHermitian) (τ : ℝ) (i : Fin d)
    (hi : weakCount hA τ ≤ i.val) : τ ≤ hA.eigenvalues (Tuple.sort hA.eigenvalues i) := by
  exact le_of_not_gt fun h => (not_lt.mpr hi) ((Fin.lt_card_filter_univ_iff_apply_of_imp
    (fun j => hA.eigenvalues (Tuple.sort hA.eigenvalues j) < τ)
    (fun _ _ hji hj => lt_of_le_of_lt (Tuple.monotone_sort hA.eigenvalues hji) hj)).mpr h)

private theorem small_rayleigh (hA : A.IsHermitian) (s : Finset (Fin d)) (a : ℝ)
    (hs : ∀ i ∉ s, hA.eigenvalues (Tuple.sort hA.eigenvalues i) ≤ a)
    (x : Fin d → ℝ)
    (hx : ∀ i ∈ s, ((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ x)
      (Tuple.sort hA.eigenvalues i) = 0) : x ⬝ᵥ A *ᵥ x ≤ a * (x ⬝ᵥ x) := by
  obtain ⟨ha,hb⟩ := spectral_coordinates hA x
  rw [← ha, ← hb, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hx i hi]
  · exact mul_le_mul_of_nonneg_right (hs i hi) (sq_nonneg _)

/-- If A + t B dominates s I, each weak dimension of A must be paid for
by an eigenvalue of B at least b. This works for noncommuting matrices. -/
theorem weakCount_le_large (hA : A.IsHermitian) (hB : B.IsHermitian)
    {t s τ b : ℝ} (ht : 0 ≤ t) (hgap : τ + t * b < s)
    (h : (A + t • B - s • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    weakCount hA τ ≤ (univ.filter fun i => b ≤ hB.eigenvalues (Tuple.sort hB.eigenvalues i)).card := by
  let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
  let V : Matrix (Fin d) (Fin d) ℝ := hB.eigenvectorUnitary
  let p := Tuple.sort hA.eigenvalues
  let q := Tuple.sort hB.eigenvalues
  let S := univ.filter fun i => ¬ hA.eigenvalues (p i) < τ
  let T := univ.filter fun i => b ≤ hB.eigenvalues (q i)
  change weakCount hA τ ≤ T.card
  by_contra! hlt
  let L : (Fin d → ℝ) →ₗ[ℝ] ((S → ℝ) × (T → ℝ)) :=
    (LinearMap.pi fun j : S => (LinearMap.proj (p j.val)).comp Uᵀ.mulVecLin).prod
      (LinearMap.pi fun j : T => (LinearMap.proj (q j.val)).comp Vᵀ.mulVecLin)
  have hdim : weakCount hA τ + S.card = d := by
    unfold weakCount S p
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hk : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  rw [LinearMap.mem_ker] at hx
  have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (sum_nonneg fun j _ => mul_self_nonneg (x j))
    (fun he => hne (dotProduct_self_eq_zero.mp he.symm))
  have ha := small_rayleigh hA S τ (fun i hi => le_of_lt (by
    by_contra hn; exact hi (mem_filter.mpr ⟨mem_univ _, hn⟩))) x
    (fun i hi => congrFun (congrArg Prod.fst hx) ⟨i, hi⟩)
  have hb := small_rayleigh hB T b (fun i hi => le_of_not_ge (by
    intro hn; exact hi (mem_filter.mpr ⟨mem_univ _, hn⟩))) x
    (fun i hi => congrFun (congrArg Prod.snd hx) ⟨i, hi⟩)
  have hm := h.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul, sub_nonneg] at hm
  have hbound := hm.trans (add_le_add ha (mul_le_mul_of_nonneg_left hb ht))
  rw [← mul_assoc, ← add_mul] at hbound
  exact (not_lt.mpr hbound) (mul_lt_mul_of_pos_right hgap hpos)

/-- Trace form, in particular b=1/2 and trace B ≤ d/16 give at most d/8 weak directions. -/
theorem weakCount_trace (hA : A.IsHermitian) (hB : B.PosSemidef)
    {t s τ b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (hgap : τ + t * b < s)
    (h : (A + t • B - s • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    (weakCount hA τ : ℝ) * b ≤ B.trace := by
  let a := hB.isHermitian.eigenvalues
  let p := Tuple.sort a
  let J := univ.filter fun i => b ≤ a (p i)
  have hc : weakCount hA τ ≤ J.card := weakCount_le_large hA hB.isHermitian ht hgap h
  calc
    _ ≤ (J.card : ℝ) * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb
    _ = ∑ _i ∈ J, b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ J, a (p i) := sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ ∑ i, a (p i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      hB.eigenvalues_nonneg _
    _ = B.trace := by rw [Equiv.sum_comp p a, hB.isHermitian.trace_eq_sum_eigenvalues]; rfl

end PachSelection
