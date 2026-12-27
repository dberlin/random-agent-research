module

public import PachCapTensor

/-! Passing the pointwise determinant and moment estimates to symmetric convex hulls. -/

@[expose] public section

namespace PachSelection

open Finset WithLp
open scoped Pointwise

variable {d m : ℕ} {I : Type*}

local notation "E" => EuclideanSpace ℝ (Fin d)

noncomputable def capHull (y : I → Fin d → ℝ) (s : Finset I) : Set E :=
  let S := (fun j => toLp 2 (y j)) '' (s : Set I)
  convexHull ℝ (insert 0 (S ∪ -S))

variable {y : I → Fin d → ℝ} {s : Finset I}

theorem capHull_compact (y : I → Fin d → ℝ) (s : Finset I) : IsCompact (capHull y s) := by
  have h := s.finite_toSet.image (fun j => toLp 2 (y j))
  exact ((h.union h.neg).insert 0).isCompact_convexHull ℝ

theorem capHull_symmetric (y : I → Fin d → ℝ) (s : Finset I) : -capHull y s = capHull y s := by
  unfold capHull
  dsimp only
  rw [← convexHull_neg]
  congr 1
  ext x
  simp only [Set.mem_neg, Set.mem_insert_iff, Set.mem_union, neg_eq_zero, neg_neg, or_comm]

theorem capHull_zero (y : I → Fin d → ℝ) (s : Finset I) : (0 : E) ∈ capHull y s :=
  subset_convexHull ℝ _ (Set.mem_insert _ _)

theorem mem_capHull {j : I} (hj : j ∈ s) : toLp 2 (y j) ∈ capHull y s :=
  subset_convexHull ℝ _ (Or.inr (Or.inl ⟨j, hj, rfl⟩))

private theorem capHull_bound (f : E → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (hz : f 0 = 0) (he : ∀ x, f (-x) = f x) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j ∈ s, f (toLp 2 (y j)) ≤ b) {x : E} (hx : x ∈ capHull y s) : f x ≤ b := by
  refine (convexHull_min ?_ (hf.convex_le b) hx).2
  rintro z hz'
  refine ⟨Set.mem_univ _, ?_⟩
  rcases hz' with h0 | (⟨j, hj, rfl⟩ | hn)
  · rwa [h0, hz]
  · exact h j hj
  · obtain ⟨j, hj, hjz⟩ := Set.mem_neg.mp hn
    rw [← he, ← hjz]
    exact h j hj

theorem capHull_unit (hy : ∀ j, ‖toLp 2 (y j)‖ ≤ 1) {x : E} (hx : x ∈ capHull y s) :
    ‖x‖ ≤ 1 := capHull_bound norm convexOn_univ_norm norm_zero norm_neg zero_le_one (fun j _ => hy j) hx

private noncomputable def detForm (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : E →ₗ[ℝ] ℝ where
  toFun x := (M.updateRow i x.ofLp).det
  map_add' x y := Matrix.det_updateRow_add M i x.ofLp y.ofLp
  map_smul' c x := Matrix.det_updateRow_smul M i c x.ofLp

private theorem detForm_convex (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (m : ℕ) :
    ConvexOn ℝ Set.univ (fun x : E => |detForm M i x| ^ m) := by
  have h := (convexOn_univ_norm : ConvexOn ℝ Set.univ (norm : ℝ → ℝ)).comp_linearMap (detForm M i)
  exact h.pow (fun _ _ => norm_nonneg _) m

theorem capHull_leverage [Fintype I] {p : I → ℝ} {B : ℝ} (hp : ∀ j, 0 ≤ p j)
    (hm : 0 < m) (hB : 0 ≤ B) (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (h : ∀ j ∈ s, |(M.updateRow i (y j)).det| ^ m ≤
      B * ∑ k, p k * |(M.updateRow i (y k)).det| ^ m) {x : E} (hx : x ∈ capHull y s) :
    |(M.updateRow i x.ofLp).det| ^ m ≤ B * ∑ k, p k * |(M.updateRow i (y k)).det| ^ m := by
  exact capHull_bound _ (detForm_convex M i m) (by simp [hm.ne']) (by simp)
    (mul_nonneg hB (sum_nonneg fun k _ => mul_nonneg (hp k) (pow_nonneg (abs_nonneg _) _))) h hx

variable {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
  {p : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ}

theorem capHull_moment (hp : ∀ i j, 0 ≤ p i j) (hm : 0 < m) (i : Fin d)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ j ∈ s, capMoment p v m i (y j) ≤ b)
    {x : E} (hx : x ∈ capHull y s) : capMoment p v m i x.ofLp ≤ b := by
  let P := fun J : ∀ k, ι k => ∏ k, p k (J k)
  let M := fun J : ∀ k, ι k => Matrix.of fun k => v k (J k)
  let f := fun z : E => ∑ J, P J * |detForm (M J) i z| ^ m
  refine capHull_bound f ?_ (by simp [f, hm.ne']) (by simp [f]) hb h hx
  refine ⟨convex_univ, fun z _ w _ a c ha hc hac => ?_⟩
  simp only [f, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun J _ => ?_
  have hJ := (detForm_convex (M J) i m).2 (Set.mem_univ z) (Set.mem_univ w) ha hc hac
  simp only [smul_eq_mul] at hJ
  apply (mul_le_mul_of_nonneg_left hJ (show 0 ≤ P J from prod_nonneg fun _ _ => hp _ _)).trans
  exact le_of_eq (by ring)

end PachSelection

end
