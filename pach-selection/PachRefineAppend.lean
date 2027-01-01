module

public import PachRefineCut
public import PachRefineSeed

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Finset Real WithLp
open scoped InnerProductSpace
variable {d : ℕ}

lemma proj_trace_le (L : Plane d) {A : Mat d} (pos : A.PosSemidef) :
    (subspaceProjector L*A).trace ≤ A.trace := by
  have h := subspaceProjector_isStarProjection L
  have bound := (le_abs_self _).trans (projection_trace_loss_abs_le pos h h)
  rwa [h.isIdempotentElem.eq] at bound

lemma restart {B : Fin d → Mat d} (pos : ∀ i, (B i).PosSemidef) (tr : ∀ i, (B i).trace ≤ 1)
    (J E : Finset (Fin d)) (L : Plane d) :
    residual B E L ≤ residual B J L + (J \ E).card := by
  let f (i) := (subspaceProjector L*B i).trace
  have cost (i) : f i ≤ 1 := (proj_trace_le L (pos i)).trans (tr i)
  have cover : univ \ E ⊆ (univ \ J) ∪ (J \ E) := by
    intro i hi
    by_cases e : i ∈ J
    · exact mem_union_right _ (mem_sdiff.mpr ⟨e,(mem_sdiff.mp hi).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,e⟩)
  have dis : Disjoint (univ \ J) (J \ E) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have pay := sum_le_sum_of_subset_of_nonneg (f := f) cover
    (fun i _ _ => trace_nonneg (proj_psd L) (pos i))
  rw [sum_union dis] at pay
  simp only [residual,Finset.mul_sum,trace_sum]
  exact pay.trans (add_le_add le_rfl (by simpa using sum_le_sum (s := J \ E) fun i _ => cost i))

lemma projected_row {ι : Type*} [Fintype ι] (L : Plane d) (w : ι → ℝ) (v : ι → Vec d) :
    (subspaceProjector L * ∑ j, w j • vecMulVec (v j) (v j)).trace =
      ∑ j, w j * ‖L.starProjection (toLp 2 (v j))‖^2 := by
  have p := subspaceProjector_isStarProjection L
  have h := projection_mixed_moment (w := w) (x := v) rfl p (subspaceProjector L)
  simp only [real_inner_self_eq_norm_sq,p.isIdempotentElem.eq] at h
  rw [← h]
  exact sum_congr rfl fun j _ => by rw [← toEuclideanCLM_subspaceProjector]; rfl

namespace Lists
variable {κ : Fin d → Type*} [∀ i, Fintype (κ i)] {Q : ∀ i, κ i → Mat d}
  {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ} {δ : ℝ} (h : Lists Q y L δ)
include h

lemma projected_upper (W : Plane d) (i : Fin d) {r : ℝ} (rn : 0 ≤ r)
    (cap : ∀ j, ‖W.starProjection (toLp 2 (y i j))‖^2 ≤ r) :
    (subspaceProjector W * average Q L i).trace ≤ r+10*δ^2 := by
  have price := proj_trace_le W (h.row_dom i)
  rw [mul_sub,trace_sub,trace_sub] at price
  have small : (subspaceProjector W * rowMoment L y i).trace ≤ r := by
    rw [rowMoment,projected_row]
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (cap j) (h.nn i j)).trans ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left rn (h.sub i)
  linarith only [price,small,h.row_lower i,h.base_trace i]

lemma append_row (W : Plane d) (J : Finset (Fin d)) {r : ℝ} (rp : 0 < r) (cheap : 10*δ^2 ≤ r/2)
    (large : (d:ℝ)*r < residual (average Q L) J W) :
    ∃ i ∉ J, ∃ j, r/2 < ‖W.starProjection (toLp 2 (y i j))‖^2 := by
  by_contra! small
  unfold residual at large
  rw [Finset.mul_sum,trace_sum] at large
  have high := sum_le_sum (s := univ \ J) fun i hi =>
    (h.projected_upper W i (half_pos rp).le (small i (mem_sdiff.mp hi).2)).trans
      (show r/2+10*δ^2 ≤ r by linarith only [cheap])
  rw [sum_const,nsmul_eq_mul] at high
  have card : ((univ \ J).card:ℝ) ≤ d := by exact_mod_cast (card_le_univ (univ \ J)).trans_eq (Fintype.card_fin _)
  exact large.not_ge (high.trans (mul_le_mul_of_nonneg_right card rp.le))

end Lists
end PachSelection.Refine
