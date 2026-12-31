module

public import PachCapHull

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open Finset Metric WithLp
open scoped RealInnerProductSpace Pointwise
variable {d : ℕ} {ι : Type*} [Fintype ι] {y : ι → Fin d → ℝ} {p : ι → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The covariance bound is used only on unit directions. No centering
is imposed: these are the second moments of the normalized lifts. -/
def SecondMoment (p : ι → ℝ) (y : ι → Fin d → ℝ) (b : ℝ) :=
  ∀ u : E, ‖u‖ = 1 → b ≤ ∑ i, p i * ⟪u,toLp 2 (y i)⟫^2

lemma retained_support [DecidableEq ι] (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hy : ∀ i, ‖toLp 2 (y i)‖ ≤ 1) {b r : ℝ} (hm : SecondMoment p y b)
    {s : Finset ι} (h : r^2 + ∑ i ∈ sᶜ, p i < b) (u : E) (hu : ‖u‖ = 1) :
    ∃ i ∈ s, r ≤ |⟪u,toLp 2 (y i)⟫| := by
  by_contra! hn
  have hk : ∑ i ∈ s, p i * ⟪u,toLp 2 (y i)⟫^2 ≤ r^2 := by
    calc
      _ ≤ ∑ i ∈ s, p i * r^2 := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hn i hi).le _
      _ ≤ ∑ i, p i * r^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => mul_nonneg (hp i) (sq_nonneg _))
      _ = r^2 := by rw [← sum_mul,hs,one_mul]
  have hd : ∑ i ∈ sᶜ, p i * ⟪u,toLp 2 (y i)⟫^2 ≤ ∑ i ∈ sᶜ, p i := by
    refine sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) ?_
    have h₁ := abs_real_inner_le_norm u (toLp 2 (y i))
    rw [hu,one_mul] at h₁
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h₁.trans (hy i))
  have he := hm u hu
  rw [← sum_add_sum_compl s] at he
  exact h.not_ge (he.trans (add_le_add hk hd))

/-- An inball for the symmetric hull after any deletion charged to the
original law; the separating direction is chosen *after* the deletion. -/
theorem deleted_inradius [DecidableEq ι] (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hy : ∀ i, ‖toLp 2 (y i)‖ ≤ 1) {b r : ℝ} (hm : SecondMoment p y b)
    {s : Finset ι} (h : r^2 + ∑ i ∈ sᶜ, p i < b) :
    closedBall (0:E) r ⊆ capHull y s := by
  intro x hx
  by_contra hn
  obtain ⟨f,a,hf,hx'⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (capHull_compact y s).isClosed hn
  have ha : 0 < a := by simpa using hf 0 (capHull_zero y s)
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have he (z : E) : ⟪v,z⟫ = f z := InnerProductSpace.toDual_symm_apply
  have hv : v ≠ 0 := by
    intro hz
    rw [← he,hz,inner_zero_left] at hx'
    exact ha.not_ge hx'.le
  have hpos := norm_pos_iff.mpr hv
  obtain ⟨i,hi,hlarge⟩ := retained_support hp hs hy hm h (‖v‖⁻¹ • v) (norm_smul_inv_norm hv)
  rw [real_inner_smul_left,he,abs_mul,abs_of_pos (inv_pos.mpr hpos),le_inv_mul_iff₀ hpos] at hlarge
  have hmem : toLp 2 (y i) ∈ capHull y s := mem_capHull hi
  have hneg : -(toLp 2 (y i)) ∈ capHull y s := by
    rw [← capHull_symmetric]
    exact Set.mem_neg.mpr (by rwa [neg_neg])
  have ha' : |f (toLp 2 (y i))| < a := by
    rw [abs_lt]
    have h₁ := hf _ hneg
    rw [map_neg] at h₁
    exact ⟨neg_lt.mp h₁,hf _ hmem⟩
  have hx₁ : f x ≤ ‖v‖ * r := by
    rw [← he]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hpos.le))
  exact ha'.not_ge (hx'.le.trans (hx₁.trans hlarge))

end PachSelection.LiftBound
