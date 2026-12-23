import RatioStage

/-! The beginning and end of the ratio procedure use the original XOR
table and per-sum representation floor, respectively. -/
namespace AffineCoverRank.Flats.ColumnData
open Finset Real
noncomputable section
variable {n s w M k e : ℕ} (D : ColumnData n s)

theorem start (f : Cube n → ℝ) (X : Finset (Cube n))
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+D.a i ∈ perp (D.K i))
    (size : (2:ℝ)^n ≤ 2^w * D.budget)
    (cap : ⌊2^w * (2^n * (tbl f X D.Y).rank / D.τ : ℝ)⌋₊ ≤ M) :
    D.Live (sp f) w M 0 := by
  classical
  let I := univ.filter fun i => dim (D.K i) ≤ w
  have tiny (i) (hi : i ∉ I) : (2:ℝ)^dim (perp (D.K i)) ≤ D.budget := by
    have gt : w < dim (D.K i) := lt_of_not_ge fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^w by positivity)
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by have := dim_perp (D.K i); omega)).trans size
  have trId : tr (LinearMap.id : Cube n →ₗ[ZMod 2] Cube n) = LinearMap.id := by
    ext v i
    simp [tr,dot,Pi.single_apply]
  refine ⟨f,LinearMap.id,0,⊥,I,∅,rfl,by simp [perp_bot],cut_start _ _ _ _ _ I tiny,
    by simp,fun i hi => ?_,fun i hi => ?_⟩
  · rw [trId,Submodule.map_id]; exact (mem_filter.mp hi).2
  · have hiw : dim (D.K i) ≤ w := (mem_filter.mp hi).2
    have hx (x) (hh : x+D.a i ∈ perp (D.K i)) := (pieces x).mpr ⟨i,hh⟩
    have bound := initial_mask f X D.Y (D.K i) (D.a i) hx D.threshold
    have price := bound.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hiw)
      (div_nonneg (by positivity) D.threshold.le))
    simp only [LinearMap.id_apply,add_zero,test]
    exact (Nat.le_floor price).trans cap

/-- An accepting mask exists on every sum of the current slice. No
normalization or count of retained pieces is needed for the final cover. -/
theorem finish (live : D.Live k w M e) (kw : 0 < k) (ww : 1 ≤ w) (m : 1 ≤ (M:ℝ))
    (X : Finset (Cube n)) (pieces : ∀ x, x ∈ X → ∃ i, x+D.a i ∈ perp (D.K i))
    (threshold : D.τ ≤ D.budget)
    (floor : ∀ y, D.α * 2^n + s * D.budget < ((X.filter fun x => x+y ∈ D.Y).card : ℝ)) :
    logb 2 k ≤ 1 + logb 2 M + 2*w*(24*logb 2 (3*M) + 48*w + 1) := by
  classical
  obtain ⟨h,A,b,W,I,E,rfl,ran,state,_,width,price⟩ := live
  have hn : h ≠ 0 := by rintro rfl; simp [sp,wsupp,walsh] at kw
  apply mere_cover h hn ww m
  intro x
  let y := A x+b
  let owner (i : Fin s) := cell univ (perp (D.K i)) (D.a i)
  have cover (v) (hv : v ∈ X) : ∃ i, v ∈ owner i := by
    obtain ⟨i,hi⟩ := pieces _ hv
    exact ⟨i,mem_cell.mpr ⟨mem_univ _,hi⟩⟩
  have hy : y+b ∈ perp W := by rw [← ran]; exact ⟨x,by simp [y,add_assoc,add_self_cube]⟩
  have hgap := state.gap D.positive.le (D.threshold.le.trans threshold) threshold X owner cover
    (fun _ _ h => (mem_cell.mp h).2) y hy
  have ex : ∃ i ∈ I, D.test i y = 1 := by
    by_contra! bad
    have zero (i) (hi : i ∈ I) : accepts D.Y (D.K i) D.τ (y+D.a i) = 0 := by
      unfold accepts
      exact ite_eq_right (fun he => bad i hi (ite_eq_left he))
    rw [sum_eq_zero (fun i hi => by rw [zero i hi,mul_zero]),add_zero] at hgap
    exact (floor y).not_ge hgap
  obtain ⟨i,hi,yes⟩ := ex
  refine ⟨_,width i hi,Nat.cast_le.mpr ((local_le (g := h * (fun v => D.test i (A v+b))) ?_).trans
    (price i hi))⟩
  intro v hv
  rw [Pi.mul_apply,D.test_constant A b i v x hv,show D.test i (A x+b) = 1 from yes,mul_one]

end
end AffineCoverRank.Flats.ColumnData
