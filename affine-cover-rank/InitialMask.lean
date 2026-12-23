import SmallFloor
import BadAnswers

namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n : ℕ}

private lemma accepted_charge (f : Cube n → ℝ) (X Y : Finset (Cube n))
    (K : Space n) (a z : Cube n) (hx : ∀ x, x+a ∈ perp K → x ∈ X)
    {τ : ℝ} (ht : 0 < τ) (hc : τ ≤ ((cell Y (perp K) (z+a)).card : ℝ)) :
    (sp (f * mask K z) : ℝ) ≤ 2 ^ n * (tbl f X Y).rank / τ := by
  classical
  let C := cell Y (perp K) (z+a)
  have charge := piece_charge f X Y (C.image (· + z)) (perp K) a z hx (by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hm⟩ := mem_cell.mp hy
    rw [add_assoc,add_assoc,add_self_cube,add_zero]
    exact ⟨hm,hy⟩)
  rw [card_image_of_injective _ (fun _ _ h => add_right_cancel h),perp_perp] at charge
  obtain ⟨r⟩ := hasRep f K z
  have eq : f * mask K z = mask K z * r.g := by
    funext x
    by_cases h : x+z ∈ perp K
    · simp [mask,h,r.agree x h]
    · simp [mask,h]
  rw [eq]
  have bound := (sp_mul_le (mask K z) r.g).trans (Nat.mul_le_mul_right _ (mask_sp K z))
  rw [r.count] at bound
  refine (Nat.cast_le.mpr bound).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,le_div_iff₀ ht]
  have localBound := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (localSp f K z))).trans charge
  calc
    _ = 2 ^ dim K * (τ * localSp f K z) := by ring
    _ ≤ 2 ^ dim K * (2 ^ dim (perp K) * (tbl f X Y).rank) :=
      mul_le_mul_of_nonneg_left localBound (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,dim_perp]

theorem initial_mask (f : Cube n → ℝ) (X Y : Finset (Cube n)) (K : Space n)
    (a : Cube n) (hx : ∀ x, x+a ∈ perp K → x ∈ X) {τ : ℝ} (ht : 0 < τ) :
    (sp (f * (fun z => accepts Y K τ (z+a))) : ℝ) ≤
      2 ^ dim K * (2 ^ n * (tbl f X Y).rank / τ) := by
  classical
  choose z hz using tr_surj _ (inc_inj K)
  let I := univ.filter fun y => τ ≤ ((cell Y (perp K) (z y+a)).card : ℝ)
  have eq : f * (fun x => accepts Y K τ (x+a)) = ∑ y ∈ I, f * mask K (z y) := by
    funext x
    let j := tr (inc K) x
    have test (y) : x + z y ∈ perp K ↔ j = y := by
      rw [perp,LinearMap.mem_ker,map_add,hz,add_eq_zero_iff_eq']
    have same : x+a + (z j+a) ∈ perp K := by
      rw [add_add_add_comm,add_self_cube,add_zero]
      exact (test j).mpr rfl
    rw [Pi.mul_apply,accepts_depends Y K τ same,Finset.sum_apply]
    unfold I
    rw [sum_filter,sum_eq_single_of_mem j (mem_univ _)]
    · by_cases h : τ ≤ ((cell Y (perp K) (z j+a)).card : ℝ) <;>
        simp [accepts,h,mask,test]
    · intro y _ hy
      simp [mask,test,Ne.symm hy]
  rw [eq]
  refine (Nat.cast_le.mpr (sp_sum_le I (fun y => f * mask K (z y)))).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (s := I) fun y hy => accepted_charge f X Y K a (z y) hx ht
    (mem_filter.mp hy).2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← card_cube]
  exact Nat.cast_le.mpr (card_le_univ I)

end
end AffineCoverRank.Flats
