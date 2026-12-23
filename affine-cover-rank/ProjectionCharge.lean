import ShiftMultiplier

namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n m : ℕ}

/-- Normalize separately on each occupied fiber. The entire normalized energy,
not just the number of peaks, is controlled by the original table rank. -/
theorem fiber_energy (f : Cube n → ℝ) (A : Cube m →ₗ[ZMod 2] Cube n)
    (X U Y : Finset (Cube n)) {γ : ℝ}
    (floor : ∀ z, γ * 2 ^ n ≤ ((U.filter fun x => x + z ∈ Y).card : ℝ))
    (stable : ∀ x ∈ U, ∀ t, x + A t ∈ X) :
    ∃ w : Cube m → ℝ, (∀ u, (w (tr A u) * walsh f u) ^ 2 ≤ 1) ∧
      (∀ p ∈ (wsupp f).image (tr A), ∃ u, tr A u = p ∧ w p * walsh f u = 1) ∧
      γ * ∑ u, (w (tr A u) * walsh f u) ^ 2 ≤ (tbl f X Y).rank := by
  classical
  let P := (wsupp f).image (tr A)
  have pick (p : Cube m) : ∃ v : Cube n, p ∈ P →
      tr A v = p ∧ walsh f v ≠ 0 ∧ ∀ u, tr A u = p → walsh f u ^ 2 ≤ walsh f v ^ 2 := by
    by_cases h : p ∈ P
    · obtain ⟨a,ha,ea⟩ := mem_image.mp h
      obtain ⟨v,hv,high⟩ := exists_max_image (univ.filter fun u => tr A u = p)
        (fun u => walsh f u ^ 2) ⟨a,mem_filter.mpr ⟨mem_univ _,ea⟩⟩
      refine ⟨v, fun _ => ⟨(mem_filter.mp hv).2, ?_, fun u hu =>
        high u (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩⟩
      have pos := lt_of_lt_of_le (sq_pos_of_ne_zero (mem_filter.mp ha).2)
        (high a (mem_filter.mpr ⟨mem_univ _,ea⟩))
      exact fun e => by simp [e] at pos
    · exact ⟨0,fun hp => (h hp).elim⟩
  choose v hv using pick
  let w := fun p => (walsh f (v p))⁻¹
  have cap (u) : (w (tr A u) * walsh f u) ^ 2 ≤ 1 := by
    by_cases h : walsh f u = 0
    · simp [h]
    have hu := hv _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
    rw [show w (tr A u) = (walsh f (v (tr A u)))⁻¹ from rfl, mul_pow, inv_pow,
      inv_mul_le_iff₀ (sq_pos_of_ne_zero hu.2.1), mul_one]
    exact hu.2.2 u rfl
  refine ⟨w,cap,fun p hp => ⟨v p,(hv p hp).1,inv_mul_cancel₀ (hv p hp).2.1⟩,?_⟩
  obtain ⟨g,hw,hr⟩ := shift_multiplier f A X U Y stable w
  have h := tail_rank g U Y ∅ floor (m := 1) (fun u _ => by rw [hw]; exact cap u) zero_le_one
  simp only [notMem_empty, not_false_eq_true, filter_true, card_empty, Nat.cast_zero,
    add_zero, one_mul, hw] at h
  exact h.trans (by exact_mod_cast hr)

/-- Lemma 11 for arbitrary linear projections, with no choice of complementary basis. -/
theorem projection_charge (f : Cube n → ℝ) (A : Cube m →ₗ[ZMod 2] Cube n)
    (X U Y : Finset (Cube n)) {γ : ℝ} (hγ : 0 ≤ γ)
    (floor : ∀ z, γ * 2 ^ n ≤ ((U.filter fun x => x + z ∈ Y).card : ℝ))
    (stable : ∀ x ∈ U, ∀ t, x + A t ∈ X) :
    γ * ((wsupp f).image (tr A)).card ≤ (tbl f X Y).rank := by
  classical
  obtain ⟨w,_,peak,cost⟩ := fiber_energy f A X U Y floor stable
  let P := (wsupp f).image (tr A)
  choose! v hv he using peak
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hγ) cost
  calc
    (P.card : ℝ) = ∑ _p ∈ P, (1 : ℝ) := by simp
    _ = ∑ u ∈ P.image v, (w (tr A u) * walsh f u) ^ 2 := by
      rw [sum_image (fun a ha b hb e => (hv a ha).symm.trans ((congrArg (tr A) e).trans (hv b hb)))]
      exact sum_congr rfl fun p hp => by rw [hv p hp,he p hp,one_pow]
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

end
end AffineCoverRank.Flats
