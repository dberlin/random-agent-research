import FlatGeometry

namespace AffineCoverRank.Flats
open Real Finset Classical
noncomputable section

abbrev Grass (n j : ℕ) := {U : Space n // dim U = j}

theorem grass_nonempty {n j : ℕ} (hj : j ≤ n) : Nonempty (Grass n j) := by
  let e : (Cube j × Cube (n - j)) ≃ₗ[ZMod 2] Cube n :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod, Nat.add_sub_of_le hj])
  let f := e.toLinearMap.comp (LinearMap.inl (ZMod 2) (Cube j) (Cube (n - j)))
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst (e.injective h)
  exact ⟨f.range, by simp [dim, LinearMap.finrank_range_of_inj hf]⟩

private lemma normalized_form {n : ℕ} {x : Cube n} (hx : x ≠ 0) :
    ∃ f : Cube n →ₗ[ZMod 2] ZMod 2, f x = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := not_forall.mp fun h => hx (funext h)
  exact ⟨(x i)⁻¹ • LinearMap.proj i, inv_mul_cancel₀ hi⟩

private lemma move_point {n : ℕ} {x y : Cube n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : Cube n ≃ₗ[ZMod 2] Cube n, e x = y := by
  obtain ⟨f, hf⟩ := normalized_form hx
  obtain ⟨g, hg⟩ := normalized_form hy
  have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  obtain ⟨l, hlx, hly⟩ : ∃ l : Cube n →ₗ[ZMod 2] ZMod 2, l x = 1 ∧ l y = 1 := by
    rcases binary (f y) with fy | fy
    · rcases binary (g x) with gx | gx
      · exact ⟨f + g, by simp [hf, gx], by simp [hg, fy]⟩
      · exact ⟨g, gx, hg⟩
    · exact ⟨f, hf, fy⟩
  let t : Cube n →ₗ[ZMod 2] Cube n := LinearMap.id + l.smulRight (x + y)
  have ht (z : Cube n) : t z = z + l z • (x + y) := rfl
  have hi : Function.Involutive t := by
    intro z
    rw [ht, ht, map_add, map_smul, map_add, hlx, hly, CharTwo.add_self_eq_zero,
      smul_zero, add_zero, add_assoc, add_self_cube, add_zero]
  refine ⟨LinearEquiv.ofInvolutive t hi, ?_⟩
  change t x = y
  rw [ht, hlx, one_smul, ← add_assoc, add_self_cube, zero_add]

private lemma outside_const {n j : ℕ} {x y : Cube n} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∑ U : Grass n j, if x ∈ U.val then (0 : ℝ) else 1) =
      ∑ U : Grass n j, if y ∈ U.val then (0 : ℝ) else 1 := by
  obtain ⟨e, rfl⟩ := move_point hx hy
  let E : Grass n j ≃ Grass n j :=
    (Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv fun U => by
      change dim U = j ↔ dim (U.map e.toLinearMap) = j
      rw [dim, dim, (U.equivMapOfInjective e.toLinearMap e.injective).finrank_eq]
  refine Fintype.sum_equiv E _ _ fun U => ?_
  have h : e x ∈ (E U).val ↔ x ∈ U.val := by
    change e x ∈ U.val.map e.toLinearMap ↔ _
    rw [Submodule.mem_map_equiv, e.symm_apply_apply]
  simp only [h]

private lemma outside_total {n j : ℕ} (U : Grass n j) :
    (∑ x : Cube n, if x ∈ U.val then (0 : ℝ) else 1) = 2 ^ n - 2 ^ j := by
  have h : (∑ x : Cube n, if x ∈ U.val then (1 : ℝ) else 0) = 2 ^ j := by
    rw [← sum_filter, sum_const, ← Fintype.card_subtype, dim_card, U.property]
    simp
  rw [← h, eq_sub_iff_add_eq, ← sum_add_distrib]
  calc
    _ = ∑ _ : Cube n, (1 : ℝ) := by
      apply sum_congr rfl
      intro x _
      split <;> simp
    _ = _ := by simp [ZMod.card]

theorem uniform_outside {n j : ℕ} (hj : j < n) (x : Cube n) (hx : x ≠ 0) :
    (∑ U : Grass n j, if x ∈ U.val then (0 : ℝ) else 1) =
      Fintype.card (Grass n j) * (((2 : ℝ)^n - 2^j) / (2^n - 1)) := by
  let c := ∑ U : Grass n j, if x ∈ U.val then (0 : ℝ) else 1
  have h (y : Cube n) : (∑ U : Grass n j, if y ∈ U.val then (0 : ℝ) else 1) =
      c - (if y = 0 then c else 0) := by
    by_cases hy : y = 0
    · simp [hy]
    · simpa only [ite_eq_right hy, sub_zero] using (outside_const (j := j) hy hx :
        _ = c)
  have hn : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  rw [← mul_div_assoc, eq_div_iff (sub_ne_zero.mpr hn.ne')]
  calc
    _ = ∑ y : Cube n, (c - if y = 0 then c else 0) := by
      rw [sum_sub_distrib, sum_const, sum_ite_eq']
      simp [ZMod.card, c, sub_mul, mul_comm]
    _ = _ := by
      simp_rw [← h]
      rw [sum_comm]
      simp_rw [outside_total]
      rw [sum_const, card_univ, nsmul_eq_mul]

end
end AffineCoverRank.Flats
