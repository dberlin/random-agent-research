module

public import OrthantPrice

@[expose] public section

open MeasureTheory Finset Set

namespace SphericalCovering

noncomputable section

variable {n : ℕ}

/-- Reflect coordinate `i` for `b = 0`; exchange the `i`th simplex generator
with the omitted generator for `b = 1`. -/
private def exchange (b : ℝ) (i : Fin n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x j := if j = i then -x i else x j - b * x i
  map_add' x y := by
    ext j
    by_cases h : j = i <;> simp [h] <;> ring
  map_smul' c x := by
    ext j
    by_cases h : j = i <;> simp [h]
    ring

private theorem exchange_apply (b : ℝ) (i : Fin n) (x : Fin n → ℝ) (j : Fin n) :
    exchange b i x j = if j = i then -x i else x j - b * x i := rfl

private theorem exchange_integral (b : ℝ) (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (s : Set (Fin n → ℝ)) :
    (∫ x in exchange b i ⁻¹' s, f (exchange b i x)) = ∫ x in s, f x := by
  let T := exchange b i
  have hinv : Function.Involutive T := by
    intro x
    ext j
    by_cases h : j = i <;> simp [T, exchange_apply, h]
  have hs : T.comp T = LinearMap.id := LinearMap.ext hinv
  have hd : LinearMap.det T ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hs, LinearMap.det_id]
  have hm := T.continuous_of_finiteDimensional.measurable
  have hp : MeasurePreserving T volume volume := by
    refine ⟨hm, ?_⟩
    have hn : LinearMap.det T ≠ 0 := fun h => by simp [h] at hd
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hn]
    rcases sq_eq_one_iff.mp hd with h | h <;> simp [h]
  exact hp.setIntegral_preimage_emb (MeasurableEmbedding.of_measurable_inverse hm
    (by rw [hinv.surjective.range_eq]; exact MeasurableSet.univ) hm hinv.leftInverse) f s

private theorem ae_nonzero (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (h : L ≠ 0) :
    ∀ᵐ x ∂volume, L x ≠ 0 := by
  rw [ae_iff]
  simp only [not_ne_iff]
  exact Measure.addHaar_submodule volume L.ker (mt LinearMap.ker_eq_top.mp h)

private def side (i : Fin n) : Set (Fin n → ℝ) := {x | x i ≤ 0} ∩ freedCone i

private def cell (b : ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {x | 0 < x i ∧ ∀ j, j ≠ i → b * x i < x j}

private theorem preimage_side (b : ℝ) (i : Fin n) :
    exchange b i ⁻¹' side i =ᵐ[volume] cell b i := by
  have hi : ∀ᵐ x : Fin n → ℝ ∂volume, x i ≠ 0 := by
    apply ae_nonzero (LinearMap.proj i)
    intro h
    have he := LinearMap.congr_fun h (fun _ => (1 : ℝ))
    exact one_ne_zero he
  filter_upwards [hi] with x hx
  change (exchange b i x i ≤ 0 ∧ ∀ j, j ≠ i → 0 < exchange b i x j) ↔ _
  simp only [cell, mem_ofPred_eq, exchange_apply, ite_true, neg_nonpos]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨lt_of_le_of_ne h hx.symm, fun j hj => ?_⟩
    simpa [hj] using hp j hj
  · rintro ⟨h, hp⟩
    refine ⟨h.le, fun j hj => ?_⟩
    simpa [hj] using hp j hj

/-- Transport each one-nonpositive orthant separately. The images may overlap:
for the orthogonal form all images coincide, for the simplex form they partition. -/
private theorem single_mass {Q : (Fin n → ℝ) → ℝ} (hi : Integrable (density Q))
    (b : ℝ) (hQ : ∀ i x, Q (exchange b i x) = Q x) :
    (∫ x in singleCone n, density Q x) = ∑ i, ∫ x in cell b i, density Q x := by
  have he : singleCone n = ⋃ i : Fin n, side i := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, h, hu⟩
      exact ⟨i, h, fun j hj => lt_of_not_ge fun hn => hj (hu j hn)⟩
    · rintro ⟨i, h, hp⟩
      exact ⟨i, h, fun j hj => by_contra fun hn => hj.not_gt (hp j hn)⟩
  have hm (i : Fin n) : MeasurableSet (side i) :=
    (measurableSet_le (measurable_pi_apply i) measurable_const).inter
      (open_freedCone i).measurableSet
  have hd : Pairwise (Function.onFun Disjoint (side (n := n))) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hx hy => hx.1.not_gt (hy.2 i hij)
  rw [he, integral_iUnion_fintype hm hd (fun _ => hi.integrableOn)]
  refine sum_congr rfl fun i _ => ?_
  rw [← exchange_integral b i, setIntegral_congr_set (preimage_side b i)]
  simp only [density, hQ]

/-- Orthogonal generators give one copy of the positive mass for each missing sign. -/
theorem regularPrice_one (hn : 3 ≤ n) : regularPrice n 1 = 2 * n := by
  have hn' : 1 < n := by omega
  have hi := regular_integrable hn' zero_lt_one (by exact_mod_cast hn')
  have hQ (i : Fin n) (x : Fin n → ℝ) :
      regularForm n 1 (exchange 0 i x) = regularForm n 1 x := by
    simp only [regularForm, sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i <;> simp [exchange_apply, h]
  have hc (i : Fin n) : cell 0 i = positiveCone n := by
    ext x
    constructor
    · rintro ⟨h, hp⟩ j
      by_cases hj : j = i
      · rwa [hj]
      · simpa using hp j hj
    · exact fun hp => ⟨hp i, fun j _ => by simpa using hp j⟩
  rw [regularPrice, price, single_mass hi 0 hQ]
  simp only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_right₀ _ (density_mass_pos hi).ne', two_mul]

private theorem simplex_invariant (hn : 3 ≤ n) (i : Fin n) (x : Fin n → ℝ) :
    regularForm n (1 / n) (exchange 1 i x) = regularForm n (1 / n) x := by
  have hs : (∑ j, exchange 1 i x j) = (∑ j, x j) - n * x i - x i := by
    have he (j : Fin n) : exchange 1 i x j = x j - x i - (if j = i then x i else 0) := by
      by_cases h : j = i <;> simp [exchange_apply, h]
    simp [he, sum_sub_distrib]
  have ht : (∑ j, (exchange 1 i x j) ^ 2) =
      (∑ j, x j ^ 2) - 2 * x i * (∑ j, x j) + n * x i ^ 2 + x i ^ 2 := by
    have he (j : Fin n) : (exchange 1 i x j) ^ 2 =
        x j ^ 2 - 2 * x i * x j + x i ^ 2 + (if j = i then x i ^ 2 else 0) := by
      by_cases h : j = i <;> simp [exchange_apply, h] <;> ring
    simp [he, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have ha : (1 / n - 1) / (n - 1 : ℝ) = -(1 / n) := by
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  simp only [regularForm, ha, hs, ht]
  field_simp
  ring

private theorem cell_partition (hn : 3 ≤ n) :
    (⋃ i : Fin n, cell 1 i) =ᵐ[volume] positiveCone n := by
  have hdiff : ∀ᵐ x : Fin n → ℝ ∂volume, ∀ i j, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    let p (k : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
    let L := p i - p j
    have hL : L ≠ 0 := by
      intro h
      have he := LinearMap.congr_fun h (fun k => if k = i then (1 : ℝ) else 0)
      simp [L, p, Ne.symm hij] at he
    filter_upwards [ae_nonzero L hL] with x hx
    exact fun _ => sub_ne_zero.mp hx
  filter_upwards [hdiff] with x hx
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, h, hp⟩ j
    by_cases hj : j = i
    · rwa [hj]
    · exact h.trans (by simpa using hp j hj)
  · intro hp
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image x ⟨⟨0, by omega⟩, mem_univ _⟩
    refine ⟨i, hp i, fun j hj => ?_⟩
    rw [one_mul]
    exact lt_of_le_of_ne (hi j (mem_univ j)) (hx i j (Ne.symm hj))

/-- For the centered simplex, exchanging the omitted generator with `i` maps
its one-negative orthant to the positive points with unique minimum at `i`. -/
theorem regularPrice_one_div (hn : 3 ≤ n) : regularPrice n (1 / n) = n + 1 := by
  have hn' : 1 < n := by omega
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn'
  have hi := regular_integrable hn' (by positivity : (0 : ℝ) < 1 / n)
    (((div_lt_one (zero_lt_one.trans hnR)).mpr hnR).trans hnR)
  have hm (i : Fin n) : MeasurableSet (cell 1 i) := by
    simp only [cell, ofPred_and, ofPred_forall]
    exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_const.mul (measurable_pi_apply i)) (measurable_pi_apply j))
  have hd : Pairwise (Function.onFun Disjoint (cell (n := n) 1)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h : x i < x j := by simpa using hx.2 j (Ne.symm hij)
    exact h.not_ge (by simpa using (hy.2 i hij).le)
  rw [regularPrice, price, single_mass hi 1 (simplex_invariant hn),
    ← integral_iUnion_fintype hm hd (fun _ => hi.integrableOn),
    setIntegral_congr_set (cell_partition hn), div_self (density_mass_pos hi).ne']

end
end SphericalCovering
