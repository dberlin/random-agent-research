module

public import PachFacetGlobal

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex

open Finset FacetWeights Orthant
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- Sum of the edges issuing from a vertex. -/
def radial (i : ι) := ∑ j, (T.v j - T.v i)

lemma radial_pairing (i j : ι) :
    T.u i ⬝ᵥ T.radial j = ((n : ℝ)+2) * (if i = j then T.height i else 0) - T.height i := by
  rw [radial, dotProduct_sum]
  simp only [dotProduct_sub, T.pairing, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true, Nat.cast_add, Nat.cast_ofNat]
  ring

lemma radial_normal {r : ℝ} (hr : ∀ i j : ι, i ≠ j → (T.v i - T.v j) ⬝ᵥ (T.v i - T.v j) = r)
    (i : ι) : T.height i • T.radial i = (((n : ℝ)+2)*r/2) • T.u i := by
  apply sub_eq_zero.mp
  apply T.edges_separate i
  intro j
  by_cases h : i = j
  · subst j; simp
  have hh (k : ι) : (T.v i - T.v j) ⬝ᵥ (T.v k - T.v i) =
      (if k = i then r/2 else 0) - (if k = j then r/2 else 0) - r/2 := by
    by_cases hk : k = i
    · subst k; simp [h]
    by_cases hj : k = j
    · subst k
      rw [ite_eq_right (Ne.symm h), ite_eq_left (rfl : j = j), ← neg_sub (T.v i) (T.v j),
        dotProduct_neg, hr i j h]
      ring
    have he : T.v k - T.v j = T.v k - T.v i + (T.v i - T.v j) := by abel
    have h₁ := hr k j hj
    rw [he, dotProduct_add, add_dotProduct, add_dotProduct, hr k i hk, hr i j h,
      dotProduct_comm (T.v k - T.v i) (T.v i - T.v j)] at h₁
    rw [ite_eq_right hk, ite_eq_right hj]
    linarith only [h₁]
  have hdot : (T.v i - T.v j) ⬝ᵥ T.radial i = -(((n : ℝ)+2)*r/2) := by
    rw [radial, dotProduct_sum]
    simp only [hh, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [dotProduct_sub, dotProduct_smul, hdot, dotProduct_smul, dotProduct_comm _ (T.u i),
    dotProduct_sub, T.pairing, T.pairing, ite_eq_left (rfl : i = i), ite_eq_right h, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Equal edge lengths imply the precise regular normal Gram matrix. -/
lemma normals_of_regular (h : T.Regular) (i j : ι) : T.u i ⬝ᵥ T.u j = regular n i j := by
  obtain ⟨r, hr, he⟩ := h
  let c := ((n : ℝ)+2)*r/2
  have hc : 0 < c := by unfold c; positivity
  have hh (p l : ι) : T.height l * (((n : ℝ)+2) * (if p = l then T.height p else 0) - T.height p) =
      c * (T.u p ⬝ᵥ T.u l) := by
    have h₁ := congrArg (fun z => T.u p ⬝ᵥ z) (T.radial_normal he l)
    simpa only [dotProduct_smul, T.radial_pairing, smul_eq_mul] using h₁
  have hs (l : ι) : ((n : ℝ)+1) * T.height l ^ 2 = c := by
    have h₁ := hh l l
    rw [ite_eq_left (rfl : l = l), T.unit, mul_one] at h₁
    linarith only [h₁]
  by_cases hij : i = j
  · subst j; simp [regular, T.unit]
  have heq : T.height i = T.height j := by
    apply (sq_eq_sq₀ (T.height_pos i).le (T.height_pos j).le).mp
    exact mul_left_cancel₀ (show (n : ℝ)+1 ≠ 0 by positivity) ((hs i).trans (hs j).symm)
  have h₁ := hh i j
  rw [ite_eq_right hij, ← heq] at h₁
  rw [regular, ite_eq_right hij, s]
  apply mul_left_cancel₀ hc.ne'
  rw [mul_neg, ← mul_div_assoc, ← neg_div, eq_div_iff (by positivity)]
  linarith only [hs i, congrArg (fun x => x * ((n : ℝ)+1)) h₁]

lemma regular_attains (h : T.Regular) (I : Finset ι) : T.internalAngle I = regularAngle I := by
  unfold internalAngle regularAngle
  rw [show (fun i j => T.u i ⬝ᵥ T.u j) = regular n by funext i j; exact T.normals_of_regular h i j]

/-- Theorem 13, growing codimensions. Equality of the minimum with the regular
value is characterized without assuming normal rigidity in either direction. -/
theorem growing_comparison (hP : Plackett ι) (q : ℕ) (hq : 4 ≤ q) (hqn : q ≤ n)
    (h : (∀ i j, i ≠ j → -(T.u i ⬝ᵥ T.u j) ≤ 1 / (100 * (q : ℝ)^4)) ∨
      (400 * q^6 ≤ n+1 ∧ ∀ i j, i ≠ j → T.u i ⬝ᵥ T.u j ≤ 0)) :
    (∃ I : Finset ι, I.card = q ∧ T.internalAngle I ≤ regularAngle I) ∧
    ((∀ I : Finset ι, I.card = q → regularAngle I ≤ T.internalAngle I) ↔ T.Regular) := by
  by_cases hreg : T.Regular
  · obtain ⟨I, _, hc⟩ := exists_subset_card_eq (s := (univ : Finset ι))
      (show q ≤ (univ : Finset ι).card by simp; omega)
    exact ⟨⟨I, hc, (T.regular_attains hreg I).le⟩,
      ⟨fun _ => hreg, fun _ I _ => (T.regular_attains hreg I).ge⟩⟩
  have hex : ∃ I : Finset ι, I.card = q ∧ T.internalAngle I < regularAngle I := by
    rcases h with hm | ⟨hk, hn⟩
    · obtain ⟨I, hc, hlt, _⟩ := T.small_angles hP q hq hm hreg
      exact ⟨I, hc, hlt⟩
    · exact T.nonobtuse_angles hP q hq hqn hk hn hreg
  obtain ⟨I,hc,hlt⟩ := hex
  exact ⟨⟨I,hc,hlt.le⟩, ⟨fun ha => (hlt.not_ge (ha I hc)).elim, fun he => (hreg he).elim⟩⟩

end PachSelection.FacetSimplex
