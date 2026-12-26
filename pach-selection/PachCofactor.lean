module

public import PachJoint
public import PachLeverage

/-! The cofactor comparison for an actual balanced transversal (§4.1).
We sample the other rows by sampling a full transversal and overwriting row `i`.
The discarded coordinate has total mass one, even for laws on the boundary. -/

@[expose] public section

namespace PachSelection

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
  (X : ∀ i, κ i → ι → ℝ)

/-- Column `i` of the adjugate, indexed by a full auxiliary draw. -/
noncomputable def frameCofactor (i : ι) (J : ∀ l, κ l) : ι → ℝ :=
  (Matrix.of fun l => X l (J l)).adjugateᵀ i

theorem frameCofactor_update (i : ι) (J : ∀ l, κ l) (j : κ i) :
    frameCofactor X i (Function.update J i j) = frameCofactor X i J := by
  funext k
  simp only [frameCofactor, transpose_apply, adjugate_apply]
  congr 1
  ext l m
  by_cases hl : l = i
  · subst l; simp
  · simp [hl]

/-- Row expansion does not require invertibility of the sampled matrix. -/
theorem dotProduct_frameCofactor (i : ι) (J : ∀ l, κ l) (x : ι → ℝ) :
    x ⬝ᵥ frameCofactor X i J = ((Matrix.of fun l => X l (J l)).updateRow i x).det := by
  let A := Matrix.of fun l => X l (J l)
  rw [dotProduct_comm]
  change (A.adjugateᵀ *ᵥ x) i = (A.updateRow i x).det
  rw [adjugate_transpose, ← cramer_eq_adjugate_mulVec, cramer_apply,
    updateCol_transpose, det_transpose]

theorem dotProduct_frameCofactor_index (i : ι) (J : ∀ l, κ l) (j : κ i) :
    X i j ⬝ᵥ frameCofactor X i J =
      (Matrix.of fun l => X l (Function.update J i j l)).det := by
  rw [dotProduct_frameCofactor]
  congr 1
  ext l m
  by_cases hl : l = i
  · subst l; simp
  · simp [hl]

variable [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {q p : ∀ i, κ i → ℝ}

/-- Pushing the product law through insertion of a fixed index gives the
product of the other laws on the corresponding fiber. No division by `q i j`. -/
theorem sum_frameProduct_insert (i : ι) (hs : ∑ k, q i k = 1) (j : κ i)
    (f : (∀ l, κ l) → ℝ) :
    (∑ J : ∀ l, κ l, (∏ l, q l (J l)) * f (Function.update J i j)) =
      ∑ J ∈ univ.filter (fun J : ∀ l, κ l => J i = j),
        (∏ l ∈ univ.erase i, q l (J l)) * f J := by
  rw [← sum_fiberwise univ (fun J : ∀ l, κ l => J i)]
  conv_rhs => rw [← one_mul (∑ _J ∈ _, _), ← hs, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_bij' (fun J _ => Function.update J i j) (fun J _ => Function.update J i k)
    (by simp) (by simp) ?_ ?_ ?_
  · intro J hJ
    rw [Function.update_idem, ← (mem_filter.mp hJ).2, Function.update_eq_self]
  · intro J hJ
    rw [Function.update_idem, ← (mem_filter.mp hJ).2, Function.update_eq_self]
  · intro J hJ
    rw [← mul_prod_erase univ (fun l => q l (J l)) (mem_univ i), (mem_filter.mp hJ).2,
      ← mul_assoc]
    congr 2
    exact prod_congr rfl fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]

/-- Resampling one row independently from its own law preserves the joint law. -/
theorem sum_frameProduct_resample (i : ι) (hs : ∑ k, q i k = 1)
    (f : (∀ l, κ l) → ℝ) :
    (∑ J : ∀ l, κ l, (∏ l, q l (J l)) * ∑ j, q i j * f (Function.update J i j)) =
      ∑ J : ∀ l, κ l, (∏ l, q l (J l)) * f J := by
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [← sum_fiberwise univ (fun J : ∀ l, κ l => J i)]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = q i j * ∑ J : ∀ l, κ l, (∏ l, q l (J l)) * f (Function.update J i j) := by
      rw [mul_sum]
      exact sum_congr rfl fun J _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_frameProduct_insert i hs, mul_sum]
      refine sum_congr rfl fun J hJ => ?_
      rw [← mul_prod_erase univ (fun l => q l (J l)) (mem_univ i), (mem_filter.mp hJ).2,
        mul_assoc]

/-- The quadratic form used by leverage is exactly the replacement moment
appearing in the stationarity bound, including at zero-mass candidates. -/
theorem frameCofactor_secondMoment (i : ι) (hs : ∑ k, q i k = 1) (j : κ i) :
    (∑ J : ∀ l, κ l, (∏ l, q l (J l)) * (X i j ⬝ᵥ frameCofactor X i J) ^ 2) =
      replacementMoment q X i j := by
  simp_rw [dotProduct_frameCofactor_index]
  exact sum_frameProduct_insert i hs j (fun J => (Matrix.of fun l => X l (J l)).det ^ 2)

/-- A leverage profile depending only on the other rows, with the pointwise
payment of §4.1 for all possible replacements simultaneously. -/
theorem exists_frameCofactor_payment (i : ι) (hq : q ∈ frameLaws κ)
    (hpos : ∀ l j, 0 < q l j)
    (hbal : ∀ j, q i j * √(replacementMoment q X i j) ≤ p i j * √(∑ J, frameWeight q X J)) :
    ∃ ℓ : (∀ l, κ l) → ℝ, (∀ J, 0 ≤ ℓ J) ∧ (∀ J j, ℓ (Function.update J i j) = ℓ J) ∧
      (∑ J, (∏ l, q l (J l)) * ℓ J) ≤ Fintype.card ι ∧
      ∀ J j, q i j * |(Matrix.of fun l => X l (Function.update J i j l)).det| ≤
        p i j * √((∑ I, frameWeight q X I) * ℓ J) := by
  let Q := fun J : ∀ l, κ l => ∏ l, q l (J l)
  have hQ (J) : 0 < Q J := prod_pos fun l _ => hpos l (J l)
  have hZ : 0 ≤ ∑ J, frameWeight q X J :=
    sum_nonneg fun J _ => mul_nonneg (hQ J).le (sq_nonneg _)
  obtain ⟨s, hs, hc, he⟩ := exists_cofactorLeverage Q (frameCofactor X i) (fun J => (hQ J).le)
  let ℓ := fun J => ∑ k, q i k * s (Function.update J i k)
  have hn (J) : 0 ≤ ℓ J := sum_nonneg fun k _ => mul_nonneg ((hq i).1 k) (hs _)
  refine ⟨ℓ, hn, fun J j => by simp only [ℓ, Function.update_idem],
    (sum_frameProduct_resample i (hq i).2 s).le.trans hc, ?_⟩
  intro J j
  rw [← dotProduct_frameCofactor_index]
  refine cofactor_payment ((hq i).1 j) hZ (hn J) (hbal j) ?_
  rw [← frameCofactor_secondMoment X i (hq i).2 j]
  unfold ℓ
  rw [sum_mul]
  conv_lhs => rw [← one_mul ((X i j ⬝ᵥ frameCofactor X i J) ^ 2), ← (hq i).2, sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((hq i).1 k)
  have h := he (X i j) (Function.update J i k) (hQ _)
  rw [frameCofactor_update] at h
  exact h

/-- Convert a conditional bound for the original row law to a joint bound
under the determinant weight. `f` can depend on the whole updated transversal. -/
theorem balanced_frame_payment_average (i : ι) (hq : q ∈ frameLaws κ)
    (hbal : ∀ j, q i j * √(replacementMoment q X i j) ≤ p i j * √(∑ J, frameWeight q X J))
    (f : (∀ l, κ l) → ℝ) {K : ℝ} (hf : ∀ J, 0 ≤ f J) (hK : 0 ≤ K)
    (hrow : ∀ J : ∀ l, κ l, (∑ j, p i j *
      |(Matrix.of fun l => X l (Function.update J i j l)).det| * f (Function.update J i j)) ≤ K) :
    ∑ J, frameWeight q X J * f J ≤ √((∑ J, frameWeight q X J) * Fintype.card ι) * K := by
  let Q := fun J : ∀ l, κ l => ∏ l, q l (J l)
  have hQ (J) : 0 ≤ Q J := prod_nonneg fun l _ => (hq l).1 (J l)
  have hZ : 0 ≤ ∑ J, frameWeight q X J :=
    sum_nonneg fun J _ => mul_nonneg (hQ J) (sq_nonneg _)
  have h := cofactor_payment_average Q (frameCofactor X i) (X i) (q i) (p i)
    (fun J j => f (Function.update J i j)) hQ (sum_frameProduct fun l => (hq l).2)
    (hq i).1 (fun J j => hf _) hZ hK
    (fun j => by unfold Q; rw [frameCofactor_secondMoment X i (hq i).2]; exact hbal j)
    (fun J _ => by simp_rw [dotProduct_frameCofactor_index]; exact hrow J)
  simp_rw [dotProduct_frameCofactor_index, mul_assoc] at h
  have he := sum_frameProduct_resample i (hq i).2
    (fun J => (Matrix.of fun l => X l (J l)).det ^ 2 * f J)
  simp only [frameWeight, mul_assoc]
  exact he.ge.trans h

/-- One balanced frame works for every color and every conditional event test.
The only extra input to the estimate is the one-row original-mass bound. -/
theorem exists_balanced_frame_payment [∀ i, Nonempty (κ i)]
    (V : ∀ i, κ i → ι → ℝ) (p : ∀ i, κ i → ℝ)
    (hV : ∀ i j, V i j ⬝ᵥ V i j = 1)
    (hd : ∀ J : ∀ i, κ i, (Matrix.of fun i => V i (J i)).det ≠ 0)
    (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1) :
    ∃ X ∈ closure (frameOrbit V), ∃ q ∈ frameLaws κ,
      (∀ i j, X i j ⬝ᵥ X i j = 1) ∧ (∀ i j, 0 < q i j) ∧
      (∀ J, 0 < frameWeight q X J) ∧ (∑ i, frameMoment (q i) (X i)) = 1 ∧
      (∀ i j, q i j * √(replacementMoment q X i j) ≤ p i j * √(∑ J, frameWeight q X J)) ∧
      ∀ (i : ι) (f : (∀ l, κ l) → ℝ) (K : ℝ), (∀ J, 0 ≤ f J) → 0 ≤ K →
        (∀ J : ∀ l, κ l, (∑ j, p i j * |(Matrix.of fun l => X l (Function.update J i j l)).det| *
          f (Function.update J i j)) ≤ K) →
        ∑ J, frameWeight q X J * f J ≤ √((∑ J, frameWeight q X J) * Fintype.card ι) * K := by
  obtain ⟨Y, hy, r, hr, hu, hpos, hw, hiso, hb⟩ := exists_balanced_frame V p hV hd hp hs
  exact ⟨Y, hy, r, hr, hu, hpos, hw, hiso, hb,
    fun i f _ => balanced_frame_payment_average Y i hr (hb i) f⟩

end PachSelection

end
