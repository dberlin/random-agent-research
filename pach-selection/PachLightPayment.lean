module

public import PachLightEvent
public import PachLightShell
public import PachCapBasic

/-! The full determinant tilt: average the projective payment in the other rows,
    then cancel the volume in the density estimate. -/

@[expose] public section
namespace PachSelection
open MeasureTheory Finset WithLp Matrix
open scoped Pointwise ENNReal
noncomputable section

variable {d n m : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)] {p : ∀ i, ι i → ℝ}
  {v : ∀ i, ι i → Fin d → ℝ} {i : Fin d} {Q : Set (ShiftSpace i)}
  {A : Set (EuclideanSpace ℝ (Fin d))} {a b E H U α h : ℝ}

/-- Young's inequality in a form avoiding real powers at zero. -/
private theorem light_young {x : ℝ} (hx : 0 ≤ x) (hU : 0 < U) (n : ℕ) :
    ((n:ℝ)+1)*U*x^n ≤ U^(n+1) + n*x^(n+1) := by
  rcases hx.eq_or_lt with he | he
  · subst x
    cases n with
    | zero => simp
    | succ n => simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero]; positivity
  have ht := one_add_mul_le_pow (a := U/x-1) (by linarith only [div_pos hU he]) (n+1)
  rw [add_sub_cancel, div_pow, le_div_iff₀ (by positivity), Nat.cast_add_one] at ht
  rw [pow_succ x] at ht ⊢
  field_simp at ht
  linarith only [ht]

/-- Lossless comparison of moments on the body, using the original product law. -/
theorem light_moment_le (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (hE : 1 ≤ E) (hU : 0 < U) {x : Fin d → ℝ}
    (hm : capMoment p v (n+1) i x ≤ E * U^(n+1)) :
    capMoment p v n i x ≤ E * U^n := by
  let P (J : ∀ i, ι i) := ∏ k, p k (J k)
  let F (J : ∀ i, ι i) := |((Matrix.of fun k => v k (J k)).updateRow i x).det|
  have ht : ((n:ℝ)+1)*U*capMoment p v n i x ≤
      (∑ J, P J)*U^(n+1) + n*capMoment p v (n+1) i x := by
    unfold capMoment
    rw [mul_sum, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun J _ => ?_
    have hP : 0 ≤ P J := prod_nonneg fun _ _ => hp _ _
    have hF : 0 ≤ F J := abs_nonneg _
    change ((n:ℝ)+1)*U*(P J * F J^n) ≤ P J*U^(n+1) + n*(P J*F J^(n+1))
    linarith only [mul_le_mul_of_nonneg_left (light_young hF hU n) hP]
  have hP : ∑ J, P J = 1 := sum_frameProduct hs
  rw [hP, one_mul] at ht
  apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+1)*U by positivity)
  have h1 := mul_le_mul_of_nonneg_right hE (pow_nonneg hU.le (n+1))
  have h2 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)
  rw [pow_succ] at ht h1 h2
  linarith only [ht,h1,h2]

theorem light_moment_homogeneous (p : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (i : Fin d) (n : ℕ) (s : ℝ) (hs : 0 < s) (x : EuclideanSpace ℝ (Fin d)) :
    capMoment p v n i (s • x).ofLp = s^n * capMoment p v n i x.ofLp := by
  unfold capMoment
  rw [mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [WithLp.ofLp_smul, det_updateRow_smul, abs_mul, abs_of_pos hs, mul_pow]
  ring

omit [∀ i, Fintype (ι i)] in
theorem light_matrix_update (v : ∀ i, ι i → Fin d → ℝ) (J : ∀ i, ι i) (i : Fin d) (j : ι i) :
    (Matrix.of fun k => v k (Function.update J i j k)) =
      (Matrix.of fun k => v k (J k)).updateRow i (v i j) := by
  ext k l
  by_cases h : k = i
  · subst k; simp
  · simp [Function.update_of_ne h,updateRow_ne h]

/-- A genuine joint probability bound, stated before division by the positive normalizer.
    The shift measure may depend on the entire chosen basis. -/
theorem weighted_light_probability (hd : 0 < d) (hm : 0 < m)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (hdet : ∀ J : ∀ i, ι i, (Matrix.of fun i => v i (J i)).det ≠ 0)
    (hU : 0 < U) (hZ : capZ p v m = U^m)
    (hE : 1 ≤ E) (hH : 0 ≤ H) (hh : 0 ≤ h)
    (hA : IsCompact A) (hc : Convex ℝ A) (hz : 0 ∈ A) (hvol : 0 < volume.real A)
    (hmom : ∀ x ∈ A, capMoment p v m i x.ofLp ≤ E * capZ p v m)
    (hQ : IsCompact Q) (hbox : ∀ z ∈ Q, lightBox i a b (lightPad i z))
    (μ : (∀ i, ι i) → Measure (ShiftSpace i))
    (hμ : ∀ J, μ J ≤ ENNReal.ofReal (H / volume.real A) • volume)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α) :
    (∑ J, capWeight p v m J * (μ J).real (lightEvent (Matrix.of fun k => v k (J k)) i
      (v i) (p i) Q ((1+h) • A) a b α)) ≤ α*d*H*E*(1+h)^(d-1+m) * U^(m-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let D := fun J : ∀ k, ι k => Matrix.of fun k => v k (J k)
  let P := fun J : ∀ k, ι k => ∏ k, p k (J k)
  let R := (1+h) • A
  let L := fun J => lightEvent (D J) i (v i) (p i) Q R a b α
  let G := fun (J : ∀ k, ι k) (x : EuclideanSpace ℝ (Fin d)) => |((D J).updateRow i x.ofLp).det|^n
  let g := fun x : EuclideanSpace ℝ (Fin d) => capMoment p v n i x.ofLp
  have hg : Continuous g := continuous_finsetSum univ fun J _ =>
    continuous_const.mul (light_det_continuous (D J) i n)
  have hhom : ∀ s : ℝ, 0 < s → ∀ x, g (s • x) = s^n * g x := light_moment_homogeneous p v i n
  have hR : IsCompact R := hA.smul _
  have hR0 : 0 ∈ R := ⟨0,hz,smul_zero _⟩
  have hbound : ((d+n : ℕ) : ℝ) * (∫ x in R, g x) ≤
      (1+h)^(d+n) * (d * (volume.real A * (E * U^n))) := by
    rw [show R = (1+h) • A from rfl, light_scaled_integral hhom A (by positivity : 0 < 1+h),
      mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact light_shell_integral hA hc hz hhom hg fun x hx => light_moment_le hp hs hE hU
      (by rw [← hZ]; exact hmom x hx)
  have hfiber (J : ∀ i, ι i) : (∑ j, p i j * (|(D (Function.update J i j)).det| ^ (n+1) *
      volume.real (L (Function.update J i j)))) ≤
        ((d+n : ℕ) : ℝ) * (α * ∫ y in R, G J y) := by
    have hn (j : ι i) : ((D J).updateRow i (v i j)).det ≠ 0 := by
      unfold D; rw [← light_matrix_update]; exact hdet _
    simp only [L,D,light_matrix_update]
    exact light_fiber_bound (D J) hn (hp i) hα ha hb hbox hQ.measurableSet hR (hc.smul _) hR0 n
  have havg : (∑ J, P J * (|(D J).det|^(n+1) * volume.real (L J))) ≤
      α * (((d+n : ℕ) : ℝ) * ∫ y in R, g y) := by
    rw [show P = (fun J : ∀ k, ι k => ∏ k, p k (J k)) from rfl,
      ← cap_resample hs i (fun J => |(D J).det|^(n+1) * volume.real (L J))]
    refine le_trans (sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hfiber J)
      (prod_nonneg fun k _ => hp k _)) ?_
    have hgi (J : ∀ k, ι k) (_ : J ∈ univ) : IntegrableOn (fun y => P J * G J y) R :=
      Integrable.const_mul ((light_det_continuous (D J) i n).continuousOn.integrableOn_compact hR) _
    change _ ≤ α * (((d+n : ℕ) : ℝ) * ∫ y in R, ∑ J, P J * G J y)
    rw [integral_finsetSum univ hgi, mul_sum, mul_sum]
    refine sum_le_sum fun J _ => ?_
    rw [integral_const_mul]; unfold P; exact le_of_eq (by ring)
  have hρ : 0 ≤ H / volume.real A := by positivity
  change (∑ J, (P J * |(D J).det|^(n+1)) * (μ J).real (L J)) ≤ _
  calc
    _ ≤ H / volume.real A * ∑ J, P J * (|(D J).det|^(n+1) * volume.real (L J)) := by
      rw [mul_sum]
      refine sum_le_sum fun J _ => ?_
      have hfin : volume (L J) ≠ ∞ := measure_ne_top_of_subset (show L J ⊆ Q from fun _ h => h.1)
        hQ.measure_lt_top.ne
      have hdens := ENNReal.toReal_mono
        (show (ENNReal.ofReal (H / volume.real A) • (volume : Measure (ShiftSpace i))) (L J) ≠ ∞ by
          rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
        (hμ J (L J))
      rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ] at hdens
      have hP : 0 ≤ P J := prod_nonneg fun _ _ => hp _ _
      exact (mul_le_mul_of_nonneg_left hdens (by positivity : 0 ≤ P J * |(D J).det|^(n+1))).trans_eq
        (by simp only [measureReal_def]; ring)
    _ ≤ H / volume.real A * (α * ((1+h)^(d+n) * (d * (volume.real A * (E * U^n))))) :=
      mul_le_mul_of_nonneg_left (havg.trans (mul_le_mul_of_nonneg_left hbound hα.le)) hρ
    _ = _ := by
      rw [show d-1+(n+1) = d+n by omega, Nat.succ_sub_one]
      field_simp

end
end PachSelection
