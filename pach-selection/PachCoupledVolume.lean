module

public import PachDeletedInradius
public import PachSphereSector

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open MeasureTheory Finset Metric WithLp OrthantWitness
open scoped Pointwise
variable {d : ℕ} {ι : Type*} [Fintype ι] {y : ι → Fin d → ℝ} {p : ι → ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Conditional spherical laws given a row index. Reflection of a row
is immaterial for the symmetric hull and its directional second moment. -/
structure Coupling (p : ι → ℝ) (y : ι → Fin d → ℝ) (M ξ : ℝ) where
  law : ι → Measure (Sphere d)
  prob : ∀ i, IsProbabilityMeasure (law i)
  close : ∀ i, ∀ᵐ x ∂law i,
    dist x.val (toLp 2 (y i)) ≤ ξ ∨ dist x.val (-(toLp 2 (y i))) ≤ ξ
  density : ∀ A : Set (Sphere d), MeasurableSet A →
    (∑ i, p i * (law i).real A) ≤ M * sphericalMass A

lemma dilate {K : Set E} (hc : Convex ℝ K) {r t : ℝ} (ht : 0 < t)
    (hr : closedBall (0:E) r ⊆ K) {x z : E} (hz : z ∈ K) (hx : dist x z ≤ t*r) :
    x ∈ (1+t) • K := by
  have hw : t⁻¹ • (x-z) ∈ K := by
    apply hr
    rwa [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
      inv_mul_le_iff₀ ht,← dist_eq_norm]
  have h : (1+t)⁻¹ + t/(1+t) = 1 := by field_simp
  refine ⟨_,hc hz hw (by positivity) (by positivity) h,?_⟩
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ (by positivity : 1+t ≠ 0),
    mul_div_cancel₀ _ (by positivity : 1+t ≠ 0),one_smul,smul_inv_smul₀ ht.ne']
  abel

lemma sector_inside {K : Set E} (hc : Convex ℝ K) (hz : (0:E) ∈ K) :
    sector {x : Sphere d | x.val ∈ K} ⊆ K := by
  rintro _ ⟨t,ht,_,⟨x,hx,rfl⟩,rfl⟩
  simpa only [smul_zero,add_zero] using hc (show x.val ∈ K from hx) hz ht.1.le
    (sub_nonneg.mpr ht.2.le) (show t + (1-t) = 1 by ring)

/-- The exact deterministic transfer: the mass of the rows that survive
a deletion forces a lower bound on the volume of their signed convex hull. -/
theorem coupled_volume (hd : 0 < d) (hp : ∀ i, 0 ≤ p i) {M r t : ℝ}
    (hM : 0 ≤ M) (ht : 0 < t) (c : Coupling p y M (t*r)) {s : Finset ι}
    (hr : closedBall (0:E) r ⊆ capHull y s) :
    (∑ i ∈ s, p i) * ballKappa d ≤ M * (1+t)^d * volume.real (capHull y s) := by
  let K := (1+t) • capHull y s
  let A := {x : Sphere d | x.val ∈ K}
  have hc : Convex ℝ (capHull y s) := convex_convexHull ℝ _
  have hK : IsCompact K := (capHull_compact y s).smul _
  have hA : MeasurableSet A := (hK.isClosed.preimage continuous_subtype_val).measurableSet
  have hprob (i : ι) (hi : i ∈ s) : (c.law i).real A = 1 := by
    let : IsProbabilityMeasure (c.law i) := c.prob i
    have h₁ : toLp 2 (y i) ∈ capHull y s := mem_capHull hi
    have h₂ : -(toLp 2 (y i)) ∈ capHull y s := by
      rw [← capHull_symmetric]
      exact Set.mem_neg.mpr (by rwa [neg_neg])
    have ha : A ∈ ae (c.law i) := by
      filter_upwards [c.close i] with x hx
      exact hx.elim (dilate hc ht hr h₁) (dilate hc ht hr h₂)
    rw [Measure.real,(mem_ae_iff_prob_eq_one hA).mp ha,ENNReal.toReal_one]
  have hm : ∑ i ∈ s, p i ≤ M * sphericalMass A := by
    refine le_trans ?_ (c.density A hA)
    calc
      _ = ∑ i ∈ s, p i * (c.law i).real A := sum_congr rfl fun i hi => by rw [hprob i hi,mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => mul_nonneg (hp i) measureReal_nonneg)
  have hz : (0:E) ∈ K := ⟨0,capHull_zero y s,smul_zero _⟩
  have hvol : volume.real (sector A) ≤ volume.real K :=
    measureReal_mono (sector_inside (hc.smul _) hz) hK.measure_lt_top.ne
  have he : volume.real K = (1+t)^d * volume.real (capHull y s) := by
    unfold K
    rw [Measure.real,Measure.addHaar_smul_of_nonneg volume (by positivity),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    simp [Measure.real]
  refine (mul_le_mul_of_nonneg_right hm (ballKappa_pos hd).le).trans ?_
  rw [mul_assoc,mul_comm (sphericalMass A),← sector_mass hd hA,mul_assoc M,← he]
  exact mul_le_mul_of_nonneg_left hvol hM

/-- In the explicit cap example the volume loss can be taken constant:
even after deletion the hull occupies at least `1/(12 exp 1)` of the ball. -/
theorem cap_volume [DecidableEq ι] (hd : 5 ≤ d) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hy : ∀ i, ‖toLp 2 (y i)‖ ≤ 1)
    (hm : SecondMoment p y (1/(3*d))) (c : Coupling p y 6 (1/(d:ℝ)^2))
    {s : Finset ι} (hdel : ∑ i ∈ sᶜ, p i ≤ 2/(d:ℝ)^3) :
    ballKappa d / (12 * Real.exp 1) ≤ volume.real (capHull y s) := by
  have h₅ : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0:ℝ) < d := by linarith
  have hsmall : (1/(d:ℝ))^2 + ∑ i ∈ sᶜ, p i < 1/(3*d) := by
    refine (add_le_add le_rfl hdel).trans_lt ?_
    field_simp
    nlinarith only [h₅,sq_nonneg ((d:ℝ)-5)]
  have hb := deleted_inradius hp hs hy hm hsmall
  have ht : 0 < 1/(d:ℝ) := by positivity
  rw [show 1/(d:ℝ)^2 = (1/d)*(1/d) by ring] at c
  have h := coupled_volume (by omega : 0 < d) hp (by norm_num : (0:ℝ) ≤ 6) ht c hb
  have hmass : 1/2 ≤ ∑ i ∈ s, p i := by
    have h₂ : ∑ i ∈ sᶜ, p i ≤ 1/2 := by
      refine hdel.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact (show (2:ℝ)*2 ≤ 1*5^3 by norm_num).trans (by gcongr)
    rw [← sum_add_sum_compl s] at hs
    linarith only [hs,h₂]
  have hpow : (1+1/(d:ℝ))^d ≤ Real.exp 1 := by
    have hh := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1/(d:ℝ))) d
    rwa [add_comm,← Real.exp_nat_mul,mul_div_cancel₀ _ hpos.ne'] at hh
  have h₁ := (mul_le_mul_of_nonneg_right hmass (ballKappa_pos (by omega : 0 < d)).le).trans h
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 6)) measureReal_nonneg)
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₂]

end PachSelection.LiftBound
