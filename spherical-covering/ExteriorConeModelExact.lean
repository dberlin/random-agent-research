module

public import ExteriorConeModel
public import ExteriorConeStability

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Model
open Real Set

variable {s : Strip} {n : ℕ} {K T x : ℝ} {v : Model}

lemma close_of_residual (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ axis n K T)
    (hr : Hermite.Residual (degree s) n K T (axis n K T) x v.p v.q v.y)
    (hg : (hermite (axis n K T) x (angularG₀ n) - v.g).norm ≤ 1/10^14) :
    Close s (exactRows n K T (axis n K T) x) v := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hb : x ∈ SignedTangent.band n := by
    have h : 3.25 < √(n:ℝ) := (lt_sqrt (by norm_num)).mpr (by linarith [hs.1])
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd := hr.defects hn (axis_band hs hT).2 hb hne
  have h := hd.stable (Hermite.domain_of_covers hs hT hx)
  exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2.1, fun i hi => (h i hi).2.2,
    hd.seedP, hd.seedQ, hg⟩

lemma exact_check (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hne : x ≠ axis n K T) :
    let a := axis n K T
    let u := exactRows n K T a x
    Budget.Check s n K T x ↔ Feasible s (u.price s n K T a x - u.loss s n K T a x)
      (u.weight s n K a x) |u.velocity K a x| (|u.aux s n K a x| + u.charge s K a x) := by
  have h : √K*x*(√K*angularN n x) = K*x*angularN n x := by
    rw [mul_mul_mul_comm, mul_self_sqrt (zero_le_one.trans hs.2.1.le), mul_assoc]
  simp only [Budget.Check, Budget.price_hermite hs hT hne, Budget.aux_hermite s hne,
    Budget.loss_hermite, Budget.charge_hermite, price, loss, weight, velocity, aux, charge,
    exactRows, P_zero, Q_one, Hermite.value_hermite, simpleWeight, middleWeightLeft, h]

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Model
