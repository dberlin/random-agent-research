module

public import ExteriorConeBank
public import ExteriorConeScalarLift

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z.Bank
open Real Set Cone Finset

variable {s w : ℕ} {u : ℂ} {τ T r a x : ℝ} {d : Bank}

private lemma small (hu : ‖u‖ = 1) (ha : a ∈ Icc (-2.25:ℝ) 3.25)
    (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ a) (hT : T ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (m : ℕ) {p : ℕ → Laurent s w} {f : ℕ → ℝ → ℝ} (hp : ∀ j, Rep u (p j) (f j))
    (hc : total (fun j => cost (p j)) (m+1) ≤ 1/10^14) :
    (hermite a x (fun z => homogeneous m T r (fun j => f j z))).norm ≤ 1/10^14 := by
  refine (norm_hermite_homogeneous_le hne hT.1 hT.2 hr.1 hr.2 m f
    (fun j _ => (hp j).differentiable a)).trans ?_
  refine (sum_le_sum fun j _ => (hp j).bound hu ha hx hne).trans ?_
  rw [total_eq] at hc
  have h := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at h
  exact h

namespace Decodes

def base (v : Decodes d s w u) (τ : ℝ) := pPlaneCoeff τ v.M v.Q v.Y

def plain (v : Decodes d s w u) (τ T r : ℝ) (m : ℕ) (z : ℝ) :=
  homogeneous m T r (fun j => v.base τ m j z)

def kept (v : Decodes d s w u) (T r : ℝ) (m : ℕ) (z : ℝ) :=
  homogeneous (m-1) T r (fun j => v.Q m j z)

def tilted (v : Decodes d s w u) (T r : ℝ) (m : ℕ) (z : ℝ) :=
  homogeneous (m-1) T r (fun j => v.Y m j z)

variable (v : Decodes d s w u)

lemma plain_zero (τ T r : ℝ) : v.plain τ T r 0 = v.M := by
  funext z
  simp [plain,homogeneous,base,pPlaneCoeff]

lemma kept_one (T r : ℝ) : v.kept T r 1 = v.Q 1 0 := by
  funext z
  simp [kept,homogeneous]

lemma plain_succ (τ T r : ℝ) (k : ℕ) (z : ℝ) :
    v.plain τ T r (k+1) z = T*v.kept T r (k+1) z + (2.45*τ*r)*v.tilted T r (k+1) z := by
  let q := fun j => v.Q (k+1) j z
  let y := fun j => v.Y (k+1) j z
  change homogeneous (k+1) T r (padT k q + (2.45*τ) • padR y) = _
  rw [homogeneous_add,homogeneous_scale,homogeneous_padT,homogeneous_padR]
  simp only [q,y,kept,tilted,Nat.add_sub_cancel]
  ring

variable (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2*((82*τ-1:ℝ):ℂ))
include hu he

lemma base_rep (i j : ℕ) : Rep u (d.p s w i j) (v.base τ i j) :=
  pPlane_rep hu he v.mass v.q v.y i j

lemma smooth (T r : ℝ) (m : ℕ) : Differentiable ℝ (v.plain τ T r m) ∧
    Differentiable ℝ (v.kept T r m) ∧ Differentiable ℝ (v.tilted T r m) := by
  have aux (k : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ j, Differentiable ℝ (f j)) :
      Differentiable ℝ (fun z => homogeneous k T r (fun j => f j z)) := by
    unfold homogeneous
    exact Differentiable.fun_sum fun j _ => (hf j).const_mul _
  exact ⟨aux m (v.base τ m) (fun j => (v.base_rep hu he m j).differentiable),
    aux (m-1) (v.Q m) (fun j => (v.q m j).differentiable),
    aux (m-1) (v.Y m) (fun j => (v.y m j).differentiable)⟩

variable (ha : a ∈ Icc (-2.25:ℝ) 3.25) (hx : x ∈ Icc (-2.25:ℝ) 3.25)
    (hne : x ≠ a) (hT : T ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
include ha hx hne hT hr

lemma y_bound {k : ℕ} (hc : d.yCheck s w k = true) :
    (hermite a x (scalarYRow τ (2.45*τ*r) T (v.plain τ T r) (v.kept T r) (v.tilted T r) k)).norm ≤
      1/10^14 := by
  rw [yCheck,decide_eq_true_eq] at hc
  have h := small hu ha hx hne hT hr k
    (yPlane_rep hu he (v.base_rep hu he) v.q v.y k) hc
  simp only [homogeneous_yRowCoeff] at h
  exact h

lemma q_bound {m : ℕ} (hc : d.qCheck s w m = true) :
    (hermite a x (scalarQRow τ (2.45*τ*r) T (v.plain τ T r) (v.kept T r) m)).norm ≤ 1/10^14 := by
  rw [qCheck,decide_eq_true_eq] at hc
  have h := small hu ha hx hne hT hr (m+1)
    (qPlane_rep hu he (v.base_rep hu he) v.q m) hc
  simp only [homogeneous_qRowCoeff] at h
  exact h

end Decodes
end SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z.Bank
