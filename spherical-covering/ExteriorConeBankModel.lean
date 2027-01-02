module

public import ExteriorConeBankRows

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z.Bank
open Cone Real Set

variable {s w n : ℕ} {u : ℂ} {d : Bank} {b : Strip} {K T x : ℝ}

namespace Decodes

def model (v : Decodes d s w u) (n : ℕ) (K T x : ℝ) :=
  let r := √K/2.45
  Model.ofFunctions (axis n K T) x (v.plain (1/n) T r) (v.kept T r) (v.tilted T r) v.G

structure Seeds (v : Decodes d s w u) (n : ℕ) (a x : ℝ) : Prop where
  M : (Horner.M n a x - hermite a x v.M).norm ≤ 0.99/10^14
  N : (Horner.N n a x - hermite a x (v.Q 1 0)).norm ≤ 0.99/10^14
  G : (Horner.G n a x - hermite a x v.G).norm ≤ 0.99/10^14

theorem valid (v : Decodes d s w u) (hc : d.Checked s w) (hu : ‖u‖ = 1)
    (he : u + u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ)) (hs : b.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ axis n K T)
    (hseed : v.Seeds n (axis n K T) x)
    (hsafe : (v.model n K T x).Safe b n K T (axis n K T) x) :
    (v.model n K T x).Valid b n K T (axis n K T) x := by
  let r := √K/2.45
  have hr : r ∈ Icc (0:ℝ) 1 := by
    unfold r
    refine ⟨by positivity,(div_le_one (by norm_num : (0:ℝ) < 2.45)).mpr ?_⟩
    exact sqrt_le_iff.mpr ⟨by norm_num,hs.2.2.2.trans (by cases b <;> norm_num [Strip.b])⟩
  have harg : 2.45*(1/(n:ℝ))*r = √K/n := by unfold r; ring
  have ha : axis n K T ∈ Icc (-2.25:ℝ) 3.25 :=
    ⟨(by norm_num : (-2.25:ℝ) ≤ 0).trans (axis_band hs hT).1,
      (le_abs_self _).trans (Hermite.domain_of_covers hs hT hx).center⟩
  have h := v.smooth hu he T r
  apply Model.valid_of_finite hs hT hx hne
  refine Model.finiteTest_of_functions hne (fun k => (h k).1 _) (fun k => (h k).2.1 _)
    (fun k => (h k).2.2 _) ?_ ?_ hseed.G ?_ ?_ ?_ hsafe
  · rw [plain_zero]; exact hseed.M
  · rw [kept_one]; exact hseed.N
  · intro k _ z
    rw [plain_succ,harg]
  · intro k hk
    have hrow := v.y_bound hu he ha hx hne hT hr (hc.rowY k (hk.trans (degree_le b)))
    rwa [harg] at hrow
  · intro m hm
    have hrow := v.q_bound hu he ha hx hne hT hr (hc.rowQ m (hm.trans_le (degree_le b)))
    rwa [harg] at hrow

end Decodes
end SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z.Bank
