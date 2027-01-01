module

public import FaceCutGnomonic

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Localization
open Set Real MeasureTheory Needle

/-- Uniform angular-needle statement after absorbing the projection scale
in `u`. The unnormalized density and projection are general linear forms
in cosine and sine. There is no endpoint sign condition on the projection. -/
def AngularNeedles : Prop :=
  ∀ l r A B a b u : ℝ, l < r → r-l < π → 0 ≤ u →
    (∀ θ ∈ Icc l r, 0 ≤ trig A B θ) →
    (∫ θ in l..r, trig A B θ*trig a b θ) = 0 →
    (∫ θ in l..r, trig A B θ*(4/9-(1/2+skew (u*trig a b θ)))) ≤ 0

lemma along_substitution {p q : Plane} (C : Chart p q) {L : Plane →L[ℝ] ℝ} {c a b A B α β : ℝ}
    (hd : ∀ t, density a b t*weight (line p q t) = trig A B (C.turn t)*C.speed t)
    (hx : ∀ t, coordinate L c (line p q t) = trig α β (C.turn t)) (g : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, along p q a b (fun z => weight z*g (coordinate L c z)) t) =
      ∫ θ in C.turn 0..C.turn 1, trig A B θ*g (trig α β θ) := by
  rw [← C.transported (fun θ => trig A B θ*g (trig α β θ))]
  apply intervalIntegral.integral_congr
  intro t _
  rw [along,← mul_assoc,hd,hx]; ring

lemma segment_loss (law : AngularNeedles) {L : Plane →L[ℝ] ℝ} {c u : ℝ} (hu : 0 ≤ u)
    {p q : Plane} (hne : p ≠ q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : (∫ t in (0:ℝ)..1, along p q a b (moment L c) t) = 0) :
    (∫ t in (0:ℝ)..1, along p q a b (loss L c u) t) ≤ 0 := by
  obtain ⟨C⟩ := has_chart hne
  obtain ⟨A,B,hd⟩ := C.density_trig a b
  obtain ⟨α,β,hx⟩ := C.coord_trig L c
  have h₁ : C.turn 1-C.turn 0 < π := by
    unfold Chart.turn
    linarith only [Real.arctan_lt_pi_div_two (C.z 1),Real.neg_pi_div_two_lt_arctan (C.z 0)]
  have h₂ (θ : ℝ) (hθ : θ ∈ Icc (C.turn 0) (C.turn 1)) : 0 ≤ trig A B θ := by
    obtain ⟨t,ht,rfl⟩ := C.turn_surj hθ
    apply nonneg_of_mul_nonneg_left _ (C.speed_pos t)
    rw [← hd]
    exact mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb))
      (weight_pos _).le
  have h₃ := (along_substitution C hd hx (fun x => x)).symm.trans hm
  exact (along_substitution C hd hx (fun x => 4/9-(1/2+skew (u*x)))).trans_le
    (law _ _ _ _ _ _ _ C.turn_lt h₁ hu h₂ h₃)

/-- The planar compact convex gnomonic comparison. This applies to the
whole cone section, without imposing extra symmetry or nondegeneracy. -/
theorem gnomonic_loss (fg : FradeliziGuedon) (bm : PlanarBrunn) (law : AngularNeedles)
    {K : Set Plane} (hk : IsCompact K) (hv : Convex ℝ K) (hp : 0 < volume.real K)
    (L : Plane →L[ℝ] ℝ) (c : ℝ) {u : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ ∫ z in K, moment L c z) :
    (∫ z in K, loss L c u z) ≤ 0 :=
  localize fg bm hk hv hp (moment_cont L c).continuousOn (loss_cont L c u).continuousOn hm
    (fun z _ => atom hu z) (fun _ _ _ _ hne _ _ ha hb _ => segment_loss law hu hne ha hb)

end PachSelection.Orthant.Localization
