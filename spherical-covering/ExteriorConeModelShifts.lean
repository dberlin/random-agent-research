module

public import ExteriorConeModel
public import ExteriorConeStability

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Model.Close
open Real

variable {E F : ℝ}

private lemma addErr {r r' s s' : ℝ} (hr : |r-r'| ≤ E) (hs : |s-s'| ≤ F) :
    |r+s-(r'+s')| ≤ E+F := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hr hs)

private lemma subErr {r r' s s' : ℝ} (hr : |r-r'| ≤ E) (hs : |s-s'| ≤ F) :
    |r-s-(r'-s')| ≤ E+F := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hr hs)

private lemma scaleErr {c r r' : ℝ} (hc : |c| ≤ F) (hr : |r-r'| ≤ E) :
    |c*r-c*r'| ≤ F*E := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul hc hr (abs_nonneg _) ((abs_nonneg c).trans hc)

private lemma absErr {r r' : ℝ} (hr : |r-r'| ≤ E) : abs (|r| - |r'|) ≤ E :=
  (abs_abs_sub_abs_le _ _).trans hr

/-- Evaluate each seed error directly, without dividing by the separation. -/
private lemma seedErr {a x : ℝ} {p q : Hermite} (hd : |x-a| ≤ 6.5) (hp : (p-q).norm ≤ E) :
    |p.d-q.d| ≤ 16*E ∧ |p.first a x-q.first a x| ≤ 108*E ∧
      |p.value a x-q.value a x| ≤ 703*E := by
  obtain ⟨hv,hb,hd'⟩ := Hermite.norm_le_iff.mp hp
  change |p.v-q.v| ≤ E at hv
  change |p.b-q.b| ≤ 4*E at hb
  change |p.d-q.d| ≤ 16*E at hd'
  have hf : |p.first a x-q.first a x| ≤ 108*E :=
    (addErr hb (scaleErr hd hd')).trans_eq (by ring)
  exact ⟨hd', hf, (addErr hv (scaleErr hd hf)).trans_eq (by ring)⟩

/-- The negative branch of the weight reuses the velocity. Keep its full
seed accuracy until after multiplying by both radial factors. -/
theorem shifts {s : Strip} {n : ℕ} {K T a x : ℝ} {u v : Model}
    (h : Close s u v) (hs : s.Covers n K) (hT : T ∈ Set.Icc (0:ℝ) 1)
    (ha : |a| ≤ 3.25) (hx : |x| ≤ 3.25) :
    |u.loss s n K T a x - v.loss s n K T a x| ≤ 0.0001 ∧
    |u.charge s K a x - v.charge s K a x| ≤ 0.0001 ∧
    |u.velocity K a x - v.velocity K a x| ≤ 0.0001 ∧
    |u.weight s n K a x - v.weight s n K a x| ≤ 0.0001 := by
  have hd : |x-a| ≤ 6.5 := (abs_sub _ _).trans ((add_le_add hx ha).trans (by norm_num))
  obtain ⟨hmd,hmf,hmv⟩ := seedErr hd h.m
  obtain ⟨hnd,hnf,hnv⟩ := seedErr hd h.n
  obtain ⟨hyd,hyf,_⟩ := seedErr hd (h.y 0 (Nat.zero_le _))
  have hr : |√K| ≤ 3 := by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_iff.mpr ⟨by norm_num, hs.2.2.2.trans (by cases s <;> norm_num [Strip.b])⟩
  have hc : |(Left.dcShift s:ℝ)| ≤ 1 := by cases s <;> norm_num [Left.dcShift]
  have hv : |u.velocity K a x - v.velocity K a x| ≤ 3*(703*(1/10^14)) := scaleErr hr hnv
  refine ⟨?_, ?_, hv.trans (by norm_num), ?_⟩
  · have ht : |T| ≤ 1 := by rw [abs_of_nonneg hT.1]; exact hT.2
    have htr : |(1-1/(n:ℝ))*√K| ≤ 3 := by
      have hn : 1/(n:ℝ) ≤ 1 :=
        (one_div_le_one_div_of_le (by norm_num) hs.1).trans (by norm_num)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hn)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (by positivity))).trans hr
    have hh : |(Left.dhShift s:ℝ)| ≤ 1 := by cases s <;> norm_num [Left.dhShift]
    have hc' : |(Left.dcShift s:ℝ)+0.00001| ≤ 1 := by cases s <;> norm_num [Left.dcShift]
    have hw := subErr (scaleErr ht hnd) (scaleErr htr hyd)
    exact (addErr (addErr (scaleErr hh (absErr hw))
      (scaleErr (by norm_num : |(0.00001:ℝ)| ≤ 1) hmd))
      (scaleErr hc' (absErr (scaleErr hr hnf)))).trans (by norm_num)
  · have hθ : |s.b.theta| ≤ 1 := by cases s <;> norm_num [Strip.b]
    exact (addErr (scaleErr (by norm_num : |(0.005:ℝ)| ≤ 1) (absErr hmf))
      (scaleErr hc (absErr (scaleErr hr (addErr hyf (scaleErr hθ hnv)))))).trans (by norm_num)
  · unfold weight
    dsimp only
    split
    · exact hmv.trans (by norm_num)
    have hap : |s.b.ap| ≤ 8 := by cases s <;> norm_num [Strip.b]
    have hβ : |s.b.beta| ≤ 1 := by cases s <;> norm_num [Strip.b]
    have hrx : |√K*x| ≤ 3*3.25 := by
      rw [abs_mul]
      exact mul_le_mul hr hx (abs_nonneg _) (by norm_num)
    let c := (K-1)/(1-1/(n:ℝ))
    have he := scaleErr hr (subErr (by simp : |c-c| ≤ 0) (scaleErr hrx hv))
    have hg := scaleErr (L_le_two hs) (seedErr hd h.g).2.2
    have hm := scaleErr (by norm_num : |(1.01:ℝ)| ≤ 2) hmv
    exact (addErr hmv (scaleErr hap (addErr (subErr hg hm) (scaleErr hβ he)))).trans
      (by norm_num)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Model.Close
