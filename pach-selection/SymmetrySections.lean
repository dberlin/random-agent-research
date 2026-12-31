module

public import PachCoreAverage
public import PachBrunn

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness.Symmetry
open MeasureTheory Module Set
variable {d : ℕ} {C : Set (V d)}

def slice (C : Set (V d)) (x : V d) := {z | z ∈ C ∧ z-x ∈ C}

def overlap (C : Set (V d)) (x : V d) := volume.real (slice C x) / volume.real C

lemma compact_slice (hc : IsCompact C) (x : V d) : IsCompact (slice C x) :=
  hc.inter_right (hc.isClosed.preimage (continuous_id.sub continuous_const))

lemma overlap_bounds (hc : IsCompact C) (hp : 0 < volume.real C) (x : V d) :
    0 ≤ overlap C x ∧ overlap C x ≤ 1 :=
  ⟨div_nonneg measureReal_nonneg hp.le,(div_le_one hp).mpr
    (measureReal_mono (fun _ h => h.1) hc.measure_lt_top.ne)⟩

private lemma convex_slice (hv : Convex ℝ C) (x : V d) : Convex ℝ (slice C x) := by
  intro u hu v hv' a b ha hb hab
  refine ⟨hv hu.1 hv'.1 ha hb hab,?_⟩
  have h := hv hu.2 hv'.2 ha hb hab
  rwa [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul] at h

private lemma radius_iff {s : ℝ} (hd : 0 < d) (hp : 0 < volume.real C)
    (hs : 0 ≤ s) {x : V d} (hx : 0 < volume.real (slice C x)) :
    s^d ≤ overlap C x ↔ s * sectionRadius C ≤ sectionRadius (slice C x) := by
  have hd' : 0 < finrank ℝ (V d) := by simpa [V] using hd
  have hc : ballKappa d * sectionRadius C ^ d = volume.real C := by
    simpa only [V,finrank_euclideanSpace,Fintype.card_fin] using sectionRadius_volume hd' hp
  have hl : ballKappa d * sectionRadius (slice C x) ^ d = volume.real (slice C x) := by
    simpa only [V,finrank_euclideanSpace,Fintype.card_fin] using sectionRadius_volume hd' hx
  rw [overlap,le_div_iff₀ hp,← hc,← hl,← mul_assoc,mul_comm (s^d),mul_assoc,← mul_pow,
    mul_le_mul_iff_right₀ (ballKappa_pos hd)]
  exact pow_le_pow_iff_left₀ (mul_nonneg hs (sectionRadius_pos C).le)
    (sectionRadius_pos _).le hd.ne'

/-- Move a translated intersection toward the origin. Brunn–Minkowski
    applies to the positive-volume intersections, not just the parent. -/
theorem contract (hd : 0 < d) (hc : IsCompact C) (hv : Convex ℝ C) (hp : 0 < volume.real C)
    {s t a : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : a*s+(1-a) = t) {x : V d} (hx : s^d ≤ overlap C x) :
    t^d ≤ overlap C (a • x) := by
  have hvol : 0 < volume.real (slice C x) :=
    (mul_pos (pow_pos hs _) hp).trans_le ((le_div_iff₀ hp).mp hx)
  have h₁ := (radius_iff hd hp hs.le hvol).mp hx
  have hd' : 0 < finrank ℝ (V d) := by simpa [V] using hd
  have hb := sub_nonneg.mpr ha'
  have hsum : a + (1-a) = 1 := by ring
  obtain ⟨hpos,h₂⟩ := sectionRadius_concave hd' (compact_slice hc x) hc (convex_slice hv x) hv
    hvol hp (compact_slice hc (a • x)) ha hb hsum (by
      intro z hz w hw
      refine ⟨hv hz.1 hw ha hb hsum,?_⟩
      rw [add_sub_right_comm,← smul_sub]
      exact hv hz.2 hw ha hb hsum)
  apply (radius_iff hd hp ht hpos).mpr
  rw [← he,add_mul,mul_assoc]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) le_rfl).trans h₂

end PachSelection.OrthantWitness.Symmetry
