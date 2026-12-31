module

public import PachTetraShrink

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Finset Real Orthant Filter Topology
variable {r : ℝ} {u : Frame}

/-- Correlation is the reverse of the budget order. The last correlation
with a feasible zero is therefore the first zero in the paper's notation. -/
def zeros (r : ℝ) := {z : ℝ × Frame | (z.1 ∈ Set.Icc r 1 ∧ IsUnitFrame z.2) ∧
  chance univ z.2 = 0 ∧ ∀ i, perimeter z.2 i ≤ 3*arccos z.1}

lemma compact_zeros (r : ℝ) : IsCompact (zeros r) := by
  let K := Set.Icc r 1 ×ˢ {v : Frame | IsUnitFrame v}
  have hc : IsCompact K := isCompact_Icc.prod compact_frames
  have hf : ContinuousOn (fun z : ℝ × Frame => chance univ z.2) K := by
    intro z hz
    exact ((chance_continuous univ (IsUnitFrame.nonzero hz.2)).comp continuous_snd.continuousAt).continuousWithinAt
  have h₁ : IsClosed {z ∈ K | chance univ z.2 = 0} := hc.isClosed.isClosed_eq hf continuousOn_const
  have h₂ : IsClosed {z : ℝ × Frame | ∀ i, perimeter z.2 i ≤ 3*arccos z.1} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le ((perimeter_continuous i).comp continuous_snd)
      (continuous_const.mul (continuous_arccos.comp continuous_fst))
  have he : zeros r = {z ∈ K | chance univ z.2 = 0} ∩
      {z : ℝ × Frame | ∀ i, perimeter z.2 i ≤ 3*arccos z.1} := by
    ext z
    exact and_assoc.symm
  refine hc.of_isClosed_subset ?_ (fun z hz => hz.1)
  rw [he]
  exact h₁.inter h₂

lemma tighter_budget (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1) (hu : u ∈ admissible (arccos r))
    (hz : chance univ u = 0) :
    ∃ r' ∈ Set.Ioo r 1, ∃ v ∈ admissible (arccos r'), chance univ v < regularVolume r' := by
  have hp := regularVolume_pos hr
  have ht := chance_mix hu.1 common univ
  rw [hz] at ht
  obtain ⟨s,hs,hv⟩ := (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioc (0:ℝ) 1 ∧
      chance univ (mix u common s) < regularVolume r from
    Filter.Eventually.and (Ioc_mem_nhdsGT zero_lt_one)
      ((ht.eventually (Iio_mem_nhds hp)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v,he⟩ := square_rows (mix u common s)
  have hvu : IsUnitFrame v := by
    intro i; rw [he]; exact mix_unit hu.1 common_unit (Set.Ioc_subset_Icc_self hs) i
  have hv' : chance univ v < regularVolume r := (chance_congr univ he).trans_lt hv
  have hc : ContinuousAt regularVolume r := regularVolume_continuous.continuousAt
    (Icc_mem_nhds hr.1 hr.2)
  have ha : ∀ᶠ r' in 𝓝 r, ∀ i, perimeter v i ≤ 3*arccos r' := by
    refine eventually_all.mpr fun i => ?_
    have hi : perimeter v i < 3*arccos r := by
      simpa only [perimeter,edge,he] using perimeter_shrink hu (arccos_pos.mpr hr.2) hs i
    exact ((continuous_const.mul continuous_arccos).continuousAt.eventually (Ioi_mem_nhds hi)).mono
      (fun _ h => le_of_lt h)
  have hb : ∀ᶠ r' in 𝓝[>] r, r' ∈ Set.Ioo r 1 ∧
      (∀ i, perimeter v i ≤ 3*arccos r') ∧ chance univ v < regularVolume r' := by
    filter_upwards [Ioo_mem_nhdsGT hr.2,ha.filter_mono nhdsWithin_le_nhds,
      (hc.eventually (Ioi_mem_nhds hv')).filter_mono nhdsWithin_le_nhds] with r' hr' h₁ h₂
    exact ⟨hr',h₁,h₂⟩
  obtain ⟨r',hr',h₁,h₂⟩ := hb.exists
  exact ⟨r',hr',v,⟨hvu,h₁⟩,h₂⟩

/-- First-zero exclusion without assuming continuity of the minimum
function. At a first zero, a tiny mixture beats the regular comparison at
a strictly tighter budget. Its minimizer would have to be another zero. -/
theorem feasible_positive (hP : Plackett Index) (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1)
    (hu : u ∈ admissible (arccos r)) : 0 < chance univ u := by
  by_contra! h
  have hz : chance univ u = 0 := le_antisymm h (chance_nonneg _ _)
  have hn : (zeros r).Nonempty := ⟨(r,u),⟨⟨le_refl _,hr.2.le⟩,hu.1⟩,hz,hu.2⟩
  obtain ⟨⟨s,v⟩,⟨⟨hs,hv⟩,hvz,hp⟩,hmax⟩ := (compact_zeros r).exists_isMaxOn hn continuous_fst.continuousOn
  change r ≤ s ∧ s ≤ 1 at hs
  have ha : v ∈ admissible (arccos s) := ⟨hv,hp⟩
  have hs' : s < 1 := hs.2.lt_of_ne (by
    intro e; rw [e,arccos_one] at ha
    have he := zero_budget ha
    change chance univ v = 0 at hvz
    linarith only [he,hvz])
  obtain ⟨s',hs'',w,hw,hl⟩ := tighter_budget ⟨hr.1.trans_le hs.1,hs'⟩ ha hvz
  obtain ⟨v',hm⟩ := minimizer _ ⟨w,hw⟩
  have hpos : 0 < chance univ v' := by
    refine (chance_nonneg _ _).lt_of_ne ?_
    intro he
    have hmem : (s',v') ∈ zeros r :=
      ⟨⟨⟨hs.1.trans hs''.1.le,hs''.2.le⟩,hm.1.1⟩,he.symm,hm.1.2⟩
    exact hs''.1.not_ge (hmax hmem)
  have hs''' : s' ∈ Set.Ioo (-(1:ℝ)/3) 1 := ⟨(hr.1.trans_le hs.1).trans hs''.1,hs''.2⟩
  exact hl.not_ge ((positive_minimum hP hs''' hm hpos).symm.trans_le (hm.2 w hw))

end PachSelection.Spherical.Tetra
