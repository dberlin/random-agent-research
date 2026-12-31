module

public import SymmetrySections
public import SymmetryCone

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness.Symmetry
open MeasureTheory Set
open scoped Pointwise
variable {d : ℕ} {C : Set (V d)}

private lemma finite_level (hc : IsCompact C) (hp : 0 < volume.real C) {s : ℝ} (hs : 0 < s) :
    volume (level d (overlap C) s) ≠ ⊤ := by
  have hd := (hc.prod hc).image (show Continuous (fun p : V d × V d => p.1 - p.2) from
    continuous_fst.sub continuous_snd)
  refine measure_ne_top_of_subset ?_ hd.measure_lt_top.ne
  intro x hx
  have h : 0 < volume.real (slice C x) :=
    (mul_pos (pow_pos hs _) hp).trans_le ((le_div_iff₀ hp).mp hx)
  obtain ⟨z,hz⟩ := Set.nonempty_iff_ne_empty.mpr (show slice C x ≠ ∅ from fun e => by simp [e] at h)
  exact ⟨(z,z-x),⟨hz.1,hz.2⟩,sub_sub_cancel z x⟩

theorem ratio_mono (hd : 0 < d) (hc : IsCompact C) (hv : Convex ℝ C) (hp : 0 < volume.real C) :
    MonotoneOn (ratio d (overlap C)) (Ioo 0 1) := by
  intro s hs t ht hst
  let a := (1-t)/(1-s)
  have h₁ := sub_pos.mpr hs.2
  have h₂ := sub_pos.mpr ht.2
  have ha : 0 < a := div_pos h₂ h₁
  have ha' : a ≤ 1 := (div_le_one h₁).mpr (sub_le_sub_left hst _)
  have he : a*s+(1-a) = t := by unfold a; field_simp; ring
  have hsub : a • level d (overlap C) s ⊆ level d (overlap C) t := by
    rintro _ ⟨x,hx,rfl⟩
    exact contract hd hc hv hp hs.1 ht.1.le ha.le ha' he hx
  have h := measureReal_mono hsub (finite_level hc hp ht.1)
  have heq : volume.real (a • level d (overlap C) s) = a^d * profile d (overlap C) s := by
    rw [Measure.real,Measure.addHaar_smul_of_nonneg volume ha.le,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [profile,Measure.real,V]
  rw [heq] at h
  change a^d * profile d (overlap C) s ≤ profile d (overlap C) t at h
  rw [ratio,ratio,le_div_iff₀ (pow_pos h₂ _)]
  refine le_trans (le_of_eq ?_) h
  rw [show a = (1-t)/(1-s) from rfl,div_pow]
  ring

end PachSelection.OrthantWitness.Symmetry
