module

public import ChartEarlySignedMesh
public import ChartEarlySignedScalar
public import ChartEarlySignedFits

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.DirectRows
open ChartGaussian ChartGaussian.Direct.Rect Set
noncomputable section

variable {r u ε ρ : ℝ}

lemma cells (h : Raised.Trunk19) (hK : 2401/400 ≤ capParameter 41 r)
    (hu : u ∈ Icc (capParameter 41 r) 6.057) {w : Strip} (hw : w.valid = true)
    (hp : ∀ b ∈ bands, pass b w = true) (hx : (w.x:ℝ) ≤ ρ) (hy : ρ ≤ w.y)
    (he : ε ∈ Ioc (0:ℝ) (w.R:ℝ)) : Direct.Cells 41 u r ε ρ (√(ρ^2/39)) := by
  refine ⟨ε,le_rfl,?_⟩
  dsimp only
  intro j D P _ hf hP
  have hD : (↑(0:ℚ):ℝ) ≤ D := le_trans (by norm_num) hf.2.2.1
  have hD' : D ≤ 2 := by linarith only [hf.1,hf.2.1]
  obtain ⟨b,hm,hb,hl,hd⟩ := Band.contains coverD hD hD'
  have hcap : ε ≤ b.cap := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hc,hb'⟩ := of_decide_eq_true hb
    rcases hb' with h|⟨ht,hs⟩
    · exact he.2.trans (Rat.cast_le.mpr (((w.check hw).1).2.2.2.trans h))
    · replace hs := Rat.cast_le (K := ℝ) |>.mpr hs
      push_cast at hs
      apply Sharp.cut (χ := √(ρ^2/39)) hK hu (by positivity) he.1 hf _ hl
        (by exact_mod_cast ht) (Rat.cast_nonneg.mpr hc) hs
      simpa only [show ((41:ℕ):ℝ)-1 = 40 by norm_num] using hP
  have hε : ε ≤ limit b w := by rw [limit,Rat.cast_min]; exact le_min he.2 hcap
  exact ⟨box u b w,scalar h hK hu hb hw (hp b hm) hx hy hε,fits hb hl hd hf hy _ _⟩

/-- The entire first regular-parameter window, including every displacement
in the adaptive exit radius and every admissible norm. -/
theorem first (h : Raised.Trunk19) (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (4803/800)) :
    ChartAssembly.Inputs 41 r := by
  obtain ⟨a,_,_,ha⟩ := Sharp.Adaptive.first hK
  refine ⟨a,?_⟩
  intro u hu _ ρ hρ hρ'
  norm_num at hρ'
  obtain ⟨hu',hr⟩ := ha u hu
  obtain ⟨w,hm,hw,hx,hy⟩ := Strip.contains coverY (by simpa using hρ) hρ'
  have pr := List.all_eq_true.mp (List.all_eq_true.mp passes w hm)
  intro χ _
  refine ⟨w.R,(hr ρ χ hρ hρ').2 _ _ (w.check hw).2 hx,?_⟩
  rw [ChartAssembly.RowCheck,ite_eq_left (by decide)]
  right
  intro ε he
  apply Direct.Fallback.Cells.of_graph
  dsimp only [χ]
  rw [show ((41:ℕ):ℝ)-2 = 39 by norm_num]
  exact cells h hK.1 ⟨hu.1,hu'⟩ hw pr hx hy he

end
end SphericalCovering.ChartEarly.Signed.DirectRows
