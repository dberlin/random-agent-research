module

public import FaceStarScore

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Disphenoid Disphenoid.Band Real

def Mesh : Prop := ∀ i < 100, ∀ j < 16, tile i j = true

variable {M w x y z : ℝ}

lemma mesh_cover (grid : Mesh) (hp : 0 < M) (hm : M ≤ 0.374) (hw : 0 ≤ w) (hw' : w ≤ M) :
    ∃ D : Box, Contains D (model M w) ∧ D.test = true := by
  obtain ⟨i,hi,hi'⟩ := exists_bin (n := 100) (m := 100) (x := M/0.374) (by norm_num) (by norm_num)
    (by positivity) (by norm_num; linarith only [hm])
  obtain ⟨j,hj,hj'⟩ := exists_bin (n := 16) (m := 16) (x := w/M) (by norm_num) (by norm_num)
    (div_nonneg hw hp.le) (by norm_num; exact (div_le_one hp).mpr hw')
  have hn : (pt 0.374).Holds 0.374 := by norm_num [Holds,pt]
  have h₁ := hn.mul hi'
  rw [mul_div_cancel₀ _ (by norm_num : (0.374:ℝ) ≠ 0)] at h₁
  have h₂ := h₁.mul hj'
  rw [mul_div_cancel₀ _ hp.ne'] at h₂
  have h := grid i hi j hj
  simp only [tile,Bool.and_eq_true] at h
  exact ⟨_,bounds_contains h₁ h₂ h.1,h.2⟩

theorem enclosure (grid : Mesh) (hp : 0 < M) (hm : M ≤ 0.374) (hw : 0 ≤ w) (hw' : w ≤ M)
    (ha : Admissible (model M w) x y z) :
    let q := (model M w).q x y z
    let k := √(q/(1-M^2*q))
    M^2*q < 0.465 ∧ (capA M < lossBound M k ∨ capB M < lossBound M k) := by
  obtain ⟨D,h,hD⟩ := mesh_cover grid hp hm hw hw'
  obtain ⟨k,hk⟩ := score_of_test hD
  have hq := h.admissible hk.toGood hk.nonneg ha
  exact ⟨(hk.variance h hq).trans_lt hk.max_score,hk.compare h hq⟩

/-- The only star-specific geometric input left here is a balanced model
with the cubic retention inequality. Its validity may depend on `Q < .465`;
the implication avoids assuming that the fourth residual exists first. -/
theorem cap_of_model (grid : Mesh) {s p₀ : ℝ} (hs : 0 < s) (hu : s ≤ 0.04) (hM : M ≤ 0.374)
    (hreg : 8*π*(1/16-p₀) ≤ 6*s-1.6*s^2)
    (hstar : 6.16*s ≤ M → ∃ w x y z : ℝ, 0 ≤ w ∧ w ≤ M ∧ Admissible (model M w) x y z ∧
      let q := (model M w).q x y z
      M^2*q < 0.465 → p₀ ≤ (1/2+0.017*(M*√(q/(1-M^2*q)))^3)*(1/8-arcsin M/(4*π))) :
    M < 6.16*s := by
  refine threshold hs hu (by linarith only [hM]) (le_refl p₀) hreg ?_
  intro hm
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄⟩ := hstar hm
  have hp : 0 < M := lt_of_lt_of_le (by positivity) hm
  obtain ⟨hq,hgap⟩ := enclosure grid hp hM h₁ h₂ h₃
  exact ⟨_,_,rfl,h₄ hq,hgap⟩

end PachSelection.Orthant.Star
