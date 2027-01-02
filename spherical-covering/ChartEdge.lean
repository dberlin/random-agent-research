module

public import ChartMesh

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartEdge
open Real Set ChartConcentration ChartIdent ChartExitTail ChartExitGrid ChartMesh

variable {n : ℕ} {r a b c u x z : ℝ} {h : Initial n r}

/-- At the equator the sine integral is at most the first sine integral. -/
lemma equator (hn : 3 < n) : 1/(n:ℝ) ≤ exitH (n-1) 0 := by
  have hp : 0 < (n:ℝ) := by positivity
  have hi : exitI (n-1) 0 ≤ 1 := by
    rw [exitI,arccos_zero]
    have he : (∫ t in (0:ℝ)..π/2, sin t) = 1 := by simp [integral_sin]
    apply le_trans _ he.le
    apply intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (continuous_sin.intervalIntegrable _ _)
    intro t ht
    have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [pi_pos]))
    exact pow_le_of_le_one hs (sin_le_one t) (by omega)
  rw [exitH,arccos_zero,sin_pi_div_two,one_pow]
  have hm : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  exact div_le_div_of_nonneg_left zero_le_one
    (mul_pos (Nat.cast_pos.mpr (by omega)) (exitI_pos _ zero_lt_one))
    ((mul_le_of_le_one_right (by positivity) hi).trans hm)

structure Unit (n : ℕ) (c : ℝ) : Prop where
  axial : exitH n c ∈ Icc (0:ℝ) 1
  line : exitL n c ∈ Icc (0:ℝ) 1
  one : kappaOne n c ∈ Icc (0:ℝ) 1
  two : kappaTwo n c ∈ Icc (0:ℝ) 1

theorem unit (hn : 3 < n) (hc : c ∈ Ico (0:ℝ) 1) : Unit n c := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hi : c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hc.1],hc.2⟩
  have hh := exitH_bounds (by omega : 0 < n-1) hc
  have hH := exitH_bounds (by omega : 0 < n) hc
  have hH' := hc.1.trans_lt hH.1
  have hm := (equator hn).trans (H_mono (by omega : 2 < n-1) (by norm_num) hi hc.1)
  have hg : 0 < excess (exitH (n-1)) c := div_pos (sub_pos.mpr hh.1) (by nlinarith [hc.1,hc.2])
  have h₁ := kappaOne_pos (by omega : 3 ≤ n) hc
  have h₂ := kappaTwo_pos (by omega : 3 ≤ n) hc
  have hu := one_div_le_one_div_of_le zero_lt_one hp
  rw [div_one] at hu
  exact ⟨⟨hH'.le,hH.2⟩,⟨div_nonneg (mul_pos hH' hg).le (hc.1.trans hh.1.le),
    (div_le_one (hc.1.trans_lt hh.1)).mpr ((sub_pos.mp h₁).le.trans hm)⟩,
    ⟨h₁.le,(sub_le_self _ (mul_pos hH' hg).le).trans hu⟩,
    ⟨h₂.le,(sub_le_self _ (mul_nonneg hH'.le ((by positivity : 0 ≤ (n:ℝ)⁻¹).trans
      (ell_lower hn hi)))).trans hu⟩⟩

private lemma diff {v w m : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1)
    (hm : m ∈ Icc (0:ℝ) 1) : v-m*w ∈ Icc (-1:ℝ) 1 := by
  have hl := mul_nonneg hm.1 hw.1
  have hu := (mul_le_of_le_one_right hm.1 hw.2).trans hm.2
  exact ⟨by linarith [hv.1],by linarith [hv.2]⟩

/-- The far positive tail costs 1, 1, 2, 2 in the four channels. -/
theorem tail_error (hx : x ∈ Ioo (0:ℝ) 1) (hc : c ∈ Ico x 1)
    (hm : ChartRefine.mu n u ∈ Icc (0:ℝ) 1) :
    let m := ChartRefine.mu n u
    max (kappaOne n h.t-kappaOne n c) 0 ≤ 1 ∧ |exitL n c-exitL n h.t| ≤ 1 ∧
    |transverse n m c-transverse n m h.t| ≤ 2 ∧ |correction n m c-correction n m h.t| ≤ 2 := by
  have p := unit h.dim (show c ∈ Ico (0:ℝ) 1 from ⟨hx.1.le.trans hc.1,hc.2⟩)
  have q := unit h.dim h.ht
  have sub {v w : ℝ} (hv : v ∈ Icc (-1:ℝ) 1) (hw : w ∈ Icc (-1:ℝ) 1) : |v-w| ≤ 2 :=
    abs_le.mpr ⟨by linarith [hv.1,hw.2],by linarith [hv.2,hw.1]⟩
  exact ⟨max_le ((sub_le_self _ p.one.1).trans q.one.2) zero_le_one,
    abs_le.mpr ⟨by linarith [p.line.1,q.line.2],by linarith [p.line.2,q.line.1]⟩,
    sub (diff p.axial p.line hm) (diff q.axial q.line hm),
    sub (diff p.two p.one hm) (diff q.two q.one hm)⟩

theorem tail_floor (hx : x ∈ Ioo (0:ℝ) 1) (hc : c ∈ Ico x 1) (hz : 0 ≤ z)
    (ht : z*(h.ref.h-h.t) ≤ x-h.ref.h) : exp z-1-z ≤ exitP h.ref c := by
  have hn := h.dim
  have hi : c ∈ Ico (0:ℝ) 1 := ⟨hx.1.le.trans hc.1,hc.2⟩
  have hg : 0 < h.ref.h-h.t := sub_pos.mpr (exitH_bounds (by omega : 0 < n-1) h.ht).1
  exact ChartMoving.right h ⟨by linarith [hi.1],hc.2⟩ hz ((le_div_iff₀ hg).mpr
    (ht.trans (sub_le_sub (hc.1.trans (exitH_bounds (by omega : 0 < n-1) hi).1.le) le_rfl)))

/-- No derivative estimate is needed on a southern block, even when its
right endpoint is exactly zero. -/
theorem south (hn : 3 < n) (ha : -1 < a) (hb : b ≤ 0) (hc : c ∈ Icc a b) :
    let d := 1-a^2
    let g := exitH (n-1) a-a
    exitH n c ∈ Icc (exitH n a) (exitH n b) ∧ exitL n c ∈ Icc (0:ℝ) (g/√d) ∧
    kappaOne n c ∈ Icc (1/(n:ℝ)-exitH n b*g/d) (1/(n:ℝ)-exitH n a*(exitH (n-1) b-b)) ∧
    kappaTwo n c ∈ Icc (0:ℝ) (1/(n:ℝ)) := by
  have h₀ := hc.2.trans hb
  have ha' : a ∈ Ioo (-1:ℝ) 1 := ⟨ha,hc.1.trans_lt (h₀.trans_lt zero_lt_one)⟩
  have hb' : b ∈ Ioo (-1:ℝ) 1 := ⟨ha.trans_le (hc.1.trans hc.2),hb.trans_lt zero_lt_one⟩
  have hc' : c ∈ Ioo (-1:ℝ) 1 := ⟨ha.trans_le hc.1,h₀.trans_lt zero_lt_one⟩
  have hd : 0 < 1-a^2 := by nlinarith [hc.1]
  have hd' : 1-a^2 ≤ 1-c^2 := by nlinarith [hc.1]
  have hu := hd.trans_le hd'
  obtain ⟨_,hH,_,_,hg⟩ := endpoints hn ha' hb' hc
  have hgb := sub_pos.mpr (hb.trans_lt (Ray.H_pos (by omega : 2 < n-1) hb'))
  have hgc := hgb.trans_le hg.1
  have hga := hgc.trans_le hg.2
  have hHc := Ray.H_pos (by omega : 2 < n) hc'
  have hHₐ := Ray.H_pos (by omega : 2 < n) ha'
  have hHb := Ray.H_pos (by omega : 2 < n) hb'
  obtain ⟨hL,h₂⟩ := ChartMoving.south hn ⟨hc'.1,h₀⟩
  refine ⟨hH,⟨hL.1,hL.2.trans (div_le_div₀ hga.le hg.2 (sqrt_pos.mpr hd) (sqrt_le_sqrt hd'))⟩,
    ⟨?_,?_⟩,h₂⟩
  · rw [kappaOne,excess,← mul_div_assoc]
    exact sub_le_sub_left (div_le_div₀ (mul_pos hHb hga).le
      (mul_le_mul hH.2 hg.2 hgc.le hHb.le) hd hd') _
  · rw [kappaOne,excess,← mul_div_assoc]
    exact sub_le_sub_left ((mul_le_mul hH.1 hg.1 hgb.le hHc.le).trans
      (le_div_self (mul_pos hHc hgc).le hu (sub_le_self _ (sq_nonneg _)))) _

end SphericalCovering.ChartEdge
