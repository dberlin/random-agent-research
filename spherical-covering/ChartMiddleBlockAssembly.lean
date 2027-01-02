module

public import ChartMiddleBlockRows
public import ChartMiddleBlockCosts

@[expose] public section
namespace SphericalCovering.ChartMiddle.Block
open Real Set ChartGaussian ChartAssembly ChartShared

/-- Closed intervals are chained by their exact rational endpoints.
The final interval must reach the right endpoint; the empty list fails. -/
def spans {α : Type} (lo hi : α → ℚ) (right : ℚ) : ℚ → List α → Bool
  | _, [] => false
  | left, a::as => decide (lo a ≤ left) && (decide (right ≤ hi a) || spans lo hi right (hi a) as)

lemma covered {α : Type} {lo hi : α → ℚ} {right left : ℚ} {as : List α} {x : ℝ}
    (h : spans lo hi right left as = true) (hx : x ∈ Icc (left:ℝ) (right:ℝ)) :
    ∃ a ∈ as, x ∈ Icc (lo a:ℝ) (hi a:ℝ) := by
  induction as generalizing left with
  | nil => simp [spans] at h
  | cons a as ih =>
    rw [spans,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
    by_cases he : x ≤ (hi a:ℝ)
    · exact ⟨a,List.mem_cons_self,le_trans (by exact_mod_cast h.1) hx.1,he⟩
    · have hs := h.2.resolve_left (fun hle => he (hx.2.trans (by exact_mod_cast hle)))
      obtain ⟨b,hb,ht⟩ := ih hs ⟨le_of_not_ge he,hx.2⟩
      exact ⟨b,List.mem_cons_of_mem _ hb,ht⟩

def Panel.lo (p : Panel) := p.center-p.radius
def Panel.hi (p : Panel) := p.center+p.radius

lemma Panel.parameter {p : Panel} {u : ℝ} (h : u ∈ Icc (p.lo:ℝ) (p.hi:ℝ)) :
    ∃ z, |z| ≤ 1 ∧ p.value z = u := by
  unfold lo hi at h
  push_cast at h
  by_cases hr : (p.radius:ℝ) = 0
  · refine ⟨0,by norm_num,?_⟩; unfold value; linarith [h.1,h.2]
  have hp : 0 < (p.radius:ℝ) := lt_of_le_of_ne (by linarith [h.1,h.2]) (Ne.symm hr)
  refine ⟨(u-p.center)/p.radius,?_,?_⟩
  · rw [abs_le,le_div_iff₀ hp,div_le_iff₀ hp]; constructor <;> linarith [h.1,h.2]
  · unfold value; field_simp; ring

/-- The price panel and the shifted-law panel need not be the same.
Regions choose their price panel by index so membership is structural. -/
structure Region (ps : List Panel) where
  site : Site
  index : Fin ps.length
  mid : ℚ
  rad : ℚ

variable {ps : List Panel} {rs : List (Region ps)}

def Region.patch (a : Region ps) : Patch := ⟨ps.get a.index,a.mid,a.rad⟩
def Region.lo (a : Region ps) := a.patch.lo
def Region.hi (a : Region ps) := a.patch.hi
def Region.priced (a : Region ps) := a.patch.check a.site

set_option maxHeartbeats 1600000

theorem assemble (good : ∀ p ∈ ps, Panel.Good p) (usable : ps.all Panel.usable = true)
    (law : spans Panel.lo Panel.hi (101/10) 9 ps = true)
    (checked : ∀ a ∈ rs, a.site.check = true) (prices : rs.all Region.priced = true)
    (chain : spans Region.lo Region.hi 10 9 rs = true)
    {r : ℝ} (hk : capParameter 46 r ∈ Icc (9:ℝ) 10) : ChartAssembly.Inputs 46 r := by
  obtain ⟨a,ha,hK⟩ := covered chain (x := capParameter 46 r) (by simpa using hk)
  have hc := checked a ha
  have hb := hc
  simp only [Site.check,Bool.and_eq_true] at hb
  have hf := a.site.facts hb.1.1.1
  have hp := a.patch.price hf (good _ (List.get_mem ps a.index))
    (List.all_eq_true.mp prices a ha) hK
  obtain ⟨z,ht,he,hmass,hg⟩ := a.site.initial hf hb.1.1.2 hp
  refine ⟨z,fun u hu _ ρ hρ hm _ => ?_⟩
  simp only [RowCheck,ite_eq_right (by decide : ¬ 46 ≤ 45)]
  have hs : u ≤ capParameter 46 r + (46:ℕ)*(2/1000:ℝ) := by
    exact hu.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity)))
  have hu' : u ∈ Icc (9:ℝ) 10.1 := by
    refine ⟨hk.1.trans hu.1,?_⟩; push_cast at hs; linarith only [hk.2,hs]
  have hcost := a.site.costs hc hk.1 ht he hmass hu'
  obtain ⟨p,hp,hb⟩ := covered law (x := u) (by norm_num at hu' ⊢; exact hu')
  obtain ⟨v,hv,hvu⟩ := Panel.parameter hb
  obtain ⟨j,hj,hr⟩ := row_locate (by decide : 0 < 180) hρ hm
  obtain ⟨σ,R,hR,d,hd,hcomp⟩ := Panel.rows (good _ hp) (List.all_eq_true.mp usable p hp) hv j hj
  rw [hvu] at hd
  have hl : ((9:ℕ):ℝ) ≤ capParameter 46 r := by push_cast; exact hk.1
  have hU : u ≤ (top 46 9:ℝ) := by norm_num [top,over]; linarith only [hu'.2]
  refine ⟨R,hR.radius hcost hr,d.band 9 180 j (2/1000) R N46K9.hats,?_,hl,hU,hs,hd,le_rfl,
    min_le_min le_rfl (entry z.dim hl hu.1 hs),hr.2,?_⟩
  · have hhat : valid 46 (top 46 9) N46K9.hats = true := by
      rw [show top 46 9 = N46K9.top by norm_num [top,over,N46K9.top]]
      exact N46K9.checked
    refine ⟨hl.trans (hu.1.trans hU),?_,?_,?_,le_rfl,rfl,interpolates (by decide) _ rfl rfl,
      support,fun _ hi => valid_sound hhat hi,hcomp⟩
    all_goals norm_num [Choice.band,Choice.input,top,over]
  · have hn : 0 < ((46:ℕ):ℝ)-2 := by norm_num
    have hx : 0 ≤ edge 46 180 j := by unfold edge; positivity
    have edge_sq (i : ℕ) : (edge 46 180 i)^2 / (((46:ℕ):ℝ)-2) = ((i:ℝ)/(180:ℕ))^2 := by
      rw [edge,div_pow,mul_pow,sq_sqrt hn.le,div_pow,mul_div_assoc,mul_div_cancel_left₀ _ hn.ne']
    rw [sq_sqrt (div_nonneg (sq_nonneg _) hn.le)]
    exact ⟨(edge_sq j).symm.le.trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hr.1 2) hn.le),
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ hr.2 2) hn.le).trans
        (edge_sq (j+1)).le⟩

end SphericalCovering.ChartMiddle.Block
