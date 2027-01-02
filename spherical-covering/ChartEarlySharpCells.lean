module

public import ChartEarlySharp
public import ChartEarlyNodes

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartEarly.Sharp
open Real Set ChartConcentration ChartGaussian ChartGaussian.Direct
open Concentration ChartMesh ChartProjection ChartRadiusBox

variable {r ρ u ε : ℝ}

/-- The cap-projection majorant is used at all positive knots. -/
def firstGroup : Group := ⟨13999/16400,13999/16400,0.0014,1.18,2,fun _ => false⟩

lemma firstChi (hρ : ρ ∈ Icc (0:ℝ) 0.04) :
    ρ^2/((↑(41:ℕ):ℝ)-2) ∈ Icc ((0:ℝ)^2) (0.00641^2) := by
  have hh := pow_le_pow_left₀ hρ.1 hρ.2 2
  norm_num; exact ⟨by positivity,by linarith only [hh]⟩

/-- Complete all 25 true knot tests for the first signed row. The
calculation of the raised moment intervals is independent of this lemma. -/
theorem firstNodes (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (4803/800))
    (hu : u ∈ Icc (capParameter 41 r) 6.057) (hρ : ρ ∈ Icc (0:ℝ) 0.04)
    (he : ε ∈ Icc (0:ℝ) 1.18) :
    (∀ j ≤ 24, ScalarNode (firstGroup.grid 41 u) 41 u r ε ρ j) ∧
      (∀ j ≤ 24, 0 ≤ (firstGroup.grid 41 u).m j) := by
  have hh := coefficient (by decide : 41 ≤ 41) (firstChi hρ)
    (by norm_num : (0:ℝ) ≤ 1.4) (by norm_num)
  have hc : A₀ 41 ρ (1/100) ≤ firstGroup.C := hh.trans (by norm_num [firstGroup])
  have hs : 1-cos r^2 ∈ Icc (62/100:ℝ) firstGroup.s := by
    norm_num [capParameter,firstGroup] at hK ⊢
    constructor <;> linarith only [hK.1,hK.2]
  have hb : u ∈ Icc (capParameter 41 r) (capParameter 41 r+41*firstGroup.drift) := by
    refine ⟨hu.1,?_⟩; norm_num [firstGroup]; linarith only [hK.1,hu.2]
  apply firstGroup.nodes
  intro j hj
  apply firstGroup.checks (by decide) hs (by norm_num [firstGroup]) (by norm_num [firstGroup])
    (by simpa only [Nat.cast_ofNat] using hb) (by norm_num; linarith only [hu.2]) _ he hc hj
  norm_num [firstGroup]; linarith only [hK.1,hu.1]

/-! Each mesh bound was already proved at a larger common mass. Retain
the same pointwise proofs and charge only the smaller actual mass. -/

open Concentration.ExitMesh (frame data data41 start hull)

private lemma rescale {s : Reference 41} {F : ℝ → ℝ} {a e e' : ℝ}
    (h : Charge s F a 0.306 e) (he : 0 ≤ e')
    (hcost : e^2*0.11715 ≤ e'^2*0.306) : Charge s F a 0.11715 e' := by
  obtain ⟨D,x,hd,hm,ht⟩ := h.budget
  refine ⟨he,D,x,?_,hm,ht⟩
  linarith only [hd,hcost]

variable {h : Initial 41 r}

lemma charges (ht : h.t = edge.t) (hu : u ∈ Icc (6:ℝ) 6.057) :
    Charges h u (ChartHighTree.atGrid (start 41)) 0.11715 0.00037125 0.04640574 0.05568689 0.00804367 := by
  have ht' : h.t = (cell 41).t := ht
  have hb : u ∈ Icc (6:ℝ) 6.09 := ⟨hu.1,by linarith only [hu.2]⟩
  obtain ⟨hk,hl,ht,hj⟩ := ExitMesh.charges (by decide) (by decide) ht' hb
  exact ⟨rescale hk (by norm_num) (by norm_num),rescale hl (by norm_num) (by norm_num),
    rescale ht (by norm_num) (by norm_num),rescale hj (by norm_num) (by norm_num)⟩

def costs : ChartRadiusBox.Box := ⟨0.1249,-1.19,0.2657,0.5946,1.0215,0.066⟩

lemma components (K : ℝ) :
    Components 41 (hull 41 K) costs 0.00956 0.00037125 0.04640574 0.05568689 0.00804367 := by
  have hv : nu 41 ≤ 1.397 := by rw [nu,sqrt_le_iff]; norm_num
  have hk : 0.05452 ≤ √(hull 41 K).k₁.lo := by
    apply le_sqrt_of_sq_le
    norm_num [hull,frame,data,data41,ChartFixed.box,FixedBox.S]
  have hp : 0 < √(hull 41 K).k₁.lo := lt_of_lt_of_le (by norm_num) hk
  constructor
  all_goals try rw [div_le_iff₀ (by positivity)]
  all_goals norm_num [hull,frame,data,data41,ChartFixed.box,costs,FixedBox.S] at hv hk ⊢
  all_goals linarith only [hv,hk]

private lemma row {σ R : ℝ} (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ 39) (hp : 0 < σ)
    (hb : σ^2+1.1892*σ ≤ 2-1.415*0.1249+1.19*ρ^2-0.2657*ρ-ρ^2/41)
    (hc : 1.0215*σ+0.066*ρ ≤ R*σ^2) : Row costs 41 ρ ρ 1.415 σ R := by
  refine ⟨hr,by norm_num,?_,hp,?_,hc⟩
  · have h := pow_le_pow_left₀ (show 0 ≤ 41-ρ^2 by linarith)
      (show 41-ρ^2 ≤ 41 by linarith [sq_nonneg ρ]) 2
    norm_num; linarith only [h]
  · norm_num [costs]
    refine le_trans ?_ (sub_le_sub
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 41)) le_rfl)
    linarith only [hb]

/-- A sloping lower certificate for the positive root. Its two quadratic
remainders are positive simultaneously, including the interior trough. -/
lemma sharpRow (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ 39) :
    Row costs 41 ρ ρ 1.415 (0.8659+0.063*ρ) 1.18 := by
  refine row hr hr' (by positivity) ?_ ?_
  · nlinarith only [sq_nonneg (ρ-0.1936),hr]
  · nlinarith only [sq_nonneg (ρ-0.173),hr]

lemma midRow (hr : 1.5 ≤ ρ) (hr' : ρ^2 ≤ 39) :
    Row costs 41 ρ ρ 1.415 (0.24+0.83*ρ) 0.75 := by
  have hp : 0 ≤ ρ := by linarith
  refine row hp hr' (by positivity) ?_ ?_
  · nlinarith only [sq_nonneg (ρ-1.74),hp]
  · nlinarith only [hr,sq_nonneg (ρ-1.5)]

lemma step {σ R : ℝ} (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (4803/800))
    (ht : h.t = edge.t) (he : h.e = 0.00956) (hf : h.ref.fSq h.Δ ≤ 0.11715)
    (hu : u ∈ Icc (6:ℝ) 6.057) (hs : Row costs 41 ρ ρ 1.415 σ R) :
    ChartAssembly.Step h u ρ (2*cos r^2-1) R := by
  have hc := components (capParameter 41 r)
  rw [← he] at hc
  have hi : (hull 41 (capParameter 41 r)).Contains 41 h.t (capParameter 41 r) := by
    rw [ht]; exact ExitMesh.inside (by decide) (by decide) _
  have hlow : ChartHighTree.atGrid (start 41) ≤ 2*cos r^2-1 := by
    have hk := hK.1
    norm_num [ChartHighTree.atGrid,start,data,data41,capParameter] at hk ⊢; linarith only [hk]
  exact ChartEarly.step hc hi hf hlow (charges ht hu) ⟨le_rfl,le_rfl⟩ hs

/-- The entire opening cell shares this radius at every row, not just at
`ρ = 0`. The second estimate enters the exit bootstrap earlier. -/
theorem first (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (4803/800)) :
    ∃ h : Initial 41 r, h.t = 617/2000 ∧ h.gap ≤ 0.00125 ∧
      ∀ u ∈ Icc (capParameter 41 r) (capParameter 41 r+41*h.gap),
        u ≤ 6.057 ∧ ∀ ρ χ : ℝ, 0 ≤ ρ → ρ^2 ≤ 39 →
          ChartAssembly.Radius h u ρ χ 1.18 ∧ (1.5 ≤ ρ → ChartAssembly.Radius h u ρ χ 0.75) := by
  obtain ⟨base,ht,_,_⟩ := ExitMesh.first (by decide : 41 ≤ 41) (by decide) hK
  have ht' : base.t = edge.t := ht.trans (by norm_num [site,edge,Cell.t])
  obtain ⟨z,hz,_,he,hf,hg⟩ := tighten hK base ht'
  refine ⟨z,hz.trans (by norm_num [edge,Cell.t]),hg,?_⟩
  intro u hu
  have hb : u ∈ Icc (6:ℝ) 6.057 := ⟨by linarith only [hK.1,hu.1],by linarith only [hK.2,hu.2,hg]⟩
  exact ⟨hb.2,fun ρ _ hr hr' => ⟨.initial (step hK hz he hf hb (sharpRow hr hr')),
    fun hm => .initial (step hK hz he hf hb (midRow hm hr'))⟩⟩

/-- Opening signed rectangle in the coordinates of `ChartAssembly.Inputs`.
The same concentration witness works at every mean and every positive
displacement in the rectangle, including both closed row endpoints. -/
theorem firstCell (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (4803/800)) :
    ∃ h : Initial 41 r, ∀ u ∈ Icc (capParameter 41 r) (capParameter 41 r+41*h.gap),
      ∀ ρ ∈ Icc (0:ℝ) 0.04, let χ := √(ρ^2/39)
      u ∈ Icc (2401/400:ℝ) 6.057 ∧ χ ∈ Icc (0:ℝ) 0.00641 ∧
        ChartAssembly.Radius h u ρ χ firstGroup.R ∧
        ∀ ε ∈ Ioc (0:ℝ) firstGroup.R,
          (∀ j ≤ 24, ScalarNode (firstGroup.grid 41 u) 41 u r ε ρ j) ∧
          (∀ j ≤ 24, 0 ≤ (firstGroup.grid 41 u).m j) := by
  obtain ⟨h,_,_,hw⟩ := first hK
  refine ⟨h,?_⟩
  intro u hu ρ hρ
  obtain ⟨hb,hs⟩ := hw u hu
  have hc : ρ^2/39 ≤ 0.00641^2 := by
    simpa only [Nat.cast_ofNat,show (41:ℝ)-2 = 39 by norm_num] using (firstChi hρ).2
  have hp : ρ^2 ≤ 39 := by linarith only [hc]
  exact ⟨⟨hK.1.trans hu.1,hb⟩,⟨sqrt_nonneg _,sqrt_le_iff.mpr ⟨by norm_num,hc⟩⟩,
    (hs ρ _ hρ.1 hp).1,fun _ hε => firstNodes hK ⟨hu.1,hb⟩ hρ ⟨hε.1.le,hε.2⟩⟩

end SphericalCovering.ChartEarly.Sharp
