module

public import ChartEarlyConcentrationMesh
public import ChartEarlyConcentrationJoins
public import ChartEarlyStep

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartEarly.Concentration
open Real Set ChartGaussian.TestData ChartQuotient.Input ChartConcentration ChartFixed
open ChartHighTree ChartDerivBox ChartAdaptive ChartMesh ChartRadiusBox ChartProjection
open FixedBox (nat point nat_at point_at)

namespace ExitMesh
variable {n : ℕ} {r u ρ : ℝ} {h : Initial n r}

abbrev frame (n : ℕ) := (data n).frame
abbrev start (n : ℕ) := (data n).start

/-- The price and budget fields are already accounted for by `joins`.
The mesh uses only the other eight fields of the reference. -/
def hull (n : ℕ) (K : ℝ) : Hull :=
  let f := frame n
  ⟨box f.h,box f.ref.H,box f.ell,box f.gap,box f.mult,
   box f.ref.line,box f.ref.k₁,box f.ref.k₂,
   Bound.pt (exitPsi n (cell n).t),Bound.pt (budget n (cell n).t K)⟩

lemma mem {A B : FixedBox} {x : ℝ} (h : A.Contains x)
    (test : (le (point B.lo) A && le A (point B.hi)) = true) : (box B).Contains x := by
  rw [Bool.and_eq_true] at test
  exact ⟨le_sound test.1 (point_at _) h,le_sound test.2 h (point_at _)⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable (hn : 41 ≤ n) (hu : n ≤ 45)
include hn hu

lemma inside (K : ℝ) : (hull n K).Contains n (cell n).t K := by
  have hv : valid n 2000 ((cell n).site:ℤ) = true := by interval_cases n <;> decide +kernel
  have hi : (cell n).t ∈ Ioo (-1:ℝ) 1 := by interval_cases n <;> norm_num [Cell.t,cell,site]
  have hh : ((cell n).h n).Contains (exitH (n-1) (cell n).t) := by
    have h := (ChartFixed.pair hv).1
    norm_num only [Int.cast_natCast,Nat.cast_ofNat] at h
    exact fun _ => h.mean hi
  have hH : ((cell n).H n).Contains (exitH n (cell n).t) := by
    have h := (ChartFixed.pair hv).2
    norm_num only [Int.cast_natCast,Nat.cast_ofNat] at h
    exact fun _ => h.mean hi
  have hc : (cell n).c.Contains (cell n).t := by
    simpa only [Cell.c,Cell.t,Int.cast_natCast,Nat.cast_ofNat] using grid_at 2000 (cell n).site
  have he : ((cell n).ell n).Contains (exitEll n (cell n).t) :=
    hh.mul (one.sub (((((nat_at n).sub one).div (nat_at n)).mul hc).div hH))
  have hg := hh.sub hc
  have hs : ((cell n).slope n).Contains (exitSlope n (cell n).t) :=
    ((one.div (nat_at n)).sub (hH.mul he)).div (hH.mul hg)
  have hm : ((cell n).C n).Contains (multiplier n (cell n).t) := one.div (hg.mul (he.add (hh.mul hs)))
  have hv := hH.mul (hg.div (one.sub hc.sq))
  refine ⟨mem hh ?_,mem hH ?_,mem he ?_,mem hg ?_,mem hm ?_,mem (hv.div hh) ?_,
    mem ((one.div (nat_at n)).sub hv) ?_,mem ((one.div (nat_at n)).sub (hH.mul he)) ?_,
    ⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩
  all_goals interval_cases n <;> decide +kernel

lemma fits (K : ℝ) : Fits (frame n) (hull n K) (band n 6 6.09) (cell n).t (cell n).t := by
  constructor
  all_goals try apply ChartHighWide.Tracks.mk
  all_goals try apply Spans.mk
  all_goals interval_cases n <;>
    norm_num [FixedBox.Contains,FixedBox.S,hull,box,ChartHighDirect.reference,
      frame,data,data41,data42,data43,data44,data45,Cell.t,cell,site,band,ChartRefine.mu,grid]

lemma ref_bounds (K : ℝ) :
    (hull n K).k₁.hi ≤ 0.003 ∧ (hull n K).h.hi ≤ 0.363 ∧ 0.29 ≤ (cell n).t := by
  interval_cases n <;> norm_num [hull,box,FixedBox.S,frame,data,data41,data42,data43,data44,data45,
    Cell.t,cell,site]

/-- The deficit is one-sided: on the entire upper tail its magnitude is
bounded by the reference kappa itself, not the unit bound for general exits. -/
lemma deficit (ht : h.t = (cell n).t) :
    Charge h.ref (fun x => max (kappaOne n h.t-kappaOne n x) 0)
      (atGrid (start n)) 0.306 0.0006 := by
  let K := capParameter n r
  have hi : (hull n K).Contains n h.t K := by rw [ht]; exact inside hn hu K
  have hq := pass hn hu
  simp only [Data.pass,Bool.and_eq_true] at hq
  have tree₀ := tree (fits hn hu K) (point_at 1080000000) hq.1.1.1
  have hm : (band n 6 6.09).Contains (ChartRefine.mu n 6) := by
    interval_cases n <;> norm_num [band,Enclosure.Contains,ChartRefine.mu]
  have a := tree₀.sound hi (show h.t ∈ Icc (cell n).t (cell n).t by rw [ht]; exact ⟨le_rfl,le_rfl⟩) hm
  rw [show atGrid 3584 = 7/8 by norm_num [atGrid],
    show (1080000000:ℤ)/(FixedBox.S:ℝ) = 0.00108 by norm_num [FixedBox.S]] at a
  refine ⟨by norm_num,0.00108,7/8,by norm_num,a,?_⟩
  intro c hc
  have hp := kappaOne_pos (by omega : 3 ≤ n)
    (show c ∈ Ico (0:ℝ) 1 from ⟨(by norm_num : (0:ℝ) ≤ 7/8).trans hc.1,hc.2⟩)
  obtain ⟨hk,hh,hs⟩ := ref_bounds hn hu K
  have hu' : kappaOne n h.t ≤ 0.003 := hi.k₁.2.trans hk
  have he : 4*(h.ref.h-h.t) ≤ 7/8-h.ref.h := by
    have hh' : h.ref.h ≤ 0.363 := hi.h.2.trans hh
    linarith only [hh',ht,hs]
  have ht₀ := ChartEdge.tail_floor (h := h) (by norm_num : (7/8:ℝ) ∈ Ioo 0 1) hc
    (by norm_num : (0:ℝ) ≤ 4) he
  have ht₁ : 16 ≤ exp (4:ℝ) := by
    rw [show (4:ℝ) = 1+1+1+1 by norm_num,exp_add,exp_add,exp_add]
    have ha : 2 ≤ exp (1:ℝ) := by linarith only [add_one_le_exp (1:ℝ)]
    convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ha 4 using 1 <;> ring
  refine (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hp.le |>.trans hu')
    (by norm_num : (0:ℝ) ≤ 0.003)) 2).trans ?_
  linarith only [ht₀,ht₁]

lemma charges (ht : h.t = (cell n).t) (hb : u ∈ Icc (6:ℝ) 6.09) :
    Charges h u (atGrid (start n)) 0.306 0.0006 0.075 0.09 0.013 := by
  let K := capParameter n r
  have hi : (hull n K).Contains n h.t K := by rw [ht]; exact inside hn hu K
  have hm : (band n 6 6.09).Contains (ChartRefine.mu n u) := by
    have hd : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
    have anti : Antitone (ChartRefine.mu n) := fun _ _ hle =>
      sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub hle le_rfl) hd) _
    exact ⟨anti hb.2,anti hb.1⟩
  have hm' : ChartRefine.mu n u ∈ Icc (0:ℝ) 1 := by
    refine ⟨le_trans ?_ hm.1,hm.2.trans ?_⟩
    all_goals interval_cases n <;> norm_num [band,ChartRefine.mu]
  have href : h.t ∈ Icc (cell n).t (cell n).t := by rw [ht]; exact ⟨le_rfl,le_rfl⟩
  have hq := pass hn hu
  simp only [Data.pass,Bool.and_eq_true] at hq
  have hm₀ := point_at 306000000000
  have hL := verify_sound (fits hn hu K) (point_at _) hm₀ (point_at _) hq.1.1.2
  have hT := verify_sound (fits hn hu K) (point_at _) hm₀ (point_at _) hq.1.2
  have hJ := verify_sound (fits hn hu K) (point_at _) hm₀ (point_at _) hq.2
  have hκ := deficit hn hu ht
  norm_num [FixedBox.S] at hκ hL hT hJ hm ⊢
  exact ⟨hκ,hL.sound hi href hm hm',hT.sound hi href hm hm',hJ.sound hi href hm hm'⟩

def costs : Box := ⟨0.222,-1.19,0.325,1.01,1.735,0.108⟩

lemma components (K : ℝ) :
    Components n (hull n K) costs 0.011 0.0006 0.075 0.09 0.013 := by
  have hv : nu n ≤ 1.4 := by
    interval_cases n <;> rw [nu,sqrt_le_iff] <;> norm_num
  have hk : 0.052 ≤ √(hull n K).k₁.lo := by
    apply le_sqrt_of_sq_le
    interval_cases n <;> norm_num [hull,box,FixedBox.S,frame,data,data41,data42,data43,data44,data45]
  have hp : 0 < √(hull n K).k₁.lo := lt_of_lt_of_le (by norm_num) hk
  constructor
  all_goals try rw [div_le_iff₀ (by positivity)]
  all_goals interval_cases n <;>
    norm_num [hull,box,costs,FixedBox.S,frame,data,data41,data42,data43,data44,data45] at hv hk ⊢
  all_goals linarith only [hv,hk]

omit hu in
lemma row {R σ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ (n:ℝ)-2) (hp : 0 < σ)
    (hb : σ^2+2.02*σ ≤ 2-1.42*0.222+1.19*ρ^2-0.325*ρ-ρ^2/41)
    (hc : 1.735*σ+0.108*ρ ≤ R*σ^2) : Row costs n ρ ρ 1.42 σ R := by
  have hn' : (41:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  refine ⟨hr,by norm_num,?_,hp,?_,hc⟩
  · have h := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)-ρ^2 by linarith)
      (show (n:ℝ)-ρ^2 ≤ n by linarith [sq_nonneg ρ]) 2
    nlinarith only [h,sq_nonneg (n:ℝ)]
  · refine le_trans ?_ (sub_le_sub
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_left _ _)) hn₀.le) le_rfl)
    have h₁ := mul_le_mul_of_nonneg_left hb hn₀.le
    have h₂ := mul_le_mul_of_nonneg_right hn' (sq_nonneg ρ)
    norm_num [costs]; linarith only [h₁,h₂]

/-- All rows receive an initial estimate. The large-row range already
reaches the root-free exit-refinement regime on this first pass. -/
def radius (ρ : ℝ) : ℝ := if 4 ≤ ρ then 0.65 else 3.1

lemma rows (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ (n:ℝ)-2) :
    ∃ σ : ℝ, Row costs n ρ ρ 1.42 σ (radius ρ) := by
  have hy : ρ ≤ 6.56 := by nlinarith only [hr',show (n:ℝ) ≤ 45 by exact_mod_cast hu]
  unfold radius
  split
  next h =>
    refine ⟨3.1,row hn hr hr' (by norm_num) ?_ ?_⟩
    · nlinarith only [h,mul_nonneg (sub_nonneg.mpr h) hr]
    · linarith only [hy]
  next h₀ =>
    rcases le_total ρ 1 with h|h
    · refine ⟨0.62,row hn hr hr' (by norm_num) ?_ ?_⟩
      · nlinarith only [sq_nonneg (ρ-0.14),hr]
      · linarith only [h]
    · refine ⟨0.85,row hn hr hr' (by norm_num) ?_ ?_⟩
      · nlinarith only [h,mul_nonneg (sub_nonneg.mpr h) hr]
      · linarith only [h₀]

/-- First-step radius for the whole join band, for every admissible row
norm and regular parameter, before imposing any fallback comparisons. -/
theorem first (hK : capParameter n r ∈ Icc (2401/400:ℝ) (4803/800)) :
    ∃ h : Initial n r, h.t = site n/2000 ∧ h.gap ≤ 17/10000 ∧
      ∀ u ∈ Icc (capParameter n r) (capParameter n r+n*h.gap),
        ∀ ρ χ : ℝ, 0 ≤ ρ → ρ^2 ≤ (n:ℝ)-2 → ChartAssembly.Radius h u ρ χ (radius ρ) := by
  obtain ⟨h,ht,_,he,hf,hg⟩ := joins hn hu hK
  refine ⟨h,ht,hg,?_⟩
  intro u hb ρ χ hr hr'
  have ht' : h.t = (cell n).t := ht
  have hi : (hull n (capParameter n r)).Contains n h.t (capParameter n r) := by
    rw [ht']; exact inside hn hu _
  have hc := components hn hu (capParameter n r)
  rw [show (0.011:ℝ) = h.e by linarith only [he]] at hc
  have hlow : atGrid (start n) ≤ 2*cos r^2-1 := by
    have hk := hK.1
    interval_cases n <;>
      norm_num [atGrid,start,data,data41,data42,data43,data44,data45,capParameter] at hk ⊢ <;>
      linarith only [hk]
  have hb' : u ∈ Icc (6:ℝ) 6.09 := by
    have a := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) n)
    exact ⟨by linarith only [hK.1,hb.1],by linarith only [hK.2,hb.2,a,show (n:ℝ) ≤ 45 by exact_mod_cast hu]⟩
  obtain ⟨σ,hs⟩ := rows hn hu hr hr'
  exact .initial (ChartEarly.step hc hi (by linarith only [hf] : h.ref.fSq h.Δ ≤ 0.306)
    hlow (charges hn hu ht' hb') ⟨le_rfl,le_rfl⟩ hs)

end ExitMesh

namespace Mesh41
open ExitMesh (radius)

theorem first {r : ℝ} (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (4803/800)) :
    ∃ h : Initial 41 r, h.t = 617/2000 ∧ h.gap ≤ 17/10000 ∧
      ∀ u ∈ Icc (capParameter 41 r) (capParameter 41 r+41*h.gap),
        ∀ ρ χ : ℝ, 0 ≤ ρ → ρ^2 ≤ 39 → ChartAssembly.Radius h u ρ χ (radius ρ) := by
  simpa only [site,Nat.cast_ofNat,show (41:ℝ)-2 = 39 by norm_num] using
    ExitMesh.first (by decide : 41 ≤ 41) (by decide) hK

end Mesh41
end SphericalCovering.ChartEarly.Concentration
