module

public import ChartMiddleBlock
public import ChartHighTree
public import ChartEarlyConcentration

@[expose] public section
namespace SphericalCovering.ChartMiddle.Block
open Real Set ChartGaussian.TestData ChartQuotient.Input ChartConcentration ChartFixed
open ChartHighTree ChartDerivBox ChartAdaptive ChartMesh ChartEarly.Concentration
open FixedBox (nat point nat_at point_at)

structure Site where
  num : ℕ
  h : FixedBox
  ell : FixedBox
  mult : FixedBox
  gap : FixedBox
  ref : ChartDerivBox.Four FixedBox
  plan : Plan (-2494) 3584

namespace Site
variable (s : Site)

def cell : Cell := ⟨s.num,0,0,225000000000,8800000000,2000000000⟩
noncomputable abbrev t := s.cell.t

def frame : Frame :=
  let lo := s.num*4096/2000
  ⟨s.h,s.ell,s.mult,s.gap,s.ref,⟨790000000000,830000000000,true⟩,lo,lo+1⟩

def encloses (A B : FixedBox) :=
  ChartEarly.Concentration.le (point B.lo) A && ChartEarly.Concentration.le A (point B.hi)

lemma mem {A B : FixedBox} {x : ℝ} (h : A.Contains x) (test : encloses A B = true) :
    (box B).Contains x := by
  rw [encloses,Bool.and_eq_true] at test
  exact ⟨le_sound test.1 (point_at _) h,le_sound test.2 h (point_at _)⟩

def checkRef :=
  let p := s.cell
  let v := (p.H 46).mul ((p.gap 46).div ((nat 1).sub p.c.sq))
  decide (s.num < 2000 ∧ 0 < s.gap.hi) && ChartFixed.valid 46 2000 s.num && (p.tail 46).ok &&
  encloses (p.h 46) s.h && encloses (p.H 46) s.ref.H && encloses (p.ell 46) s.ell &&
  encloses (p.gap 46) s.gap && encloses (p.C 46) s.mult && encloses (v.div (p.h 46)) s.ref.line &&
  encloses (((nat 1).div (nat 46)).sub v) s.ref.k₁ &&
  encloses (((nat 1).div (nat 46)).sub ((p.H 46).mul (p.ell 46))) s.ref.k₂

noncomputable def hull (K : ℝ) : Hull :=
  ⟨box s.h,box s.ref.H,box s.ell,box s.gap,box s.mult,
   box s.ref.line,box s.ref.k₁,box s.ref.k₂,
   ⟨exitPsi 46 s.t,exitPsi 46 s.t⟩,⟨budget 46 s.t K,budget 46 s.t K⟩⟩

structure Facts : Prop where
  gapPos : 0 < s.gap.hi
  range : s.t ∈ Ico (0:ℝ) 1
  h : (s.cell.h 46).Contains (exitH 45 s.t)
  H : (s.cell.H 46).Contains (exitH 46 s.t)
  gap : (s.cell.gap 46).Contains (exitH 45 s.t-s.t)
  ell : (s.cell.ell 46).Contains (exitEll 46 s.t)
  slope : (s.cell.slope 46).Contains (exitSlope 46 s.t)
  mult : (s.cell.C 46).Contains (multiplier 46 s.t)
  tail : (box (s.cell.tail 46)).Contains ((exitPsi 46 s.t)⁻¹)
  inside : ∀ K, (s.hull K).Contains 46 s.t K

set_option maxHeartbeats 900000

theorem facts (hc : s.checkRef = true) : s.Facts := by
  simp only [checkRef,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm,hv⟩,ht⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩ := hc
  obtain ⟨hm,hg₀⟩ := hm
  have hr : s.t ∈ Ico (0:ℝ) 1 := by
    change (s.num:ℝ)/2000 ∈ Ico (0:ℝ) 1
    exact ⟨by positivity,(div_lt_iff₀ (by norm_num)).mpr (by rw [one_mul]; exact_mod_cast hm)⟩
  have hi : s.t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hr.1],hr.2⟩
  have hh : (s.cell.h 46).Contains (exitH 45 s.t) := by
    have h := (ChartFixed.pair hv).1
    norm_num at h
    exact fun _ => h.mean hi
  have hH : (s.cell.H 46).Contains (exitH 46 s.t) := by
    have h := (ChartFixed.pair hv).2
    norm_num at h
    exact fun _ => h.mean hi
  have h₀ : (mean 45 2000 0).Contains (exitH 45 0) := by
    have h := (ChartFixed.pair (by decide +kernel : ChartFixed.valid 46 2000 0 = true)).1
    norm_num at h
    exact fun _ => h.mean (by norm_num)
  have hx : s.cell.c.Contains s.t := by
    simpa only [Cell.c,t,Cell.t,Int.cast_natCast,Nat.cast_ofNat] using grid_at 2000 s.cell.site
  have he : (s.cell.ell 46).Contains (exitEll 46 s.t) :=
    hh.mul (one.sub (((((nat_at 46).sub one).div (nat_at 46)).mul hx).div hH))
  have hg := hh.sub hx
  have hs : (s.cell.slope 46).Contains (exitSlope 46 s.t) :=
    ((one.div (nat_at 46)).sub (hH.mul he)).div (hH.mul hg)
  have hm : (s.cell.C 46).Contains (multiplier 46 s.t) := one.div (hg.mul (he.add (hh.mul hs)))
  have hv := hH.mul (hg.div (one.sub hx.sq))
  have hp : (s.cell.tail 46).Contains ((exitPsi 46 s.t)⁻¹) := by
    rw [psi_inv (by decide) hr]
    exact ((pow_at (one.sub hx.sq).sqrt _).mul h₀).div (two.mul hh)
  exact ⟨hg₀,hr,hh,hH,hg,he,hs,hm,hp ht,fun K => ⟨mem hh h₁,mem hH h₂,mem he h₃,mem hg h₄,
    mem hm h₅,mem (hv.div hh) h₆,mem ((one.div (nat_at 46)).sub hv) h₇,
    mem ((one.div (nat_at 46)).sub (hH.mul he)) h₈,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩⟩

lemma fits (hf : s.Facts) (K : ℝ) : Fits s.frame (s.hull K) (band 46 9 10.1) s.t s.t := by
  have h := hf.inside K
  have hg : 0 < (s.hull K).gap.hi := div_pos (by exact_mod_cast hf.gapPos) (by norm_num [FixedBox.S])
  have hl : (s.frame.lo:ℝ)*2000 ≤ s.num*4096 := by
    unfold frame; dsimp only
    exact_mod_cast (show s.num*4096/2000*2000 ≤ s.num*4096 by omega)
  have hu : (s.num:ℝ)*4096 ≤ s.frame.hi*2000 := by
    unfold frame; dsimp only
    exact_mod_cast (show s.num*4096 ≤ (s.num*4096/2000+1)*2000 by omega)
  refine ⟨spans_of_order (h.h.1.trans h.h.2),spans_of_order (h.ell.1.trans h.ell.2),
    spans_of_order (h.mult.1.trans h.mult.2),(spans_of_order (h.gap.1.trans h.gap.2)).hi,hg,
    ⟨spans_of_order (h.H.1.trans h.H.2),spans_of_order (h.line.1.trans h.line.2),
    spans_of_order (h.k₁.1.trans h.k₁.2),spans_of_order (h.k₂.1.trans h.k₂.2)⟩,?_,?_,?_⟩
  · constructor <;> norm_num [frame,FixedBox.Contains,FixedBox.S,band,ChartRefine.mu]
  · norm_num [grid,t,Cell.t,cell]; linarith only [hl]
  · norm_num [grid,t,Cell.t,cell]; linarith only [hu]

end Site
end SphericalCovering.ChartMiddle.Block
