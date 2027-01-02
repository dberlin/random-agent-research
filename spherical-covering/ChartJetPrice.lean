module

public import ChartJetPanel
public import ChartQuotient

@[expose] public section
namespace SphericalCovering.ChartGaussian.Moments.Mass.Taylor.JetBall
open SphericalCovering.ChartGaussian.Moments.Mass.Taylor.Grid
open ChartQuotient

/-- Clipping or bisecting a chart changes its centre. Pick the last
shared panel lying to its left rather than shifting a branch backwards. -/
def previous (N : ℕ) (c : ℚ) := Nat.findGreatest (fun j => center N j ≤ c) 25

def distance (N : ℕ) (c : ℚ) :=
  let a := center N (previous N c)
  (c-a)/radius N a

variable {N J n : ℕ} {c w : ℚ}

lemma previous_le (N : ℕ) (c : ℚ) : previous N c ≤ 25 := Nat.findGreatest_le _

lemma before (hc : 0 ≤ c) : center N (previous N c) ≤ c :=
  Nat.findGreatest_spec (P := fun j => center N j ≤ c) (Nat.zero_le 25) (by rw [center_zero]; exact hc)

lemma after (hN : Root N) (hc : c ≤ 34/100) : c < center N (previous N c+1) := by
  by_cases h : previous N c + 1 ≤ 25
  · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => center N j ≤ c)
      (Nat.lt_succ_self (previous N c)) h)
  rw [show previous N c+1 = 26 by have := previous_le N c; omega]
  apply lt_of_le_of_lt hc
  have h₀ : (364:ℚ) ≤ N := by exact_mod_cast hN.1
  have h₁ : (N:ℚ) ≤ 365 := by exact_mod_cast hN.2
  rw [center,lt_div_iff₀ (by linarith : 0 < (N:ℚ)-1)]
  norm_num
  linarith

lemma distance_bound (hN : Root N) (hc : 0 ≤ c) (hc' : c ≤ 34/100) :
    0 ≤ distance N c ∧ distance N c ≤ 27/100 := by
  have hp := radius_pos hN (center_bounds hN (previous_le N c)).1
  have h := after hN hc'
  rw [center_succ] at h
  exact ⟨div_nonneg (sub_nonneg.mpr (before hc)) hp.le,
    (div_le_iff₀ hp).mpr (by linarith)⟩

def shifted (N J : ℕ) (c : ℚ) :=
  move N J (center N (previous N c)) (trunk N J (previous N c)) (distance N c)

lemma shifted_chain (hN : Root N) (hc : 0 ≤ c) (hc' : c ≤ 34/100) (d : ℕ) :
    Chain N (panel N d c (shifted N J c)) := by
  have hp := radius_pos hN (center_bounds hN (previous_le N c)).1
  obtain ⟨hl,hu⟩ := distance_bound hN hc hc'
  unfold shifted
  apply step_chain hN (trunk_chain hN (previous_le N c)) hc hc' hl hu
  simp only [distance,mul_div_cancel₀ _ hp.ne',add_sub_cancel]

/-- The common jet uses the same order as the shared chart generator.
The final, shorter price polynomial may have any order. -/
def sharedOrder (N : ℕ) := 4*N+100

def parityRoot (n : ℕ) := 364+n%2

/-- The chart radius uses the common parity root. The chain only has to
reach the dimension being priced, so intermediate shifts may be replaced
by checked enclosures instead of reducing the entire shared expansion. -/
structure PricePath (n d : ℕ) (c : ℚ) where
  starts : Starts
  level : ℕ
  active : Active level n
  chain : Chain level (panel (parityRoot n) d c starts)

def PricePath.shared (hn : n ≤ 365) (hc : 0 ≤ c) (hc' : c ≤ 34/100) (d : ℕ) :
    PricePath n d c where
  starts := shifted (parityRoot n) (sharedOrder (parityRoot n)) c
  level := parityRoot n
  active := by unfold Active parityRoot; omega
  chain := shifted_chain (by unfold Root parityRoot; omega) hc hc' d

noncomputable def price {d : ℕ} (path : PricePath n d c) (w : ℚ) : Price n :=
  ⟨panel (parityRoot n) d c path.starts,(w:ℝ)/(radius (parityRoot n) c:ℝ)⟩

noncomputable def midK (n : ℕ) (c : ℚ) : ℝ := 1+((n:ℝ)-1)*c
noncomputable def widthK (n : ℕ) (w : ℚ) : ℝ := ((n:ℝ)-1)*w

theorem price_ready (hu : n ≤ 365) (hn : 2 ≤ n)
    (hc : 0 ≤ c) (hc' : c ≤ 34/100) (hw : |w| ≤ 2/1000) {d : ℕ} (path : PricePath n d c) :
    (price path w).Ready path.level (midK n c) (widthK n w) := by
  let N := parityRoot n
  have hN : Root N := by unfold Root N parityRoot; omega
  have hr := radius_pos hN hc
  have hr' := Rat.cast_pos (K := ℝ) |>.mpr hr
  have hn₀ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (n:ℝ) ≤ 365 := by exact_mod_cast hu
  have hpos : 0 < (n:ℝ)-1 := by linarith
  have h₀ : (0:ℝ) ≤ c := Rat.cast_nonneg.mpr hc
  have h₁ : (c:ℝ) ≤ 34/100 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using Rat.cast_le (K := ℝ) |>.mpr hc'
  have h₂ : |(w:ℝ)| ≤ 2/1000 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_abs] using Rat.cast_le (K := ℝ) |>.mpr hw
  have h₃ : (2:ℚ)/1000 < radius N c := by
    have hn₂ : (N:ℚ) ≤ 365 := by exact_mod_cast hN.2
    have hn₃ : (364:ℚ) ≤ N := by exact_mod_cast hN.1
    have := one_div_le_one_div_of_le (show 0 < (N:ℚ)-1 by linarith) (show (N:ℚ)-1 ≤ 364 by linarith)
    unfold radius
    linarith
  have hl := mul_le_mul_of_nonneg_left h₂ hpos.le
  refine ⟨path.chain,path.active,?_,?_,?_,?_,?_,?_⟩
  · change (c:ℝ) = (midK n c-1)/((n:ℝ)-1)
    rw [midK,add_sub_cancel_left,mul_div_cancel_left₀ _ hpos.ne']
  · change (radius N c:ℝ)*((w:ℝ)/radius N c) = widthK n w/((n:ℝ)-1)
    rw [widthK,mul_div_cancel₀ _ hr'.ne',mul_div_cancel_left₀ _ hpos.ne']
  · change |(w:ℝ)/radius N c| < 1
    rw [abs_div,abs_of_pos hr',div_lt_one hr']
    simpa only [Rat.cast_abs] using Rat.cast_lt (K := ℝ) |>.mpr (hw.trans_lt h₃)
  · intro j
    change (↑(column N d c (path.starts j) n).max:ℝ)/scale ≥ 0
    positivity
  · rw [midK,widthK,abs_mul,abs_of_pos hpos]
    linarith only [hl,hn₁,mul_nonneg hpos.le h₀]
  · rw [midK,widthK,abs_mul,abs_of_pos hpos]
    linarith only [hl,hn₀,mul_le_mul_of_nonneg_left h₁ hpos.le]

/-- Rational correlation coordinates for a clipped cell. The cap series
has its own expansion point and linear displacement, independent of the
orthant price series. -/
structure CellData (n : ℕ) where
  center : ℚ
  half : ℚ
  order : ℕ
  path : PricePath n order center
  c : ℝ
  v : ℝ
  nonneg : 0 ≤ center
  upper : center ≤ 34/100
  width : |half| ≤ 2/1000
  cap : ChartSeries.Test n c v

noncomputable def CellData.input (a : CellData n) : Input n :=
  ⟨a.c,a.v,midK n a.center,widthK n a.half,price a.path a.half⟩

theorem CellData.ready (a : CellData n) (hn : n ≤ 365) : a.input.Ready a.path.level := by
  have hd := a.cap.dim
  exact ⟨a.cap,price_ready hn (by omega) a.nonneg a.upper a.width a.path⟩

end SphericalCovering.ChartGaussian.Moments.Mass.Taylor.JetBall
