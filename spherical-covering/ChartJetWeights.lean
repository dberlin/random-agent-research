module

public import ChartJetTypes
public import ChartPanels
public import ChartPi

@[expose] public section
namespace SphericalCovering.ChartGaussian.Moments.Mass.Taylor.JetBall
open Real

/-! # Enclosing the three Schläfli weights

The slopes are rational. Only the coupling needs a transcendental constant;
round its rational factor once, then multiply by the shared reciprocal of π. -/

namespace Weights

def invMid : ℕ := scale*scale/(ChartPi.numerator+1)
def invPi : JetBall := ⟨invMid,2⟩

private lemma invPi_mem : invPi.Has π⁻¹ := by
  have hp := ChartPi.bound
  have hs : (scale:ℝ) = (2:ℝ)^2304 := by rw [scale, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hs, div_le_iff₀ pos, le_div_iff₀ pos] at hp
  have hl : invMid*(ChartPi.numerator+1) ≤ scale*scale := by decide +kernel
  have hu : scale*scale ≤ (invMid+2)*ChartPi.numerator := by decide +kernel
  have hl' := Nat.cast_le (α := ℝ) |>.mpr hl
  have hu' := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast at hl' hu'
  have lo := (mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (α := ℝ) invMid)).trans hl'
  have hi := hu'.trans (mul_le_mul_of_nonneg_left hp.1 (by positivity))
  simp only [JetBall.Has, invPi, Int.cast_natCast, Nat.cast_ofNat, ← div_eq_mul_inv, abs_le]
  have h₁ : (invMid:ℝ) ≤ (scale:ℝ)/π := by
    rw [le_div_iff₀ pi_pos]
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc]
    exact lo
  have h₂ : (scale:ℝ)/π ≤ (invMid:ℝ)+2 := by
    rw [div_le_iff₀ pi_pos]
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc ((invMid:ℝ)+2)]
    exact hi
  constructor <;> linarith only [h₁, h₂]

def ofRat (x : ℚ) := fraction x.num x.den

private lemma ofRat_mem (x : ℚ) : (ofRat x).Has (x:ℝ) := by
  rw [Rat.cast_def]
  exact has_fraction x.num x.den_pos

def base (m : ℕ) (c : ℚ) := 1+((m:ℚ)-1)*c

def slopeBall (m : ℕ) (c r : ℚ) := ofRat (((m:ℚ)-1)*r/base m c)

private lemma slope_mem (m : ℕ) (c r : ℚ) :
    (slopeBall m c r).Has (((m:ℝ)-1)*r/B m c) := by
  simpa only [slopeBall, base, B, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast,
    Rat.cast_add, Rat.cast_one] using ofRat_mem (((m:ℚ)-1)*r/base m c)

end Weights

open Weights

def weights (N m : ℕ) (c : ℚ) : Weights :=
  let r := Grid.radius N c
  ⟨slopeBall m c r, if m < 2 then zero else slopeBall (m-1) c r,
    if m < 2 then zero else
      (ofRat ((m:ℚ)*(m-1)*r/(4*base m c*base (m-1) c))).mul invPi⟩

variable {N m : ℕ} {c : ℚ}

theorem weights_mem (_hN : Grid.Root N) (_hc : 0 ≤ c) (_hc' : c ≤ 34/100) (_hm : m ≤ N) :
    (weights N m c).Has (row m c (Grid.radius N c)) := by
  let r := Grid.radius N c
  refine ⟨slope_mem m c r, ?_, ?_⟩
  · simp only [weights, row]
    split
    · exact has_zero
    · have h := slope_mem (m-1) c r
      rw [Nat.cast_sub (by omega), Nat.cast_one, show (m:ℝ)-1-1 = m-2 by ring] at h
      exact h
  · simp only [weights, row]
    split
    · exact has_zero
    · have h := (ofRat_mem ((m:ℚ)*(m-1)*r/(4*base m c*base (m-1) c))).mul invPi_mem
      simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one,
        Rat.cast_ofNat, show ∀ i, (base i c : ℝ) = B i c by intro i; simp [base, B]] at h
      convert h using 1
      dsimp only [r]
      ring

/-- Outward absolute bound in units of `1/scale`. -/
def mag (a : JetBall) := a.mid.natAbs + a.err

lemma mag_le {a : JetBall} {x : ℝ} (h : a.Has x) : |x| ≤ (a.mag:ℝ)/scale := by
  rw [le_div_iff₀ pos, mul_comm, ← abs_of_pos pos, ← abs_mul]
  simp only [mag, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  have hi := abs_add_le (a.mid:ℝ) ((scale:ℝ)*x-a.mid)
  rw [add_sub_cancel] at hi
  exact hi.trans (add_le_add le_rfl h)

/-- All slopes, including the exceptional negative one in dimension zero,
are bounded by `4/5` before rounding. -/
private lemma slope_bound (hN : Grid.Root N) (hc : 0 ≤ c) (hc' : c ≤ 34/100) (hm : m ≤ N) :
    |((m:ℚ)-1)*Grid.radius N c/base m c| ≤ 4/5 := by
  have hn : (364:ℚ) ≤ N := by exact_mod_cast hN.1
  have hp : (0:ℚ) < N-1 := by linarith
  have hr := Grid.radius_pos hN hc
  by_cases hz : m = 0
  · have hu : 1/((N:ℚ)-1) ≤ 1/363 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    simp only [hz, base, Nat.cast_zero, zero_sub, neg_one_mul, ← sub_eq_add_neg,
      abs_div, abs_neg, abs_of_pos hr, abs_of_pos (by linarith : 0 < 1-c),
      div_le_iff₀ (by linarith : 0 < 1-c)]
    unfold Grid.radius
    linarith
  have hm' : 0 ≤ (m:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
  have hb : 0 < base m c := by unfold base; positivity
  have he : ((m:ℚ)-1)*(1/(N-1)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_one hp]
    exact sub_le_sub_right (by exact_mod_cast hm) _
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hb]
  unfold base Grid.radius
  linarith only [he]

private lemma slope_small (hN : Grid.Root N) (hc : 0 ≤ c) (hc' : c ≤ 34/100) (hm : m ≤ N) :
    (slopeBall m c (Grid.radius N c)).mag < scale := by
  let q := ((m:ℚ)-1)*Grid.radius N c/base m c
  have hq' : |q| ≤ 4/5 := slope_bound hN hc hc' hm
  have hq : |(q:ℝ)| ≤ 4/5 := by simpa using (Rat.cast_le (K := ℝ)).mpr hq'
  have hs : (10:ℝ) < scale := by exact_mod_cast (show 10 < scale by decide +kernel)
  have hh := ofRat_mem q
  have h := abs_add_le ((scale:ℝ)*q) ((ofRat q).mid-(scale:ℝ)*q)
  rw [add_sub_cancel, abs_sub_comm, abs_mul, abs_of_pos pos] at h
  have k := h.trans (add_le_add (mul_le_mul_of_nonneg_left hq pos.le) hh)
  change (ofRat q).mag < scale
  rw [← Nat.cast_lt (α := ℝ), mag, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  rw [show (ofRat q).err = 1 from rfl, Nat.cast_one] at k ⊢
  linarith only [k, hs]

/-- `Y` and `L` are the starting and preceding bounds, both in units of
`1/scale`. The extra unit rounds the quotient strictly upwards. -/
def Weights.major (u : Weights) (Y L : ℕ) : ℕ :=
  max Y (u.w.mag*L*scale/((scale-u.b.mag)*(scale-u.g.mag))+1)

private lemma major_of_has {u : Weights} {p : Row} (h : u.Has p)
    (hb : u.b.mag < scale) (hg : u.g.mag < scale) (Y L : ℕ) :
    p.Major ((L:ℝ)/scale) ((u.major Y L:ℝ)/scale) := by
  let d := (scale-u.b.mag)*(scale-u.g.mag)
  have hd : 0 < d := Nat.mul_pos (Nat.sub_pos_of_lt hb) (Nat.sub_pos_of_lt hg)
  have hn : u.w.mag*L*scale ≤ u.major Y L*d := by
    apply ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (u.w.mag*L*scale/d))).le.trans
    exact Nat.mul_le_mul_right _ (le_max_right _ _)
  have hr := Nat.cast_le (α := ℝ) |>.mpr hn
  unfold d at hr
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hb.le,
    Nat.cast_sub hg.le] at hr
  have hs := pos
  have hb' : 0 ≤ 1-(u.b.mag:ℝ)/scale := sub_nonneg.mpr ((div_le_one pos).mpr
    (by exact_mod_cast hb.le))
  have hg' : 0 ≤ 1-(u.g.mag:ℝ)/scale := sub_nonneg.mpr ((div_le_one pos).mpr
    (by exact_mod_cast hg.le))
  refine ⟨by positivity, by positivity, ?_⟩
  calc
    |p.w| * ((L:ℝ)/scale) ≤ (u.w.mag:ℝ)/scale * (L/scale) := by
      exact mul_le_mul_of_nonneg_right (mag_le h.w) (by positivity)
    _ ≤ (1-(u.b.mag:ℝ)/scale)*(1-(u.g.mag:ℝ)/scale)*((u.major Y L:ℝ)/scale) := by
      field_simp
      linarith only [hr]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (sub_le_sub_left (mag_le h.b) _) (sub_le_sub_left (mag_le h.g) _)
        hg' (hb'.trans (sub_le_sub_left (mag_le h.b) _))) (by positivity)

theorem weights_major (hN : Grid.Root N) (hc : 0 ≤ c) (hc' : c ≤ 34/100) (hm : m ≤ N)
    (Y L : ℕ) : let M := (weights N m c).major Y L
    Y ≤ M ∧ (row m c (Grid.radius N c)).Major ((L:ℝ)/scale) ((M:ℝ)/scale) := by
  refine ⟨le_max_left _ _, major_of_has (weights_mem hN hc hc' hm)
    (slope_small hN hc hc' hm) ?_ Y L⟩
  simp only [weights]
  split
  · exact scale_pos
  · exact slope_small hN hc hc' (by omega)

end SphericalCovering.ChartGaussian.Moments.Mass.Taylor.JetBall
