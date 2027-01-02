module

public import ChartHighRegularWindow
public import ChartHighRegularWindowPrice
public import ChartHighRegularScale
import all ChartJetWeights

@[expose] public section
namespace SphericalCovering.ChartHighRegularWindow
open ChartGaussian.Moments.Mass.Taylor ChartHighQuotient ChartQuotient Real
open ChartGaussian.Moments.Mass.Taylor.JetBall (one has_one)
open ChartHighRegular (scaling scaled link power modelPower power_has power_fits)

/-- A common positive multiplier flattens both laws on the same regular window.
It cancels exactly when each moment is divided by its zero-degree mass. -/
structure Flatten where
  exponent : ℕ
  slope : ℚ
  raw : ℕ → Bool → Model

namespace Flatten
variable (f : Flatten) (s : Window)

def multModel :=
  (Model.scalar (one.times (2^f.exponent))).mul (modelPower (Model.affine one (rat f.slope)) 8)

noncomputable def mult :=
  (Ball.scalar (2^f.exponent)).mul (power (Ball.affine 1 f.slope) 8)

lemma mult_fits : f.multModel.Fits f.mult := by
  have h (k : ℕ) : (one.times k).Has k := by simpa only [one_mul] using has_one.times k
  have hp := h (2^f.exponent)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hp
  exact (Model.scalar_at hp).mul (power_fits (Model.affine_at has_one (rat_at _)) 8)

lemma mult_at {z : ℝ} (hz : |z| ≤ 1) :
    f.mult.Has z (2^f.exponent*(1+f.slope*z)^8) :=
  (Ball.scalar_has _ _).mul (power_has hz (Ball.affine_has _ _ _) _) hz

def ratio (m : ℕ) :=
  let v := JetBall.Weights.invPi
  modelPower (Model.affine ((rat ((1-s.center)/2)).mul v) ((rat (-s.width/2)).mul v)) ((s.n-m)/2)

def normalize (m : ℕ) (j : Bool) :=
  let b := if j then (f.raw m true).sub ((Model.scalar (one.times m)).mul (f.raw m false))
    else f.raw m false
  (f.multModel.mul (ratio s m)).mul b

def site (s : Window) (N : ℕ) := s.width / Grid.radius N s.center

def conditions (N : ℕ) := decide (|f.slope| < 1 ∧ |site s N| < 1 ∧ 0 < Grid.radius N s.center)

def rows (s : Window) := (List.range 4).map fun k => s.n-2*k

def checkedRows (N d : ℕ) (starts : JetBall.Starts) (j : Bool) :=
  (rows s).all fun m => fitsRow N d m s.center s.width starts j (f.raw m j)

def checkedScale (j : Bool) :=
  (rows s).all fun m => ChartHighRegular.accepts (f.normalize s m j) (s.bank m j [])

variable {s f} {N d : ℕ} {starts : JetBall.Starts}

structure Verified (f : Flatten) (s : Window) (N d : ℕ) (starts : JetBall.Starts) : Prop where
  conditions : f.conditions s N = true
  raw : ∀ j, f.checkedRows s N d starts j = true
  normalized : ∀ j, f.checkedScale s j = true

lemma site_eq (h : 0 < Grid.radius N s.center) :
    (Grid.radius N s.center:ℝ)*(site s N:ℝ) = s.width := by
  rw [site,Rat.cast_div,mul_div_cancel₀ _ (Rat.cast_pos.mpr h).ne']

lemma ratio_fits (d : ℕ) (starts : JetBall.Starts) (h : 0 < Grid.radius N s.center) (m : ℕ) :
    (ratio s m).Fits (scaling (JetBall.panel N d s.center starts) (site s N) s.n m) := by
  apply power_fits
  apply Model.affine_at
  · have hv := (rat_at ((1-s.center)/2)).mul JetBall.Weights.invPi_mem
    push_cast at hv
    rw [show (1-(JetBall.panel N d s.center starts).c)/(2*π) = (1-(s.center:ℝ))/2*π⁻¹ by
      simp only [JetBall.panel]; ring]
    exact hv
  · have hv := (rat_at (-s.width/2)).mul JetBall.Weights.invPi_mem
    push_cast at hv
    simp only [JetBall.panel,site_eq h]
    rw [show -(s.width:ℝ)/(2*π) = -(s.width:ℝ)/2*π⁻¹ by ring]
    exact hv

lemma Verified.normalize_fits (h : f.Verified s N d starts) {m : ℕ} (hm : m ∈ rows s) (j : Bool) :
    (f.normalize s m j).Fits (scaled (JetBall.panel N d s.center starts) (site s N) s.n f.mult m j) := by
  have hpos := (of_decide_eq_true h.conditions).2.2
  have hv : (one.times m).Has m := by simpa only [one_mul] using has_one.times m
  have hr (j : Bool) := fitsRow_sound (N := N) (d := d) (m := m) (c := s.center)
    (w := s.width) (s := starts) (j := j) (u := f.raw m j) (List.all_eq_true.mp (h.raw j) m hm)
  apply (f.mult_fits.mul (ratio_fits d starts hpos m)).mul
  unfold site
  rw [Rat.cast_div]
  cases j
  · exact hr false
  · exact (hr true).sub ((Model.scalar_at hv).mul (hr false))

lemma ledger (h : f.Verified s N d starts) (chain : Chain s.n (JetBall.panel N d s.center starts)) :
    s.Ledger := by
  intro z hz
  obtain ⟨hs,ht,hr⟩ := of_decide_eq_true h.conditions
  have ht' : |(site s N:ℝ)| < 1 := by exact_mod_cast ht
  have hs' : |(f.slope:ℝ)| < 1 := by exact_mod_cast hs
  have hp : 0 < 1+(f.slope:ℝ)*z := by
    have hh : |(f.slope:ℝ)*z| < 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt hs'
    linarith only [(abs_lt.mp hh).1]
  have hv : 0 < (2:ℝ)^f.exponent*(1+f.slope*z)^8 := by positivity
  refine ChartHighRegular.ledger (n := s.n) (b := fun m j => s.table m j []) chain ⟨le_rfl,rfl⟩
    hz ht' ?_ hv (f.mult_at hz) ?_ ?_
  · intro m j
    exact div_nonneg (Nat.cast_nonneg _) JetBall.pos.le
  · intro m hm hlo he j x hx
    have hi : m ∈ rows s := List.mem_map.mpr ⟨(s.n-m)/2,List.mem_range.mpr (by omega),by omega⟩
    exact ChartHighRegular.accepts_sound hz (h.normalize_fits hi j) (s.table_fits m j [])
      (List.all_eq_true.mp (h.normalized j) m hi) hx
  · intro F hf
    rw [show ChartHighRegular.coord (JetBall.panel N d s.center starts) (site s N) z = s.atZ z by
      simp only [ChartHighRegular.coord,JetBall.panel,Window.atZ,← mul_assoc,site_eq hr]] at hf
    exact ⟨_,hf⟩

end Flatten
end SphericalCovering.ChartHighRegularWindow
