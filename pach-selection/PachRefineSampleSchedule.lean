module

public import PachRefineSampleTrim
public import PachRefineSlice
public import PachRefineSampleLog
public import PachTrimSchedule

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open MeasureTheory Real Filter

def shrink (x : ℝ) := exp (-(x^(-(1/8):ℝ)))
def width (x : ℝ) := shrink x*(4*log x)/x
def ceiling (x : ℝ) := shrink x/x
def volumeFloor (k : ℕ) := shrink (k+1:ℕ)^k/(2*(k.factorial:ℝ))

structure ShiftSchedule (k : ℕ) : Prop where
  hb : 0 < ceiling (k+1:ℕ)
  gap : ceiling (k+1:ℕ) < width (k+1:ℕ)
  upper : width (k+1:ℕ) ≤ 4*log (k+1:ℕ)/(k+1:ℕ)
  cap : width (k+1:ℕ) ≤ 1
  pos : 0 < volumeFloor k
  volumeLower : ∀ i : Fin (k+1), volumeFloor k ≤
    volume.real (domain i (ceiling (k+1:ℕ)) (width (k+1:ℕ)))
  trim : Trim (k+1) (width (k+1:ℕ)) (ceiling (k+1:ℕ)) (((k+1:ℕ):ℝ)^(-(5/4):ℝ))
    (((k+1:ℕ):ℝ)^(-3:ℤ)) (((k+1:ℕ):ℝ)^(-7:ℤ))

lemma shift_schedule : ∀ᶠ k : ℕ in atTop, ShiftSchedule k := by
  filter_upwards [eventually_trim_schedule] with k h
  let d := (k:ℝ)+1
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨hl,hu,tail,bp,bu,nn,cn,tn,small,gap,mean,prob,charge⟩ := h
  have le : width d ≤ 4*log d/d := div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (zero_lt_one.trans hl).le bu) dp.le
  have all : d*(1/(2*d)+3*d^(-7:ℤ)) < 1 := by
    refine lt_of_le_of_lt ?_ charge
    exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl) dp.le
  have vp : 0 < volumeFloor k := by unfold volumeFloor shrink; positivity
  refine ⟨?_,?_,?_,?_,vp,?_,?_⟩
  · rw [Nat.cast_add_one]; exact div_pos bp dp
  · rw [Nat.cast_add_one]; exact div_lt_div_of_pos_right (lt_mul_of_one_lt_right bp hl) dp
  · rw [Nat.cast_add_one]; exact le
  · rw [Nat.cast_add_one]; exact le.trans ((div_le_one dp).mpr hu)
  · intro i
    rw [volumeFloor,Nat.cast_add_one]
    exact domain_volume i bp hu tail
  rw [Nat.cast_add_one]
  refine ⟨nn,cn,tn,?_,?_,?_,?_,?_⟩
  · rw [Nat.cast_add_one]; exact small
  · rw [Nat.cast_add_one]; exact gap
  · rw [Nat.cast_add_one]; exact mean
  · rw [Nat.cast_add_one]; exact prob
  rw [Nat.cast_add_one]; exact all

structure PowerSchedule (d : ℕ) (e c : ℝ) : Prop where
  large : 16 ≤ d
  hx : 1 ≤ log d
  absorb : 4*logPrice d ≤ (d:ℝ)^(e/5)
  small : 4*(d:ℝ)^(-2/5:ℝ) ≤ 1
  rise : 1/4 ≤ c*log (1/(4*(d:ℝ)^(-2/5:ℝ)))

lemma power_schedule {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, PowerSchedule d e c := by
  filter_upwards [eventually_ge_atTop 16,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (log_price_eventually (show 0 < e/5 by positivity)),
    tendsto_natCast_atTop_atTop.eventually (narrow_log_eventually hc)] with d hd hx hp h
  exact ⟨hd,hx,hp,h.1,h.2⟩

end PachSelection.Refine
