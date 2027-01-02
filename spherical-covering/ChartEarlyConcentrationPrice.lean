module

public import ChartEarlyConcentration
public import ChartEarlyConcentrationOdd
public import RegularMono

@[expose] public section
namespace SphericalCovering.ChartEarly.Concentration
open ChartGaussian.Moments.Mass ChartGaussian.Moments.Mass.Taylor
open ChartGaussian.Moments.Mass.Taylor.Grid ChartGaussian.Moments.Mass.Taylor.JetBall
open ChartConcentration Jet

/-! Finish the last two steps at the exact correlation of `K = 4803/800`.
Both layers of anchors are common to the lower rows of the same parity.
The two columns are evaluated separately to keep kernel reductions local. -/

namespace End
variable {N J n m : ℕ} {s : Starts}

def target (n : ℕ) : ℚ := (4803/800-1)/((n:ℚ)-1)

def offset (N n : ℕ) := (target n-center N 19)/radius N (center N 19)

def endpoint (N J : ℕ) (s : Starts) (n : ℕ) : Starts :=
  move N J (center N 19) (Jet.run N J 18 s 1) (offset N n)

def rangeTest (N n : ℕ) := decide
  (0 ≤ target n ∧ target n ≤ 34/100 ∧ 0 ≤ offset N n ∧ offset N n ≤ 27/100)

lemma endpoint_chain (hn : Root N) (ha : Active N m)
    (h : Chain m (panel N J (center N 18) s)) (hr : rangeTest N n = true) :
    Chain m (panel N J (target n) (endpoint N J s n)) := by
  obtain ⟨hl,hu,hz,hz'⟩ := of_decide_eq_true hr
  have prev := run_chain (k := 1) hn ha h (by decide)
  have hp := radius_pos hn (center_bounds hn (by decide : 19 ≤ 25)).1
  have he : target n = center N 19 + radius N (center N 19)*offset N n := by
    rw [offset,mul_div_cancel₀ _ hp.ne',add_sub_cancel]
  exact advance hn ha prev hl hu hz hz' he (fun _ _ _ => ⟨le_rfl,le_rfl⟩)

def den (s : Starts) (n : ℕ) (lo : ℕ) := let d := s false n
  decide (lo*(scale:ℤ) ≤ (d.mid-d.err)*10^35)

def num (s : Starts) (n : ℕ) (hi : ℕ) := let d := s true n
  decide ((d.mid+d.err)*10^35 ≤ hi*(scale:ℤ))

theorem price {lo hi : ℕ} {p : ℝ} (hn : 41 ≤ n) (ha : Active m n)
    (h : Chain m (panel N J (target n) s)) (hd : den s n lo = true) (hu : num s n hi = true)
    (hl : 0 < lo) (hp : 0 ≤ p) (hq : (hi:ℝ) ≤ p*lo) : regularPrice n (4803/800) ≤ p := by
  have hx := (has_iff.mp (at_center h ha false)).1
  have hy := (has_iff.mp (at_center h ha true)).2
  have hd' := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true hd)
  have hu' := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true hu)
  push_cast at hd' hu'
  change ((↑(s false n).mid:ℝ)-(s false n).err)/scale ≤ _ at hx
  change _ ≤ ((↑(s true n).mid:ℝ)+(s true n).err)/scale at hy
  rw [div_le_iff₀ pos] at hx
  rw [le_div_iff₀ pos] at hy
  have hx' : (lo:ℝ) ≤ X n false (target n)*10^35 := by
    apply le_of_mul_le_mul_right _ pos; linarith only [hx,hd']
  have hy' : X n true (target n)*10^35 ≤ hi := by
    apply le_of_mul_le_mul_right _ pos; linarith only [hy,hu']
  have hm : 0 < X n false (target n) := by linarith only [hx',show 0 < (lo:ℝ) by positivity]
  have hq' : X n true (target n)/X n false (target n) ≤ p := by
    rw [div_le_iff₀ hm]
    linarith only [hy'.trans (hq.trans (mul_le_mul_of_nonneg_left hx' hp))]
  have he : (target n:ℝ) = (4803/800-1)/((n:ℝ)-1) := by norm_num [target]
  have hf : 0 < factor n (target n) := by
    have hd : 0 < 1-(target n:ℝ) := by
      have hn' : (41:ℝ) ≤ n := by exact_mod_cast hn
      rw [he,sub_pos,div_lt_one (by linarith)]
      linarith
    unfold factor
    positivity
  have h₀ : 0 < rawMass n false (target n) := by
    simp only [X,link,Bool.false_eq_true,ite_false,add_zero] at hm
    exact pos_of_mul_pos_right hm hf.le
  refine le_trans (le_of_eq ?_) hq'
  change (n:ℝ)+rawMass n true ((4803/800-1)/((n:ℝ)-1)) /
    rawMass n false ((4803/800-1)/((n:ℝ)-1)) = _
  rw [← he]
  simp only [X,link,ite_true,Bool.false_eq_true,ite_false,add_zero]
  field_simp
  ring

end End
open End

abbrev oddEndpoint := endpoint 365 74 (load Odd.q18 Odd.n18)

theorem odd_chain {n : ℕ} (h : rangeTest 365 n = true) :
    Chain 45 (panel 365 74 (End.target n) (oddEndpoint n)) :=
  endpoint_chain ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ Odd.stage18 h

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-- True normalized price at the right endpoint, including the error of
all twenty shifts from the orthogonal initial conditions. -/
theorem price41 : regularPrice 41 (4803/800) ≤ 17557/10 := by
  exact End.price (lo := 1637040000) (hi := 2874053390000) (by decide) ⟨by decide,by decide⟩
    (odd_chain (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide) (by norm_num) (by norm_num)

/-- A closed interval extending beyond the initial exterior comparison.
All numerical data, including the regular price, are kernel checked. -/
theorem initial41 {r : ℝ} (hK : capParameter 41 r ∈ Set.Icc (2401/400:ℝ) (4803/800)) :
    ∃ z : Initial 41 r, z.t = 617/2000 ∧ z.Δ = 3/20 ∧ z.e = 11/1000 ∧
      z.ref.fSq z.Δ ≤ 3/10 ∧ z.gap ≤ 17/10000 := by
  have hp := (regularPrice_strictMonoOn (by decide : 3 ≤ 41)).monotoneOn
    (show capParameter 41 r ∈ Set.Ioo (0:ℝ) (41:ℕ) by
      norm_num; constructor <;> linarith only [hK.1,hK.2])
    (show 4803/800 ∈ Set.Ioo (0:ℝ) (41:ℕ) by norm_num) hK.2
  have hl : val join41.K ≤ capParameter 41 r := by
    norm_num [val,join41,FixedBox.S]; exact hK.1
  have hu : regularPrice 41 (capParameter 41 r) ≤ val join41.price := by
    norm_num [val,join41,FixedBox.S]; exact hp.trans price41
  simpa only [show join41.t = 617/2000 by norm_num [Cell.t,join41],
    show val join41.delta = 3/20 by norm_num [val,join41,FixedBox.S],
    show val join41.error = 11/1000 by norm_num [val,join41,FixedBox.S],
    show val join41.drift = 17/10000 by norm_num [val,join41,FixedBox.S],
    show (2:ℝ)*(3/20) = 3/10 by norm_num] using initial join41_pass hl hu

end SphericalCovering.ChartEarly.Concentration
