module

public import AngularFamilyShortStencil
public import AngularFamilyDividedSparse
public import AngularFamilyDividedReduction

/-! The radial allowances below are in millionths of the *two-step
residual*, not of the quotient. The last four entries pay for the
outgoing shifted ticks. The totals and each signed row are independent
integer checks; no rounding statement is assumed about the input. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short
open Divided Dot Power Finset

def tally (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => tally f i + f i

private theorem tally_eq (f : ℕ → ℤ) (n : ℕ) : (tally f n:ℝ) = ∑ i ∈ range n, (f i:ℝ) := by
  induction n with
  | zero => simp [tally]
  | succ i ih => rw [tally,Int.cast_add,ih,sum_range_succ]

def paymentD (a : ℕ) : ℤ := 100 +
  if a < 77 then
    ([0,0,0,0,1,1,3,6,12,22,38,63,101,175,379,998,2574,5566,9539,12690,12884,9741,
      5434,3397,5386,8845,14727,26761,37139,66396,64278,39443,36100,18640,9745,4772,
      2310,1107,526,248,116,54,25,12] : List ℤ)[a]?.getD 0
  else ([286809,149007,71749,36987] : List ℤ)[a-77]?.getD 0

def paymentE (a : ℕ) : ℤ := 100 +
  if a < 77 then
    ([0,0,0,0,0,0,1,1,3,5,8,14,23,40,86,231,629,1462,2751,4171,5155,5313,4734,
      3805,3068,3026,4179,6960,9264,16542,17538,9129,4461,2017,891,393,173,76,33,
      15,6,3,1,1] : List ℤ)[a]?.getD 0
  else ([11663,5985] : List ℤ)[a-77]?.getD 0

private theorem payments : tally paymentD 81 ≤ 1000000 ∧ tally paymentE 81 ≤ 140000 :=
  by decide +kernel

/-- The unit of account contains both integer scales, including the one
from the projected parameter polynomial. -/
def test (rows : Rows) (bits : ℕ) (scale pay : ℤ) (a : ℕ) : Bool :=
  decide (1000000*tally (fun j => cost (rows a j)) (width a) ≤ pay*(2^bits*denominator*scale))

def scanD (s : Samples) (bits : ℕ) (t : Mid.Powers) (a : ℕ) : Bool :=
  test (stencilD (fastDRow s bits) bits t) bits (100000000*(50*base)) (paymentD a) a

def scanE (s : Samples) (bits : ℕ) (t : Mid.Powers) (a : ℕ) : Bool :=
  test (stencilE (fastERow s) bits t) bits (10000*(50*base)) (paymentE a) a

/-- A contiguous range of radial indices shares one coefficient cache.
Taking count=1 supports isolated checks and small-memory replays. -/
def scan (d e : Mid.Powers) (bits start count : ℕ) : Bool :=
  let s := fastSamples bits
  (List.range count).all fun k => scanD s bits d (start+k) && scanE s bits e (start+k)

noncomputable section
variable {p : Tensor} {a bits start count : ℕ} {d e : Mid.Powers}

def amount (p : Tensor) (a : ℕ) :=
  ∑ j ∈ range (width a), ∑ l ∈ range 54, |p l a j|

private lemma test_sound {v : Rows} {scale pay : ℤ} (h : Encloses bits scale p v)
    (hs : 0 < scale) (hc : test v bits scale pay a = true) :
    1000000 * amount p a ≤ (pay:ℝ) := by
  have hd : (0:ℝ) < denominator := by exact_mod_cast denominator_pos
  have ht : (0:ℝ) < scale := by exact_mod_cast hs
  have hq : 1000000 * (tally (fun j => cost (v a j)) (width a):ℝ) ≤
      (pay:ℝ) * (2^bits*denominator*scale) := by exact_mod_cast of_decide_eq_true hc
  rw [tally_eq] at hq
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^bits*denominator*scale by positivity)
  rw [mul_assoc,mul_comm (amount _ _),amount,mul_sum]
  exact le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => cost_bound h hs.le a j)
    (by norm_num)) hq

/-- An individual checked radial index, usable irrespective of the
working precision or the size of the batch in which it was proved. -/
def Paid (d e : Mid.Powers) (a : ℕ) : Prop :=
  1000000 * amount (residualD d) a ≤ (paymentD a:ℝ) ∧
  1000000 * amount (residualE e) a ≤ (paymentE a:ℝ)

theorem scan_sound (hb : 64 ≤ bits) (hu : bits ≤ 2304)
    (hc : scan d e bits start count = true) (hl : start ≤ a) (hr : a < start+count) : Paid d e a := by
  have ha := List.all_eq_true.mp hc (a-start) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hl,Bool.and_eq_true] at ha
  have hd : Encloses bits (50*base) shortRawD (fastDRow (fastSamples bits) bits) := by
    intro i j
    rw [fastDRow_eq,Int.cast_mul,Int.cast_ofNat]
    exact rawDRow_controls hu (fastSamples_valid hu j)
  have he : Encloses bits (50*base) shortRawE (fastERow (fastSamples bits)) := by
    intro i j
    rw [fastERow_eq,Int.cast_mul,Int.cast_ofNat]
    exact rawERow_controls (fastSamples_valid hu j)
  exact ⟨test_sound (stencilD_controls hb d hd) (by decide +kernel) ha.1,
    test_sound (stencilE_controls hb e he) (by decide +kernel) ha.2⟩

private lemma total {pay : ℕ → ℤ} (h : Inside p)
    (hc : ∀ a < 81, 1000000 * amount p a ≤ (pay a:ℝ)) :
    1000000 * mass p ≤ (tally pay 81:ℝ) := by
  rw [mass_eq h,mul_sum,tally_eq]
  exact sum_le_sum fun a ha => hc a (mem_range.mp ha)

theorem charges (h : ∀ a < 81, Paid d e a) :
    ShortCharge 76 100 shortD d ∧ ShortCharge 76 100 shortE e := by
  have hd := total (insideD d) (fun a ha => (h a ha).1)
  have he := total (insideE e) (fun a ha => (h a ha).2)
  have hp : (tally paymentD 81:ℝ) ≤ 1000000 := by exact_mod_cast payments.1
  have hq : (tally paymentE 81:ℝ) ≤ 140000 := by exact_mod_cast payments.2
  exact ⟨stableD d (by linarith only [hd,hp]),stableE e (by linarith only [he,hq])⟩

theorem fits (hd : d.length ≤ 54) (he : e.length ≤ 54) (h : ∀ a < 81, Paid d e a) :
    Mid.Fits 76 100 d e := transfer_short hd he (charges h).1 (charges h).2

end
end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short
