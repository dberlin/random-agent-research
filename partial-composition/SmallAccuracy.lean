module

public import Rounding
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Round
open scoped Classical
variable {ε t : ℝ}

lemma cubic_unit (h : |t| ≤ 33/32) : |cubic t| ≤ 1 := by
  have hi (a : ℝ) (ha : -(33/32) ≤ a) : cubic a ≤ 1 := by
    rw [← sub_nonneg,factor]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  obtain ⟨l,r⟩ := abs_le.mp h
  have u := hi (-t) (by linarith)
  rw [show cubic (-t) = -cubic t from odd 1 t] at u
  exact abs_le.mpr ⟨by linarith,hi t l⟩

/-- A single terminal cubic suffices for the whole specified range,
    including errors between 1/9 and 1/3. -/
lemma cubic_gain (hε : 0 < ε) (he : ε ≤ 1/3) (bound : |t| ≤ 33/32)
    (close : |1-t| ≤ (65/32)*ε) : 1-2*ε ≤ cubic t := by
  have b := abs_le.mp bound
  rw [sub_le_comm,factor]
  by_cases small : t ≤ 3/4
  · have u := sq_le_sq.mpr (show |1-t| ≤ |65/32*ε| by rwa [abs_of_pos (by positivity : 0 < 65/32*ε)])
    refine (mul_le_mul u (by linarith : (2+t)/2 ≤ 11/8) (by linarith) (sq_nonneg _)).trans ?_
    linarith only [hε,mul_le_mul_of_nonneg_right he hε.le]
  · have l : |1-t| ≤ 1/4 := abs_le.mpr ⟨by linarith,by linarith⟩
    have h : (1-t)^2 ≤ 1/4 * (65/32*ε) := by
      rw [← sq_abs,sq]
      exact mul_le_mul l close (abs_nonneg _) (by norm_num)
    refine (mul_le_mul h (by linarith : (2+t)/2 ≤ 2) (by linarith) (by positivity)).trans ?_
    linarith

lemma restore {v : ℝ} {w : Bool} {m : ℕ} (hε : 0 < ε) (he : ε ≤ 1/3)
    (scale : 1/ε ≤ 2^m) (bound : |t| ≤ 33/32) (unit : |v| ≤ 1)
    (margin : 1-2*ε ≤ sgn w*v) (close : |t-v| * 2^m ≤ 1/32) :
    1-2*ε ≤ sgn w * cubic t := by
  have dist : |t-v| ≤ ε/32 := by
    have h := (mul_le_mul_of_nonneg_left scale (abs_nonneg (t-v))).trans close
    rw [mul_one_div,div_le_iff₀ hε] at h
    linarith
  have hc : |1-sgn w*t| ≤ (65/32)*ε := by
    have a := abs_le.mp dist
    have b := abs_le.mp unit
    cases w <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul,abs_le]
      at margin ⊢ <;> constructor <;> linarith
  have u := cubic_gain hε he (show |sgn w*t| ≤ 33/32 by rwa [abs_mul,abs_sgn,one_mul]) hc
  cases w <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] at u ⊢
  · exact u.trans_eq (odd 1 t)
  · exact u

/-- Ceiling of the requested binary precision. -/
def digits (ε : ℝ) := Nat.clog 2 ⌈1/ε⌉₊

lemma digits_spec (ε : ℝ) : 1/ε ≤ 2^digits ε := by
  refine (Nat.le_ceil (1/ε)).trans ?_
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈1/ε⌉₊

lemma digits_le {m : ℕ} (h : 1/ε ≤ 2^m) : digits ε ≤ m := by
  apply Nat.clog_le_of_le_pow
  apply Nat.ceil_le.mpr
  push_cast
  exact h

variable {I Ω : Type} [Fintype I] [Fintype Ω]

/-- b_ε on an arbitrary finite encoding. -/
def cost (B : Bits I Ω) (f : Promise Ω) (ε : ℝ) :=
  sInf {d : ℕ | ∃ p, Approx B f d p (1-2*ε)}

lemma optimal (B : Bits I Ω) (f : Promise Ω) (hε : 0 ≤ ε) :
    ∃ p, Approx B f (cost B f ε) p (1-2*ε) := by
  let p := fun z => (f z).elim (0:ℝ) sgn
  refine Nat.sInf_mem (s:={d : ℕ | ∃ p, Approx B f d p (1-2*ε)})
    ⟨_,p,exactDegree B p,fun z => ?_,fun z w h => ?_⟩
  · unfold p; cases f z <;> simp [abs_sgn]
  · simp only [p,h,Option.elim_some,← sq,sgn_sq]; linarith

end PartialComposition.SmallError
