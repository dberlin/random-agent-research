module

public import ChartTaylor

@[expose] public section
namespace SphericalCovering.ChartGaussian.Moments.Mass.Taylor
open TestData

/-- At the zero panel the smallest mass is 2⁻³⁶⁵. Further steps mix
signed Taylor coefficients. Keep the precision of the shared jet, not
the much shorter scale used in the terminal price comparisons. -/
structure JetBall where
  mid : ℤ
  err : ℕ
  deriving DecidableEq

namespace JetBall

def scale : ℕ := 2^2304

noncomputable def span (a : JetBall) : Enclosure :=
  ⟨((a.mid:ℝ)-a.err)/scale,((a.mid:ℝ)+a.err)/scale⟩

def Has (a : JetBall) (x : ℝ) : Prop := |(scale:ℝ)*x-a.mid| ≤ a.err

def zero : JetBall := ⟨0,0⟩
def one : JetBall := ⟨scale,0⟩
def neg (a : JetBall) : JetBall := ⟨-a.mid,a.err⟩
def add (a b : JetBall) : JetBall := ⟨a.mid+b.mid,a.err+b.err⟩
def times (a : JetBall) (k : ℕ) : JetBall := ⟨a.mid*k,a.err*k⟩

def productError (a b : JetBall) :=
  a.err * (b.mid.natAbs + b.err) + a.mid.natAbs * b.err

def mul (a b : JetBall) : JetBall :=
  ⟨a.mid*b.mid / scale,productError a b / scale + 2⟩

def byNat (a : JetBall) (k : ℕ) : JetBall := ⟨a.mid/k,a.err/k+2⟩

def fraction (u : ℤ) (v : ℕ) : JetBall := ⟨u*scale/v,1⟩

lemma scale_pos : 0 < scale := pow_pos (by decide : 0 < (2:ℕ)) 2304

lemma pos : 0 < (scale:ℝ) := by exact_mod_cast scale_pos

variable {a b : JetBall} {x y : ℝ}

lemma has_iff : a.Has x ↔ a.span.Contains x := by
  rw [Has,abs_le,Enclosure.Contains,span]
  dsimp only
  rw [div_le_iff₀ pos,le_div_iff₀ pos]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

lemma lo (a : JetBall) : a.Has a.span.lo := by
  rw [Has,span]; dsimp only
  rw [mul_div_cancel₀ _ pos.ne',sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)]

lemma hi (a : JetBall) : a.Has a.span.hi := by
  rw [Has,span]; dsimp only
  rw [mul_div_cancel₀ _ pos.ne',add_sub_cancel_left,abs_of_nonneg (by positivity)]

lemma has_zero : zero.Has 0 := by
  simp only [Has,zero,mul_zero,Int.cast_zero,sub_zero,abs_zero,Nat.cast_zero,le_refl]

lemma has_one : one.Has 1 := by
  simp only [Has,one,mul_one,Int.cast_natCast,sub_self,abs_zero,Nat.cast_zero,le_refl]

lemma Has.neg (h : a.Has x) : a.neg.Has (-x) := by
  simp only [Has,JetBall.neg,Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm (a.mid:ℝ)]
  exact h

lemma Has.add (h : a.Has x) (k : b.Has y) : (a.add b).Has (x+y) := by
  simp only [Has,JetBall.add,Int.cast_add,Nat.cast_add,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h k)

lemma Has.times (h : a.Has x) (j : ℕ) : (a.times j).Has (x*j) := by
  simp only [Has,JetBall.times,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← mul_assoc,← sub_mul,
    abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private lemma down (u : ℤ) {v : ℕ} (hv : 0 < v) :
    |(u:ℝ)/v-↑(u/(v:ℤ))| ≤ 1 := by
  have hp : 0 < (v:ℤ) := by exact_mod_cast hv
  have hq : 0 < (v:ℝ) := by exact_mod_cast hv
  have hl : (↑(u/(v:ℤ)):ℝ) ≤ (u:ℝ)/v := (le_div_iff₀ hq).mpr
    (by exact_mod_cast Int.ediv_mul_le u hp.ne')
  rw [abs_of_nonneg (sub_nonneg.mpr hl),sub_le_iff_le_add,add_comm]
  exact (div_le_iff₀ hq).mpr (by exact_mod_cast (Int.lt_ediv_add_one_mul_self u hp).le)

lemma has_fraction (u : ℤ) {v : ℕ} (hv : 0 < v) : (fraction u v).Has ((u:ℝ)/v) := by
  simp only [Has,fraction,Nat.cast_one]
  rw [← mul_div_assoc,mul_comm (scale:ℝ)]
  simpa only [Int.cast_mul,Int.cast_natCast] using down (u*scale) hv

private lemma rounded {v e : ℕ} {c : ℤ} {z : ℝ} (hv : 0 < v) (h : |z-c| ≤ (e:ℝ)) :
    |z/v-↑(c/(v:ℤ))| ≤ ((e/v+2:ℕ):ℝ) := by
  have hp : 0 < (v:ℝ) := by exact_mod_cast hv
  have hl : (e:ℝ)/v ≤ ↑(e/v)+1 := by
    rw [div_le_iff₀ hp]
    have hi : e ≤ (e/v+1)*v := by
      rw [add_mul,one_mul,mul_comm (e/v)]
      have := Nat.div_add_mod e v
      have := Nat.mod_lt e hv
      omega
    exact_mod_cast hi
  have h₁ := div_le_div_of_nonneg_right h hp.le
  rw [← abs_of_pos hp,← abs_div,sub_div,abs_of_pos hp] at h₁
  have h₂ := (abs_sub_le (z/v) ((c:ℝ)/v) (↑(c/(v:ℤ)):ℝ)).trans (add_le_add (h₁.trans hl) (down c hv))
  push_cast
  linarith only [h₂]

lemma Has.byNat (h : a.Has x) {k : ℕ} (hk : 0 < k) : (a.byNat k).Has (x/k) := by
  rw [Has,JetBall.byNat,← mul_div_assoc]
  exact rounded hk h

lemma Has.mul (h : a.Has x) (k : b.Has y) : (a.mul b).Has (x*y) := by
  have hk : |(scale:ℝ)*y| ≤ |(b.mid:ℝ)| + b.err := by
    have := abs_add_le ((b.mid:ℝ)) ((scale:ℝ)*y-b.mid)
    rw [add_sub_cancel] at this
    exact this.trans (add_le_add le_rfl k)
  have e : |((scale:ℝ)*x)*((scale:ℝ)*y)-↑(a.mid*b.mid)| ≤ (productError a b:ℝ) := by
    rw [Int.cast_mul,show (scale:ℝ)*x*(scale*y)-a.mid*b.mid =
      (scale*x-a.mid)*(scale*y)+a.mid*(scale*y-b.mid) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul] at hk
    simp only [abs_mul,productError,Nat.cast_add,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
    exact add_le_add (mul_le_mul h hk (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left k (abs_nonneg _))
  have t := rounded scale_pos e
  rw [show (scale:ℝ)*x*(scale*y)/scale = scale*(x*y) by
    rw [div_eq_iff pos.ne']; ring] at t
  exact t

/-- Rounding both scalar weights outwards encloses the two signed endpoint
choices used by `Fits`, irrespective of which input interval is negative. -/
lemma fits {u v : JetBall} (ha : a.Has x) (hb : b.Has y) :
    Fits u.span x v.span y ((u.mul a).add (v.mul b)).span := by
  have bound {r t : ℝ} (hr : u.Has r) (ht : v.Has t) :=
    has_iff.mp ((hr.mul ha).add (ht.mul hb))
  constructor
  · unfold Enclosure.lower
    split <;> split
    · exact (bound u.lo v.lo).1
    · exact (bound u.lo v.hi).1
    · exact (bound u.hi v.lo).1
    · exact (bound u.hi v.hi).1
  · unfold Enclosure.lower
    split <;> split <;> simp only [mul_neg,← neg_add,neg_neg]
    · exact (bound u.lo v.lo).2
    · exact (bound u.lo v.hi).2
    · exact (bound u.hi v.lo).2
    · exact (bound u.hi v.hi).2

end JetBall
end SphericalCovering.ChartGaussian.Moments.Mass.Taylor
