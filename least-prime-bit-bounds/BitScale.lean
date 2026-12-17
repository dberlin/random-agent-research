module
public import BitRectangles
public import BitTaper

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.SieveModel
open AdaptiveDivisorBounds GrowingBudget Real Finset

/-- Natural logarithms in the interior estimates. -/
def repetitions (k : ℕ) := ⌈100 * log k⌉₊
def order (k : ℕ) := 2048*k^2*repetitions k
def depth (m h : ℕ) := m / (128*h)

structure Valid (m k h : ℕ) : Prop where
  hk : 8 ≤ k
  hh : 256 ≤ h
  hlog : 1000*(h:ℝ) ≤ log m
  scale : 2 * exp (-(h:ℝ)/64) ≤ unitRate k / 2
  fits : 10^8 * h * q k * k ≤ 1
  kh : k ≤ h

variable {m k h : ℕ}

lemma repetition_bounds (hk : 8 ≤ k) :
    1 ≤ log k ∧ 100*log k ≤ repetitions k ∧ (repetitions k:ℝ) ≤ 101 * log k := by
  have hlog : 1 ≤ log k := by
    have h : (2:ℝ)^3 ≤ k := by exact_mod_cast hk
    have hl := log_le_log (by positivity) h
    rw [log_pow] at hl
    push_cast at hl
    linarith [half_le_log_two]
  exact ⟨hlog,Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * log k)).le.trans
    (by linarith)⟩

lemma order_bounds (hk : 8 ≤ k) :
    256 ≤ order k ∧ k ≤ order k ∧ repetitions k ≤ order k ∧
    (order k:ℝ) ≤ 300000 * k^2 * log k := by
  obtain ⟨hl,hl',hr⟩ := repetition_bounds hk
  have rp : 1 ≤ repetitions k := by exact_mod_cast (show (1:ℝ) ≤ repetitions k by linarith)
  have hp : k ≤ k^2 := by nlinarith
  have ho : 2048*k^2 ≤ order k := Nat.le_mul_of_pos_right _ rp
  refine ⟨by omega,by omega,Nat.le_mul_of_pos_left _ (by positivity),?_⟩
  unfold order; push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (k:ℝ)),
    mul_nonneg (sq_nonneg (k:ℝ)) (show 0 ≤ log k by linarith)]

theorem valid_order (hk : 8 ≤ k) (hm : 1000 * (order k:ℝ) ≤ log m) : Valid m k (order k) := by
  obtain ⟨hl,hr,_⟩ := repetition_bounds hk
  obtain ⟨ho,_,_,hu⟩ := order_bounds hk
  have hp : (8:ℝ) ≤ k := by exact_mod_cast hk
  have nk : 0 < (k:ℝ) := by linarith
  refine ⟨hk,ho,hm,?_,?_,(order_bounds hk).2.1⟩
  · rw [← log_le_log_iff (by positivity) (half_pos (rate_pos hk)),log_mul (by norm_num)
      (exp_pos _).ne',log_exp,log_div (rate_pos hk).ne' (by norm_num)]
    unfold unitRate q order
    rw [log_pow,log_div (by norm_num) (by positivity),log_one,log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    push_cast
    nlinarith only [log_two_le,show (1:ℝ) ≤ (k:ℝ)^2 by nlinarith,
      mul_le_mul_of_nonneg_left log_two_le (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_left hr (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_left hl (sq_nonneg (k:ℝ))]
  · unfold q
    rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hlk : log k ≤ (k:ℝ) := by linarith [log_le_sub_one_of_pos nk]
    nlinarith only [mul_le_mul_of_nonneg_right hu nk.le,mul_le_mul_of_nonneg_left hlk (show 0 ≤ (k:ℝ)^3 by positivity),show 0 ≤ (k:ℝ)^4 by positivity]

lemma exp_quarter {l : ℝ} (hl : 250000 ≤ l) : 10^10*l^3 ≤ exp (l/4) := by
  have h : (l/32)^8 ≤ exp (l/4) := by
    rw [show l/4 = (8:ℕ)*(l/32) by push_cast; ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (l/32)]) _
  have h5 := pow_le_pow_left₀ (by norm_num) hl 5
  nlinarith only [h,mul_le_mul_of_nonneg_right h5 (show 0 ≤ l^3 by positivity),show 0 ≤ l^3 by positivity]

def window (m k h : ℕ) := depth m h / (2^26*k)

namespace Valid
variable (v : Valid m k h)
include v

lemma large : 250000 ≤ log m := by
  have : (256:ℝ) ≤ h := by exact_mod_cast v.hh
  linarith [v.hlog]

lemma pos : 0 < m := Nat.pos_of_ne_zero fun e => by have := v.large; norm_num [e] at this

lemma half_le : exp (log m / 2) ≤ s0 m k := by
  have hm : (0:ℝ) < m := by exact_mod_cast v.pos
  have he : exp (log m / 2) ≤ (m:ℝ)*exp (-(h:ℝ)/64) := by
    rw [← exp_log hm]
    rw [log_exp,← exp_add,exp_le_exp]
    linarith [v.hlog,Nat.cast_nonneg (α:=ℝ) h]
  unfold s0
  linarith only [he,mul_le_mul_of_nonneg_left v.scale hm.le,
    mul_pos hm (exp_pos (-(h:ℝ)/64))]

lemma ample : 10^10 * log m ^ 3 ≤ exp (log m / 4) ∧ exp (log m / 4) ≤ exp (log m / 2) ∧
    exp (log m / 2) ≤ (m:ℝ) := by
  have hm : (0:ℝ) < m := by exact_mod_cast v.pos
  refine ⟨exp_quarter v.large,exp_le_exp.mpr (by linarith [v.large]),?_⟩
  exact (exp_le_exp.mpr (show log m / 2 ≤ log m by linarith [v.large])).trans_eq (exp_log hm)

lemma sizes : 10^9 * log m ^ 2 ≤ s0 m k ∧ 10^9 * log m ^ 2 ≤ m := by
  obtain ⟨ha,hb,hc⟩ := v.ample
  have hl := v.large
  have e : 10^9* log m ^ 2 ≤ exp (log m / 2) := by
    nlinarith only [ha,hb,mul_le_mul_of_nonneg_right hl (sq_nonneg (log m)),sq_nonneg (log m)]
  exact ⟨e.trans v.half_le,e.trans hc⟩

lemma depth_bounds : 21 ≤ depth m h ∧ 128*h*depth m h ≤ m ∧
    m ≤ 256*h*depth m h ∧ 1000*log m ≤ (depth m h:ℝ) := by
  have hp : 0 < h := by have := v.hh; omega
  have hu : 128*h*depth m h ≤ m := Nat.mul_div_le _ _
  have hl : m < 128*h*(depth m h + 1) := (Nat.div_lt_iff_lt_mul (by positivity)).mp
    (Nat.lt_succ_self (depth m h)) |>.trans_eq (mul_comm _ _)
  have e : (m:ℝ) < 128*h*((depth m h:ℝ)+1) := by exact_mod_cast hl
  have hd : 1000*log m ≤ (depth m h:ℝ) := by
    by_contra! ht
    have h1 := mul_le_mul_of_nonneg_right v.hlog (show 0 ≤ (depth m h:ℝ)+1 by positivity)
    have h2 := mul_le_mul_of_nonneg_left ht.le (show 0 ≤ log m by linarith [v.large])
    nlinarith only [e,h1,h2,v.sizes.2,v.large,mul_le_mul_of_nonneg_right v.large
      (show 0 ≤ log m by linarith [v.large])]
  have h21 : 21 ≤ depth m h := by exact_mod_cast (show (21:ℝ) ≤ depth m h by linarith [v.large])
  exact ⟨h21,hu,by nlinarith,hd⟩

lemma window_bounds : 1000*log m ≤ (window m k h:ℝ) ∧ 2^26*k*window m k h ≤ depth m h := by
  have hk := v.hk
  have hh := v.hh
  have kp : 0 < k := by omega
  have hp : 0 < h := by omega
  refine ⟨?_,Nat.mul_div_le _ _⟩
  have he : depth m h < (window m k h + 1)*(2^26*k) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have h1 : (m:ℝ) ≤ 256*h*(((window m k h:ℝ)+1)*(2^26*k)) := by
    exact_mod_cast v.depth_bounds.2.2.1.trans (Nat.mul_le_mul_left _ he.le)
  have h2 : 1000*(k:ℝ) ≤ log m := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v.kh) (by norm_num : (0:ℝ)≤1000)).trans v.hlog
  have h3 : 10^10*log m^3 ≤ m := v.ample.1.trans (v.ample.2.1.trans v.ample.2.2)
  by_contra! bad
  have h4 : (window m k h:ℝ)+1 ≤ 1001*log m := by linarith [v.large]
  have aux := mul_le_mul (mul_le_mul v.hlog h2 (by positivity) (by linarith [v.large])) h4 (by positivity)
    (show 0 ≤ log m * log m by nlinarith [v.large])
  nlinarith only [aux,h1,h3,show (0:ℝ)<m from Nat.cast_pos.mpr v.pos]

lemma depth_large {A B : Finset (Fin m)} (ha : Feet k A B) :
    8*h*A.card ≤ window m k h := by
  have hq := q_pos v.hk
  have hm := v.pos
  have hp : 0 < h := by have := v.hh; omega
  have hm' : (m:ℝ) ≤ 256*h*(depth m h:ℝ) := by exact_mod_cast v.depth_bounds.2.2.1
  have h1 : (A.card:ℝ) ≤ 2*m*(q k)^2 := (by exact_mod_cast ha.2.2.1 : (A.card:ℝ) ≤ B.card).trans ha.2.2.2.2
  have he : 4096 * 2^26 * k * (h:ℝ)^2 * A.card ≤ m := by
    have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := v.hk;omega)
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) v.fits 2)
      (Nat.cast_nonneg (α:=ℝ) m),mul_le_mul_of_nonneg_left h1 (show 0 ≤ (k:ℝ)*h^2 by positivity),
      mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith) (show 0 ≤ (h:ℝ)^2*(q k)^2*m by positivity),
      Nat.cast_nonneg (α:=ℝ) m]
  have hh : 4096 * 2^26 * k * h^2 * A.card ≤ m := by exact_mod_cast he
  have kp : 0 < k := by have := v.hk;omega
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^26*k)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 256*h)
  exact le_trans (by nlinarith only [Nat.zero_le (k*h^2*A.card)]) (hh.trans v.depth_bounds.2.2.1)

end Valid
#print axioms valid_order
#print axioms Valid.depth_large
end LeastPrimeBitBounds.SieveModel
