module
public import Transfer
@[expose] public section

/-! Explicit Bernoulli counts, variance, the screen and walk thresholds, and
a block estimate for the random tape table. -/
namespace Public

structure Bias where
  p : ℚ
  lo : 0 ≤ p
  hi : p ≤ 1

namespace Bias
variable (b : Bias)

def trial (x : ℚ) : Law ℚ where
  avg f := b.p * f (x+1) + (1-b.p) * f x
  const _ := by ring
  add _ _ := by ring
  scale _ _ := by ring
  mono h := add_le_add (mul_le_mul_of_nonneg_left (h _) b.lo)
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr b.hi))

def count : ℕ → Law ℚ
  | 0 => Law.pure 0
  | n+1 => (count n).bind b.trial

theorem variance (n : ℕ) :
    (b.count n).avg (fun j => (j-n*b.p)^2) ≤ (n : ℚ)/4 := by
  induction n with
  | zero => simp [count,Law.pure]
  | succ n ih =>
    have ident : (fun j => (b.trial j).avg (fun k => (k-↑(n+1)*b.p)^2)) =
        (fun j => (j-n*b.p)^2 + b.p*(1-b.p)) := by
      funext j; simp only [trial,Nat.cast_succ]; ring
    rw [count, Nat.cast_succ]
    simp only [Law.bind,trial]
    simp only [trial,Nat.cast_succ] at ident
    rw [ident, Law.add, Law.const]
    linarith only [ih,sq_nonneg (b.p-1/2)]

/-- True is the low decision (ties included). -/
def decision (n : ℕ) (t : ℚ) : Law Bool :=
  (b.count n).map fun j => decide (j ≤ n*t)

theorem mass_sum (n : ℕ) (t : ℚ) :
    (b.decision n t).mass true + (b.decision n t).mass false = 1 := by
  unfold Law.mass; rw [← Law.add]
  have h : (fun j : Bool => (if j = true then (1 : ℚ) else 0) +
      (if j = false then 1 else 0)) = fun _ => 1 := by funext j; cases j <;> norm_num
  rw [h, Law.const]

theorem calibrated {n : ℕ} {t u ε : ℚ} (u0 : 0 < u) (n0 : 0 < n)
    (precision : 1/4 ≤ n*u^2*ε) (bit : Bool)
    (sep : if bit then t+u ≤ b.p else b.p+u ≤ t) :
    (b.decision n t).mass bit ≤ ε := by
  have npos : (0 : ℚ) < n := by exact_mod_cast n0
  let bad := fun j : ℚ => if decide (j ≤ n*t) = bit then (1 : ℚ) else 0
  have h : (b.count n).avg (fun j => (n*u)^2*bad j) ≤
      (b.count n).avg (fun j => (j-n*b.p)^2) := by
    apply Law.mono; intro j; unfold bad; split
    · rename_i test
      rw [mul_one]
      cases bit <;> simp at sep test
      · have h' : n*u ≤ j-n*b.p := by linarith only [test,mul_le_mul_of_nonneg_left sep npos.le]
        exact pow_le_pow_left₀ (mul_pos npos u0).le h' 2
      · have h' : n*u ≤ n*b.p-j := by linarith only [test,mul_le_mul_of_nonneg_left sep npos.le]
        rw [sub_sq_comm j]
        exact pow_le_pow_left₀ (mul_pos npos u0).le h' 2
    · rw [mul_zero]; exact sq_nonneg _
  rw [Law.scale] at h
  change (b.count n).avg bad ≤ ε
  apply le_of_mul_le_mul_left _ (show 0 < ((n : ℚ)*u)^2 by positivity)
  linarith only [h,b.variance n,mul_le_mul_of_nonneg_left precision npos.le]

theorem walk_high {n : ℕ} {e ε : ℚ} (e0 : 0 < e) (n0 : 0 < n)
    (precision : 1/4 ≤ n*(e/8)^2*ε) (high : e/2 < b.p) :
    1-ε ≤ (b.decision n (3*e/8)).mass false := by
  have h := b.calibrated (t := 3*e/8) (by positivity) n0 precision true (by simp; linarith)
  linarith [b.mass_sum n (3*e/8)]

theorem walk_low {n : ℕ} {e ε : ℚ} (e0 : 0 < e) (n0 : 0 < n)
    (precision : 1/4 ≤ n*(e/8)^2*ε) (low : b.p ≤ e/4) :
    1-ε ≤ (b.decision n (3*e/8)).mass true := by
  have h := b.calibrated (t := 3*e/8) (by positivity) n0 precision false (by simp; linarith)
  linarith [b.mass_sum n (3*e/8)]
end Bias

def Score.bias (z : Score) : Bias := ⟨z.s,z.s0,z.s1⟩

theorem Law.mass_nn {α : Type} [DecidableEq α] (D : Law α) (a : α) : 0 ≤ D.mass a := by
  apply D.nonneg; intro x; split <;> norm_num

/-- A concrete calibration of the sampler test in the numerical model. -/
def empirical {n : ℕ} {d η : ℚ} (d0 : 0 < d) (n0 : 0 < n)
    (precision : 1/4 ≤ n*(d/2)^2*η) : Screen d η where
  a z := z.h * (z.bias.decision n (3*d/2)).mass true
  pos z := mul_nonneg z.h0 (Law.mass_nn _ _)
  sub z := by
    have h := z.bias.mass_sum n (3*d/2)
    have h1 := (z.bias.decision n (3*d/2)).mass_nn false
    exact mul_le_of_le_one_right z.h0 (by linarith)
  keep z hs := by
    have h := z.bias.calibrated (t := 3*d/2) (by positivity) n0 precision false
      (by simp [Score.bias]; linarith)
    have hn := (z.bias.decision n (3*d/2)).mass_nn false
    linarith only [h,mul_le_mul_of_nonneg_right z.h1 hn,
      congrArg (z.h * ·) (z.bias.mass_sum n (3*d/2))]
  drop z hs := by
    have h := z.bias.calibrated (t := 3*d/2) (by positivity) n0 precision true
      (by simp [Score.bias]; linarith)
    exact (mul_le_of_le_one_left (Law.mass_nn _ _) z.h1).trans h

theorem empirical_filter {n r : ℕ} {d η : ℚ} (D : Law Score) (d0 : 0 < d) (d1 : d ≤ 1/4)
    (n0 : 0 < n) (precision : 1/4 ≤ n*(d/2)^2*η) (e0 : 0 ≤ η)
    (many : 1 ≤ ((r : ℚ)+1)*η) (large : 4*η ≤ d*risk d D) :
    1-4*d ≤ (empirical d0 n0 precision).boosted D r :=
  Screen.amplify _ D d0 d1 e0 many large

/-- The union bound over 2^n possible inner strings decays exponentially when
k = L·5n and Ld ≥ 1. No estimate of exp or logarithms is used. -/
theorem table_bound {d : ℚ} (d0 : 0 ≤ d) (d1 : d ≤ 1) {L : ℕ} (block : 1 ≤ L*d)
    (n : ℕ) : 2^n * (1-d)^(L*(5*n)) ≤ (1/16 : ℚ)^n := by
  have h : (1-d)^L ≤ 1/2 := by
    cases L with
    | zero => norm_num at block
    | succ r =>
      rw [Nat.cast_succ] at block
      have down : (1-d)^(r+1) ≤ (1-d)^r := by
        rw [pow_succ]; nlinarith [pow_nonneg (sub_nonneg.mpr d1) r]
      linarith only [down,retry_tail d0 d1 r,
        mul_le_mul_of_nonneg_right block (pow_nonneg (sub_nonneg.mpr d1) r)]
  rw [pow_mul,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by have := sub_nonneg.mpr d1; positivity)
  linarith only [pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr d1) L) h 5]

#print axioms empirical_filter
#print axioms Bias.walk_high
#print axioms Bias.walk_low
#print axioms table_bound
end Public
