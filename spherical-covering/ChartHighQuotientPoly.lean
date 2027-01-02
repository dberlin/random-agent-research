module

public import ChartQuotient
public import ChartJetBall

@[expose] public section
namespace SphericalCovering.ChartHighQuotient
open Polynomial Finset ChartQuotient ChartGaussian.Moments.Mass.Taylor
open JetBall (zero one has_zero has_one)

/-! A low-to-high coefficient tape. It includes trailing zeros: the
bounds are proved for the actual polynomial support, not a guessed degree. -/
abbrev Tape := List JetBall

inductive Tracks : Tape → ℝ[X] → Prop where
  | nil : Tracks [] 0
  | cons {a : JetBall} {x : ℝ} {l : Tape} {P : ℝ[X]} :
      a.Has x → Tracks l P → Tracks (a :: l) (C x + X * P)

def plus : Tape → Tape → Tape
  | [], b => b
  | a :: l, r => a.add (r.headD zero) :: plus l r.tail

def times (a : JetBall) (l : Tape) := l.map a.mul

def mul : Tape → Tape → Tape
  | [], _ => []
  | a :: l, b => plus (times a b) (zero :: mul l b)

def absBall (a : JetBall) : JetBall := ⟨|a.mid|,a.err⟩

def mass : Tape → JetBall
  | [] => zero
  | a :: l => (absBall a).add (mass l)

def integrate (j : ℕ) : Tape → Tape
  | [] => []
  | a :: l => a.byNat (j+1) :: integrate (j+1) l

variable {a b : JetBall} {x y : ℝ} {l r : Tape} {P Q : ℝ[X]}

lemma abs_at (h : a.Has x) : (absBall a).Has |x| := by
  rw [JetBall.Has,absBall,Int.cast_abs,← abs_of_pos JetBall.pos,← abs_mul]
  exact (abs_abs_sub_abs_le _ _).trans h

lemma const (h : a.Has x) : Tracks [a] (C x) := by
  simpa using Tracks.cons h Tracks.nil

lemma shift (h : Tracks l P) : Tracks (zero :: l) (X*P) := by
  simpa using Tracks.cons has_zero h

lemma Tracks.add (h : Tracks l P) (k : Tracks r Q) : Tracks (plus l r) (P+Q) := by
  induction h generalizing r Q with
  | nil => simpa [plus] using k
  | cons ha hl ih =>
    cases k with
    | nil =>
      rw [plus,add_zero]
      have e := ih Tracks.nil
      rw [add_zero] at e
      have y := ha.add has_zero
      rw [add_zero] at y
      exact .cons y e
    | cons hb hr =>
      rw [plus,add_add_add_comm,← map_add,← mul_add]
      exact .cons (ha.add hb) (ih hr)

lemma Tracks.times (h : Tracks l P) (s : a.Has x) : Tracks (times a l) (C x * P) := by
  induction h with
  | nil => simp only [mul_zero,ChartHighQuotient.times,List.map_nil]; exact .nil
  | cons ha hl ih =>
    rw [mul_add,← map_mul,mul_left_comm (C x) X]
    exact .cons (s.mul ha) ih

lemma Tracks.mul (h : Tracks l P) (k : Tracks r Q) : Tracks (mul l r) (P*Q) := by
  induction h with
  | nil => rw [ChartHighQuotient.mul,zero_mul]; exact .nil
  | cons ha hl ih =>
    rw [ChartHighQuotient.mul,add_mul,mul_assoc]
    exact (k.times ha).add (shift ih)

lemma Tracks.sub (h : Tracks l P) (k : Tracks r Q) :
    Tracks (plus l (ChartHighQuotient.times one.neg r)) (P-Q) := by
  simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using h.add (k.times has_one.neg)

private lemma weight_range {d : ℕ} (hd : P.natDegree < d) :
    weight P = ∑ i ∈ range d, |P.coeff i| := by
  unfold weight
  apply sum_subset
  · exact fun i hi => mem_range.mpr ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans_lt hd)
  · intro i _ h
    simp [notMem_support_iff.mp h]

lemma weight_cons (x : ℝ) (P : ℝ[X]) : weight (C x + X*P) = |x| + weight P := by
  let d := max P.natDegree (C x + X*P).natDegree + 1
  rw [weight_range (d := d+1) (by unfold d; omega),weight_range (P := P) (d := d) (by unfold d; omega),
    sum_range_succ']
  simp only [coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,coeff_C_succ,coeff_X_mul,zero_add]
  rw [add_comm]

lemma weight_zero : weight 0 = 0 := by simp [weight]

lemma Tracks.mass (h : Tracks l P) : (mass l).Has (weight P) := by
  induction h with
  | nil => rw [weight_zero]; exact has_zero
  | cons ha hl ih => rw [weight_cons]; exact (abs_at ha).add ih

lemma Tracks.integrate (h : Tracks l P) (j : ℕ) :
    ∃ Q, Tracks (integrate j l) Q ∧ ∀ i, Q.coeff i = P.coeff i / ((j:ℝ)+i+1) := by
  induction h generalizing j with
  | nil => exact ⟨0,.nil,by simp⟩
  | @cons a x l P ha hl ih =>
    obtain ⟨Q,hQ,hc⟩ := ih (j+1)
    refine ⟨_,.cons (ha.byNat (Nat.succ_pos j)) hQ,?_⟩
    intro i
    cases i with
    | zero => simp
    | succ i =>
      simp only [coeff_add,coeff_C_succ,coeff_X_mul,zero_add,hc,Nat.cast_add,Nat.cast_one]
      ring

lemma Tracks.primitive (h : Tracks l P) :
    Tracks (zero :: ChartHighQuotient.integrate 0 l) (ChartSeries.primitive P) := by
  obtain ⟨Q,hQ,he⟩ := h.integrate 0
  suffices ChartSeries.primitive P = X*Q by rw [this]; exact shift hQ
  ext i
  cases i with
  | zero => rw [coeff_X_mul_zero,coeff_zero_eq_eval_zero,ChartSeries.primitive_zero]
  | succ i =>
    have hd := congrArg (fun R : ℝ[X] => R.coeff i) (ChartSeries.primitive_deriv P)
    simp only [coeff_derivative] at hd
    rw [coeff_X_mul,he,Nat.cast_zero,zero_add,eq_div_iff (by positivity)]
    exact hd

end SphericalCovering.ChartHighQuotient
