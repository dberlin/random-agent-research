module

public import ChartHighRowsKernel

@[expose] public section
namespace SphericalCovering.ChartHighRows
open ChartGaussian ChartGaussian.Dirichlet ChartMiddle Real

/-- The two positive ordinates and the magnitudes of both slopes use the
same tick format as the low-dimensional interpolation matrix. The inverse
power has extra guard bits because the endpoint recurrence subtracts. -/
def test (n : ℕ) (u v : ℚ) (p : ℚ) (a d : ℚ) : Bool :=
  let g := ChartMiddle.gamma n u
  let x := g*v
  let h := p+1/2^160
  let c := g*(n/2+4)/6
  let e := 24*unit
  decide (0 < n ∧ 0 < g ∧ 0 < v ∧ 0 ≤ p ∧
    p^2*(1+x)^n ≤ 1 ∧ 1 ≤ h^2*(1+x)^n ∧
    a-e ≤ recur n x h 3/6 ∧ recur n x p 3/6 ≤ a+e ∧
    -d-e ≤ c*recur n x h 4 ∧ c*recur n x p 4 ≤ -d+e)

noncomputable section
variable {n : ℕ} {x p q : ℝ} {u v a d r : ℚ}

lemma decreasing (hx : 0 < x) (hp : p ≤ q) (n k : ℕ) : recur n x q k ≤ recur n x p k := by
  induction k with
  | zero => simp only [recur]; gcongr
  | succ k ih => simp only [recur]; gcongr

lemma recur_cast (n : ℕ) (x r : ℚ) (k : ℕ) :
    ((recur n x r k : ℚ) : ℝ) = recur n (x:ℝ) (r:ℝ) k := by
  induction k with
  | zero => simp only [recur]; push_cast; rfl
  | succ k ih => simp only [recur]; push_cast; rw [ih]

lemma sandwich (hx : 0 < x) (hp : 0 ≤ p) (hq : p ≤ q)
    (hl : p^2*(1+x)^n ≤ 1) (hu : 1 ≤ q^2*(1+x)^n) :
    p ≤ (1+x)^(-((n:ℝ)/2)) ∧ (1+x)^(-((n:ℝ)/2)) ≤ q := by
  have e : ((1+x)^(-((n:ℝ)/2)))^2*(1+x)^n = 1 := by
    rw [sq,← Real.rpow_natCast,← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
    ring_nf
    exact Real.rpow_zero _
  have h : 0 < (1+x)^n := by positivity
  exact ⟨le_of_sq_le_sq ((mul_le_mul_iff_left₀ h).mp (hl.trans_eq e.symm)) (by positivity),
    le_of_sq_le_sq ((mul_le_mul_iff_left₀ h).mp (e.le.trans hu)) (hp.trans hq)⟩

lemma test_sound (h : test n u v r a d = true) :
    |kernel n (shape n u*v)-(a:ℝ)| ≤ 24*(unit:ℝ) ∧
    |deriv (fun z => kernel n (shape n u*z)) v-(d:ℝ)| ≤ 24*(unit:ℝ) := by
  simp only [test,decide_eq_true_eq] at h
  obtain ⟨hn,hg,hv,hp,hl,hu,ha,hb,hc,hd⟩ := h
  have he : (ChartMiddle.gamma n u:ℝ) = shape n u := by unfold ChartMiddle.gamma shape; push_cast; rfl
  replace hg := Rat.cast_pos (K := ℝ) |>.mpr hg
  replace hv := Rat.cast_pos (K := ℝ) |>.mpr hv
  replace hp := Rat.cast_nonneg (K := ℝ) |>.mpr hp
  replace hl := Rat.cast_le (K := ℝ) |>.mpr hl
  replace hu := Rat.cast_le (K := ℝ) |>.mpr hu
  replace ha := Rat.cast_le (K := ℝ) |>.mpr ha
  replace hb := Rat.cast_le (K := ℝ) |>.mpr hb
  replace hc := Rat.cast_le (K := ℝ) |>.mpr hc
  replace hd := Rat.cast_le (K := ℝ) |>.mpr hd
  push_cast at hl hu ha hb hc hd
  simp only [recur_cast,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_pow,
    Rat.cast_one,Rat.cast_ofNat,he] at hg hl hu ha hb hc hd
  have hx := mul_pos hg hv
  have hh := sandwich hx hp (by linarith : (r:ℝ) ≤ r+1/2^160) hl hu
  have hlo := decreasing hx hh.2 n
  have hhi := decreasing hx hh.1 n
  rw [value_eq hn hx,slope_eq hn hg hv,abs_le,abs_le]
  have h1 := ha.trans (div_le_div_of_nonneg_right (hlo 3) (by norm_num : (0:ℝ) ≤ 6))
  have h2 := (div_le_div_of_nonneg_right (hhi 3) (by norm_num : (0:ℝ) ≤ 6)).trans hb
  have h3 := hc.trans (mul_le_mul_of_nonneg_left (hlo 4) (by positivity))
  have h4 := (mul_le_mul_of_nonneg_left (hhi 4) (by positivity)).trans hd
  constructor <;> constructor <;> linarith only [h1,h2,h3,h4]

end
end SphericalCovering.ChartHighRows
