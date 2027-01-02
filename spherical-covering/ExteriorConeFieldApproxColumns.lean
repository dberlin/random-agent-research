module

public import ExteriorConeFieldApprox
public import ExteriorConeContraction

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.FieldApprox
open Real Laurent

/-- The seed products and the five field factors of the ordinary contraction.
The sign of `bQ` and the subtraction in `cY` use the following B row. -/
inductive Column where
  | L | negOne | negB | one | radius
  | hQ (k : ℕ) | hY (k : ℕ) | cQ (k : ℕ) | cY (k : ℕ) | bQ (k : ℕ)

namespace Column

def Valid (s : Strip) : Column → Prop
  | .L | .negOne | .negB | .one | .radius => True
  | .hQ k | .hY k | .cQ k | .cY k | .bQ k => k ≤ degree s

def following (s : Strip) (k : ℕ) : Wide := if k < degree s then Laurent.B s (k+1) else 0

def source (s : Strip) : Column → Wide
  | .L => Laurent.L s
  | .negOne => -1
  | .negB => -Laurent.B s 0
  | .one => 1
  | .radius => rParam s
  | .hQ k => -Laurent.H s k
  | .hY k => Laurent.H s k * (1-tParam) * rParam s
  | .cQ k => rParam s * Laurent.C s k
  | .cY k => rParam s * (Laurent.C s k - tParam * following s k)
  | .bQ k => -following s k

noncomputable def value (s : Strip) (n : ℕ) (K : ℝ) : Column → ℝ
  | .L => C16.L s n K
  | .negOne => -1
  | .negB => -C16.B s n K 0
  | .one => 1
  | .radius => √K
  | .hQ k => -C16.H s n K k
  | .hY k => C16.H s n K k * (1-1/(n:ℝ)) * √K
  | .cQ k => √K * C16.C s n K k
  | .cY k => √K * (C16.C s n K k - 1/(n:ℝ) * nextB (degree s) (C16.B s n K) k)
  | .bQ k => -nextB (degree s) (C16.B s n K) k

variable {s : Strip} {n : ℕ} {K : ℝ} {x u : ℂ}

lemma eval_following (g : Grid s n K x u) (k : ℕ) :
    Eval x u (following s k) (nextB (degree s) (C16.B s n K) k) := by
  unfold following nextB
  split
  · exact g.eval_B (by omega)
  rw [Complex.ofReal_zero]
  exact eval_zero _ _

lemma eval_source (g : Grid s n K x u) (c : Column) (hc : c.Valid s) :
    Eval x u (c.source s) (c.value s n K) := by
  cases c <;> simp only [source, value, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_sub,
    Complex.ofReal_mul]
  · exact g.eval_L
  · exact (eval_one x u).neg
  · exact (g.eval_B (Nat.zero_le _)).neg
  · exact eval_one _ _
  · exact g.eval_rParam
  · exact (g.eval_H hc).neg
  · exact ((g.eval_H hc).mul ((eval_one x u).sub g.eval_tParam)).mul g.eval_rParam
  · exact g.eval_rParam.mul (g.eval_C hc)
  · exact g.eval_rParam.mul ((g.eval_C hc).sub (g.eval_tParam.mul (eval_following g _)))
  · exact (eval_following g _).neg

end Column

/-- One radius shift per homogeneous exponent. No rounding is performed
between shifts, or before adding the two signed terms in `cY`. -/
def shift (s : Strip) (a : Wide) : ℕ → Wide
  | 0 => a
  | j+1 => shift s a j * (rParam s * rat 20 49)

def entry (s : Strip) (c : Column) (j : ℕ) (q : Ticks) := approx (shift s (c.source s) j) q

variable {s : Strip} {n : ℕ} {K : ℝ} {x u : ℂ}

lemma eval_shift (g : Grid s n K x u) {a : Wide} {f : ℝ} (h : Eval x u a f) (j : ℕ) :
    Eval x u (shift s a j) ((f * (√K/2.45)^j:ℝ):ℂ) := by
  induction j with
  | zero => simpa [shift] using h
  | succ j ih =>
    have hr : Eval x u (rParam s * rat 20 49 : Wide) ((√K/2.45:ℝ):ℂ) := by
      convert g.eval_rParam.mul (eval_rat x u 20 (b := 49) (by decide)) using 1
      norm_num
      ring
    rw [shift, pow_succ, ← mul_assoc, Complex.ofReal_mul]
    exact ih.mul hr

theorem entry_correct (hs : s.Covers n K) (hu : ‖u‖ = 1)
    (ht : u+u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ)) (c : Column) (hc : c.Valid s) (j : ℕ) (q : Ticks) :
    (entry s c j q).Correct u (xCoord s (√K)) (c.value s n K * (√K/2.45)^j) := by
  obtain ⟨x,hx,he⟩ := cheb_circle (coords hs).1
  have g : Grid s n K x u := ⟨hx,hu,by simpa [cheb] using (he 1).symm,ht⟩
  exact correct q hx hu g.x_eq ht (eval_shift g (c.eval_source g hc) j)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.FieldApprox
