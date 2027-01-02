module

public import ExteriorLaurent
public import ExteriorCheb

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent
open Real Ops Polynomial

structure Grid (s : Strip) (n : ℕ) (K : ℝ) (x y : ℂ) : Prop where
  hx : ‖x‖ = 1
  hy : ‖y‖ = 1
  x_eq : x+x⁻¹ = 2*(xCoord s (√K) : ℂ)
  y_eq : y+y⁻¹ = 2*((82*(1/n)-1 : ℝ) : ℂ)

variable {s : Strip} {n stride w : ℕ} {K : ℝ} {x y : ℂ}

theorem exists_grid (hs : s.Covers n K) : ∃ x y, Grid s n K x y := by
  have hn := hs.1
  have hp : 0 < (n : ℝ) := by linarith
  have ht : 1/(n : ℝ) ≤ 1/41 := one_div_le_one_div_of_le (by norm_num) hn
  have hy : |82*(1/(n : ℝ))-1| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [one_div_pos.mpr hp]
  obtain ⟨x,hx,ex⟩ := cheb_circle (coords hs).1
  obtain ⟨y,hy,ey⟩ := cheb_circle hy
  exact ⟨x,y,hx,hy,by simpa [cheb] using (ex 1).symm,by simpa [cheb] using (ey 1).symm⟩

/-- The two symmetric monomials share a single offset, regardless of degree. -/
def xMode (i : ℕ) : Laurent stride w :=
  ⟨Data.xPow (2*i) + 1,i,0,2⟩

private lemma symmetric {u : ℝ} (hx : x ≠ 0) (he : x+x⁻¹ = 2*(u : ℂ)) (i : ℕ) :
    2*(cheb u i : ℂ) = x^i + (x⁻¹)^i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [cheb]; ring
  | one => simpa [cheb] using he.symm
  | more i h₀ h₁ =>
    rw [cheb]
    push_cast
    calc
      _ = 2*(u:ℂ)*(2*(cheb u (i+1):ℂ)) - 2*(cheb u i:ℂ) := by ring
      _ = _ := by
        rw [h₁,h₀,← he]
        simp only [pow_add,pow_one,inv_pow]
        field_simp
        ring

private lemma atX : Plane.atXY x y (Polynomial.C X) = x := by simp [Plane.atXY]
private lemma atY : Plane.atXY x y X = y := by simp [Plane.atXY]

lemma Grid.eval_xMode (g : Grid s n K x y) (i : ℕ) :
    Eval x y (xMode i : Laurent stride w) (cheb (xCoord s (√K)) i) := by
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [g.hx]; norm_num)
  refine ⟨show 0 < 2 by decide,_,(Models.xPow (2*i)).add Models.one,?_⟩
  simp [xMode,map_pow,atX,two_mul]
  rw [mul_comm _ (2:ℂ),symmetric hx g.x_eq i,pow_add,inv_pow]
  field_simp

/-- Affine functions of the normalized coordinates, with the common
factor of two cancelled in the integer coefficients where possible. -/
def affine (i j : ℕ) (a b : ℤ) (d : ℕ) : Laurent stride w :=
  ⟨Data.monomial (i+i) (j+j) a + Data.monomial i j b + Data.monomial 0 0 a,i,j,d⟩

private lemma eval_affine (hx : x ≠ 0) (hy : y ≠ 0) (i j : ℕ) (a b : ℤ) {d : ℕ}
    (hd : 0 < d) : Eval x y (affine i j a b d : Laurent stride w)
      ((a*(x^i*y^j+(x^i*y^j)⁻¹)+b)/d) := by
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨hd,_,((Models.monomial (i+i) (j+j) a).add (Models.monomial i j b)).add
    (Models.monomial 0 0 a),?_⟩
  simp [affine,atX,atY,pow_add]
  field_simp
  ring

def rParam : Strip → Laurent stride w
  | .first => affine 1 0 83 966 800
  | .second => affine 1 0 59 682 400
  | .third => affine 1 0 9 178 80

def tParam : Laurent stride w := affine 0 1 1 2 164

def yParam : Strip → Laurent stride w
  | .first | .second => ⟨(Data.yPow 2 + 1).scale 30 - (Data.yPow 1).scale 22,0,1,82⟩
  | .third => ⟨(Data.yPow 2 + 1).scale 35 - (Data.yPow 1).scale 12,0,1,82⟩

def dParam (s : Strip) : Laurent stride w := rParam s * (1-tParam)
def vParam (s : Strip) : Laurent stride w := rParam s * rParam s - 1

namespace Grid
variable (g : Grid s n K x y)
include g

private lemma ex (a b : ℤ) {d : ℕ} (hd : 0 < d) :
    Eval x y (affine 1 0 a b d : Laurent stride w)
      ((a*(2*(xCoord s (√K):ℂ))+b)/d) := by
  simpa only [pow_one,pow_zero,mul_one,g.x_eq] using
    eval_affine (stride := stride) (w := w) (x := x) (y := y)
      (norm_ne_zero_iff.mp (by rw [g.hx]; norm_num))
      (norm_ne_zero_iff.mp (by rw [g.hy]; norm_num)) 1 0 a b hd

private lemma ey (a b : ℤ) {d : ℕ} (hd : 0 < d) :
    Eval x y (affine 0 1 a b d : Laurent stride w)
      ((a*(2*((82*(1/n)-1 : ℝ):ℂ))+b)/d) := by
  simpa only [pow_one,pow_zero,one_mul,g.y_eq] using
    eval_affine (stride := stride) (w := w) (x := x) (y := y)
      (norm_ne_zero_iff.mp (by rw [g.hx]; norm_num))
      (norm_ne_zero_iff.mp (by rw [g.hy]; norm_num)) 0 1 a b hd

lemma eval_rParam : Eval x y (rParam s : Laurent stride w) (√K) := by
  cases s
  · convert g.ex (stride := stride) (w := w) 83 966 (d := 800) (by decide) using 1
    · rfl
    norm_num [xCoord]; ring
  · convert g.ex (stride := stride) (w := w) 59 682 (d := 400) (by decide) using 1
    · rfl
    norm_num [xCoord]; ring
  · convert g.ex (stride := stride) (w := w) 9 178 (d := 80) (by decide) using 1
    · rfl
    norm_num [xCoord]; ring

lemma eval_tParam : Eval x y (tParam : Laurent stride w) ((1/n : ℝ):ℂ) := by
  convert g.ey (stride := stride) (w := w) 1 2 (d := 164) (by decide) using 1
  · rfl
  norm_num; ring

lemma eval_yParam : Eval x y (yParam s : Laurent stride w) (yCoord s (1/n)) := by
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (by rw [g.hy]; norm_num)
  have e := congrArg (· * y) g.y_eq
  rw [add_mul,inv_mul_cancel₀ hy] at e
  push_cast at e
  cases s with
  | first | second =>
    refine ⟨show 0 < 82 by decide,_,(((Models.yPow 2).add Models.one).scale 30).sub
      ((Models.yPow 1).scale 22),?_⟩
    norm_num [Plane.atXY,yParam,yCoord]
    linear_combination 30 * e
  | third =>
    refine ⟨show 0 < 82 by decide,_,(((Models.yPow 2).add Models.one).scale 35).sub
      ((Models.yPow 1).scale 12),?_⟩
    norm_num [Plane.atXY,yParam,yCoord]
    linear_combination 35 * e

lemma eval_dParam : Eval x y (dParam s : Laurent stride w) ((√K*(1-1/n) : ℝ):ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  exact g.eval_rParam.mul ((eval_one x y).sub g.eval_tParam)

lemma eval_vParam : Eval x y (vParam s : Laurent stride w) (((√K)^2-1 : ℝ):ℂ) := by
  rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,sq]
  exact (g.eval_rParam.mul g.eval_rParam).sub (eval_one x y)

end Grid
end SphericalCovering.AngularLoss.Exterior.C16.Laurent
