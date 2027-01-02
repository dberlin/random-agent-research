module

public import ExteriorPlaneOps
public import ExteriorWord

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Polynomial Ops

/-- A parameter plane represents the numerator of a Laurent polynomial.
The two indices record its origin; alignment is multiplication by a unit
monomial on the torus. -/
structure Laurent (stride w : ℕ) where
  data : Ops.Data stride w
  i : ℕ
  j : ℕ
  den : ℕ

namespace Laurent
variable {s w : ℕ}

def rat (a : ℤ) (b : ℕ) : Laurent s w := ⟨Data.monomial 0 0 a,0,0,b⟩
instance : Zero (Laurent s w) := ⟨rat 0 1⟩
instance : One (Laurent s w) := ⟨rat 1 1⟩
instance : Neg (Laurent s w) := ⟨fun a => {a with data := -a.data}⟩
instance : Mul (Laurent s w) := ⟨fun a b => ⟨a.data*b.data,a.i+b.i,a.j+b.j,a.den*b.den⟩⟩

def align (a : Laurent s w) (i j den : ℕ) :=
  (a.data.shift (i-a.i) (j-a.j)).scale (den/a.den : ℕ)

def add (a b : Laurent s w) : Laurent s w :=
  let i := max a.i b.i
  let j := max a.j b.j
  let d := a.den.lcm b.den
  ⟨a.align i j d + b.align i j d, i,j,d⟩
instance : Add (Laurent s w) := ⟨add⟩
instance : Sub (Laurent s w) := ⟨fun a b => a + -b⟩

def charge (a : Laurent s w) : ℚ := (a.data.charge:ℚ) / a.den

def source (i j t d : ℕ) (z : ℤ) : Laurent s w :=
  ⟨⟨2*i+1,2*j+1,(2*j+1)*(2*i+1)*t,z⟩,i,j,d⟩

/-- No assumption of conjugate symmetry is needed. Only the real part
is used for an approximate function, and it is only ever multiplied by
an exact real factor. -/
def Eval (x y : ℂ) (a : Laurent s w) (z : ℂ) : Prop :=
  0 < a.den ∧ ∃ p, Models a.data p ∧ Plane.atXY x y p = z*a.den*x^a.i*y^a.j

variable {x y z u : ℂ} {a b : Laurent s w}

private lemma varX (x y : ℂ) : Plane.atXY x y (C X) = x := by
  simp [Plane.atXY]
private lemma varY (x y : ℂ) : Plane.atXY x y X = y := by
  simp [Plane.atXY]

lemma eval_rat (x y : ℂ) (a : ℤ) {b : ℕ} (hb : 0 < b) :
    Eval x y (rat a b : Laurent s w) ((a:ℂ)/b) := by
  refine ⟨hb,_,Models.monomial 0 0 a,?_⟩
  simp [rat,div_mul_cancel₀ _ (show (b:ℂ) ≠ 0 by exact_mod_cast hb.ne')]

lemma eval_zero (x y : ℂ) : Eval x y (0 : Laurent s w) 0 := by
  simpa using! (eval_rat (s := s) (w := w) x y 0 (b := 1) (by decide))

lemma eval_one (x y : ℂ) : Eval x y (1 : Laurent s w) 1 := by
  simpa using! (eval_rat (s := s) (w := w) x y 1 (b := 1) (by decide))

lemma eval_source {i j t d : ℕ} {v : ℤ} (hd : 0 < d) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : Plane.source w s (2*i+1) (2*j+1) t v) :
    ∃ z, Eval x y (source i j t d v : Laurent s w) z := by
  obtain ⟨p,hp,he,hm⟩ := Plane.source_plane h
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have hy' : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; norm_num)
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨Plane.atXY x y p/d/x^i/y^j,hd,p,⟨hp,hm,he.symm⟩,?_⟩
  simp only [source]
  field_simp

namespace Eval
lemma neg (ha : Eval x y a z) : Eval x y (-a) (-z) := by
  obtain ⟨hd,p,hp,he⟩ := ha
  refine ⟨hd,_,hp.neg,?_⟩
  change Plane.atXY x y (-p) = -z*a.den*x^a.i*y^a.j
  rw [map_neg,he]; ring

lemma mul (ha : Eval x y a z) (hb : Eval x y b u) : Eval x y (a*b) (z*u) := by
  obtain ⟨hd,p,hp,he⟩ := ha
  obtain ⟨hf,q,hq,hg⟩ := hb
  refine ⟨Nat.mul_pos hd hf,_,hp.mul hq,?_⟩
  change Plane.atXY x y (p*q) = z*u*((a.den*b.den:ℕ):ℂ)*x^(a.i+b.i)*y^(a.j+b.j)
  rw [map_mul,he,hg,Nat.cast_mul,pow_add,pow_add]; ring

lemma align_eq (ha : Eval x y a z) {i j d : ℕ} (hi : a.i ≤ i) (hj : a.j ≤ j) (hd : a.den ∣ d) :
    ∃ p, Models (a.align i j d) p ∧ Plane.atXY x y p = z*d*x^i*y^j := by
  obtain ⟨_,p,hp,he⟩ := ha
  refine ⟨_,(hp.shift _ _).scale _,?_⟩
  have hd' : ((d/a.den : ℕ):ℂ)*a.den = d := by exact_mod_cast Nat.div_mul_cancel hd
  rw [map_mul,map_intCast,Int.cast_natCast,map_mul,map_mul,he,map_pow,map_pow,varX,varY]
  calc
    _ = z*(((d/a.den:ℕ):ℂ)*a.den)*x^(i-a.i+a.i)*y^(j-a.j+a.j) := by rw [pow_add,pow_add]; ring
    _ = _ := by rw [hd',Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]

lemma add (ha : Eval x y a z) (hb : Eval x y b u) : Eval x y (a+b) (z+u) := by
  obtain ⟨p,hp,he⟩ := ha.align_eq (le_max_left _ b.i) (le_max_left _ b.j) (Nat.dvd_lcm_left _ b.den)
  obtain ⟨q,hq,hg⟩ := hb.align_eq (le_max_right a.i _) (le_max_right a.j _) (Nat.dvd_lcm_right a.den _)
  refine ⟨Nat.lcm_pos ha.1 hb.1,_,hp.add hq,?_⟩
  rw [map_add,he,hg,add_mul,add_mul,add_mul]
  rfl

lemma sub (ha : Eval x y a z) (hb : Eval x y b u) : Eval x y (a-b) (z-u) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma bound (ha : Eval x y a z) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |z.re| ≤ (a.charge:ℝ) := by
  obtain ⟨hd,p,hp,he⟩ := ha
  have h := hp.bound hx hy
  rw [he,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,hx,hy,one_pow,one_pow,mul_one,mul_one,
    Complex.norm_natCast] at h
  unfold charge
  push_cast
  exact (Complex.abs_re_le_norm _).trans ((le_div_iff₀ (by positivity)).mpr h)
end Eval
end Laurent
end SphericalCovering.AngularLoss.Exterior.C16
