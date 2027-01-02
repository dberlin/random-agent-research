module

public import ExteriorConeCurvature
public import ExteriorMixed

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real SignedTangent Filter Topology

/-- Value and derivative at `a`, and the second divided difference at `x`. -/
@[ext] structure Hermite where
  v : ℝ
  b : ℝ
  d : ℝ

def hermite (a x : ℝ) (f : ℝ → ℝ) : Hermite :=
  ⟨f a, deriv f a, diffAt a (diffAt a f) x⟩

namespace Hermite

instance : Add Hermite := ⟨fun p q => ⟨p.v + q.v, p.b + q.b, p.d + q.d⟩⟩
instance : Sub Hermite := ⟨fun p q => ⟨p.v - q.v, p.b - q.b, p.d - q.d⟩⟩
instance : SMul ℝ Hermite := ⟨fun c p => ⟨c*p.v, c*p.b, c*p.d⟩⟩

def const (c : ℝ) : Hermite := ⟨c, 0, 0⟩

def timesX (a x : ℝ) (p : Hermite) : Hermite := ⟨a*p.v, a*p.b+p.v, x*p.d+p.b⟩

def radial (t a x : ℝ) (p : Hermite) := p - t • timesX a x (timesX a x p)

def first (a x : ℝ) (p : Hermite) := p.b + (x-a)*p.d

def value (a x : ℝ) (p : Hermite) := p.v + (x-a)*first a x p

lemma first_hermite (a x : ℝ) (f : ℝ → ℝ) : first a x (hermite a x f) = diffAt a f x := by
  unfold first hermite
  dsimp only
  rw [diffAt_mul, show diffAt a f a = deriv f a by simp [diffAt], add_sub_cancel]

lemma value_hermite (a x : ℝ) (f : ℝ → ℝ) : value a x (hermite a x f) = f x := by
  rw [value, first_hermite, diffAt_mul]
  exact add_sub_cancel _ _

variable {a x : ℝ} {f g : ℝ → ℝ} {p q : Hermite} {n : ℕ}

/-- Keeping the remainder multiplied out lets us propagate the rows without
any inverse separation factor. Only uniqueness needs distinct nodes. -/
private structure Represents (a x : ℝ) (f : ℝ → ℝ) (p : Hermite) : Prop where
  base : f a = p.v
  slope : HasDerivAt f p.b a
  eval : f x = value a x p

private lemma actual (x : ℝ) (hf : DifferentiableAt ℝ f a) :
    Represents a x f (hermite a x f) := ⟨rfl, hf.hasDerivAt, (value_hermite ..).symm⟩

private lemma constant (a x c : ℝ) : Represents a x (fun _ => c) (const c) :=
  ⟨rfl, hasDerivAt_const a c, by simp [value, first, const]⟩

private lemma Represents.add (h : Represents a x f p) (k : Represents a x g q) :
    Represents a x (fun y => f y + g y) (p + q) := by
  refine ⟨congrArg₂ (· + ·) h.base k.base, h.slope.add k.slope, ?_⟩
  change f x + g x = value a x ⟨p.v+q.v, p.b+q.b, p.d+q.d⟩
  rw [h.eval, k.eval]; unfold value first; dsimp only; ring

private lemma Represents.sub (h : Represents a x f p) (k : Represents a x g q) :
    Represents a x (fun y => f y - g y) (p - q) := by
  refine ⟨congrArg₂ (· - ·) h.base k.base, h.slope.sub k.slope, ?_⟩
  change f x - g x = value a x ⟨p.v-q.v, p.b-q.b, p.d-q.d⟩
  rw [h.eval, k.eval]; unfold value first; dsimp only; ring

private lemma Represents.scale (h : Represents a x f p) (c : ℝ) :
    Represents a x (fun y => c * f y) (c • p) := by
  refine ⟨congrArg (c * ·) h.base, h.slope.const_mul c, ?_⟩
  change c * f x = value a x ⟨c*p.v, c*p.b, c*p.d⟩
  rw [h.eval]; unfold value first; dsimp only; ring

private lemma Represents.times (h : Represents a x f p) :
    Represents a x (fun y => y * f y) (timesX a x p) := by
  refine ⟨congrArg (a * ·) h.base, ((hasDerivAt_id' a).mul h.slope).congr_deriv ?_, ?_⟩
  · simp [timesX, h.base, add_comm]
  · rw [h.eval]; unfold value first timesX; dsimp only; ring

private lemma Represents.eq (h : Represents a x f p) (k : Represents a x g q)
    (ha : a ∈ band n) (hx : x ∈ band n) (hne : x ≠ a) (he : ∀ y ∈ band n, f y = g y) :
    p = q := by
  have hv := h.base.symm.trans ((he a ha).trans k.base)
  have hb : p.b = q.b := h.slope.unique (k.slope.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with y hy using he y hy))
  refine Hermite.ext hv hb ?_
  have hz := h.eval.symm.trans ((he x hx).trans k.eval)
  rw [value, value, first, first, hv, hb] at hz
  have hd := sub_ne_zero.mpr hne
  exact mul_left_cancel₀ hd (add_left_cancel (mul_left_cancel₀ hd (add_left_cancel hz)))

variable (K T : ℝ) (hn : 3 < (n:ℝ)) (ha : a ∈ band n) (hx : x ∈ band n) (hne : x ≠ a)
include hn ha

private lemma rowP (x : ℝ) (m : ℕ) :
    Represents a x (fun y => P n K T y m) (hermite a x (fun y => P n K T y m)) :=
  actual x (mixed_deriv hn ha m 0 0).differentiableAt

private lemma rowQ (x : ℝ) (m : ℕ) :
    Represents a x (fun y => Q n K T y m) (hermite a x (fun y => Q n K T y m)) :=
  actual x (mixed_deriv hn ha (m-1) 1 0).differentiableAt

private lemma rowY (x : ℝ) (m : ℕ) :
    Represents a x (fun y => Y n K T y m) (hermite a x (fun y => Y n K T y m)) :=
  actual x (mixed_deriv hn ha (m-1) 0 1).differentiableAt

include hx hne

lemma P_succ (m : ℕ) :
    hermite a x (fun y => P n K T y (m+1)) =
      T • hermite a x (fun y => Q n K T y (m+1)) +
      (√K/n) • hermite a x (fun y => Y n K T y (m+1)) := by
  exact (rowP K T hn ha x (m+1)).eq (((rowQ K T hn ha x (m+1)).scale T).add
    ((rowY K T hn ha x (m+1)).scale (√K/n))) ha hx hne fun _ hy => C16.P_succ hn hy m

lemma Y_one :
    (1-1/(n:ℝ)) • (hermite a x (fun y => Y n K T y 1) +
      timesX a x (hermite a x (fun y => Q n K T y 1))) = const 1 := by
  exact (((rowY K T hn ha x 1).add (rowQ K T hn ha x 1).times).scale (1-1/(n:ℝ))).eq
    (constant a x 1) ha hx hne fun _ hy => C16.Y_one hn hy

lemma Y_step (m : ℕ) :
    (1+(m:ℝ)*(1/n)) • (hermite a x (fun y => Y n K T y (m+2)) +
      timesX a x (hermite a x (fun y => Q n K T y (m+2)))) =
      const (T^(m+1)) + (((m:ℝ)+1)*(√K/n)) • hermite a x (fun y => P n K T y m) := by
  exact (((rowY K T hn ha x (m+2)).add (rowQ K T hn ha x (m+2)).times).scale
    (1+(m:ℝ)*(1/n))).eq ((constant a x (T^(m+1))).add
      ((rowP K T hn ha x m).scale (((m:ℝ)+1)*(√K/n)))) ha hx hne fun _ hy => C16.Y_step hn hy m

lemma Q_step (m : ℕ) :
    let t := 1/(n:ℝ)
    let u := √K/n
    let p := hermite a x (fun y => P n K T y m)
    let q := hermite a x (fun y => Q n K T y m)
    (1+(m:ℝ)*t) • radial t a x (hermite a x (fun y => Q n K T y (m+2))) =
      (1-t) • (T • p - u • timesX a x p) +
      T^m • (const u - (t*T) • timesX a x (const 1)) +
      (m:ℝ) • ((t*T^2+u^2) • q - (2*t*u*T) • timesX a x q) := by
  let t := 1/(n:ℝ)
  let u := √K/n
  have p := rowP K T hn ha x m
  have q := rowQ K T hn ha x m
  have r := rowQ K T hn ha x (m+2)
  have left := (r.sub (r.times.times.scale t)).scale (1+(m:ℝ)*t)
  have main := ((p.scale T).sub (p.times.scale u)).scale (1-t)
  have lin := ((constant a x u).sub ((constant a x 1).times.scale (t*T))).scale (T^m)
  have prev := ((q.scale (t*T^2+u^2)).sub (q.times.scale (2*t*u*T))).scale (m:ℝ)
  refine left.eq ((main.add lin).add prev) ha hx hne ?_
  intro y hy
  dsimp only [t, u]
  linear_combination C16.Q_step (K := K) (T := T) hn hy m

end Hermite
end SphericalCovering.AngularLoss.Exterior.C16.Cone
