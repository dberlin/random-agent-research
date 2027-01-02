module

public import ExteriorLaurentInput

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent
open Real JetAssembly

variable {stride w n : ℕ} {x y : ℂ} {s : Strip} {K : ℝ}

namespace Channels

instance : Add (Channels stride w) := ⟨fun u v => ⟨addSeries u.p v.p,addSeries u.q v.q⟩⟩
instance : Sub (Channels stride w) := ⟨fun u v => ⟨subSeries u.p v.p,subSeries u.q v.q⟩⟩

def scale (u : Channels stride w) (b : Laurent stride w) : Channels stride w :=
  ⟨Laurent.scale b u.p,Laurent.scale b u.q⟩

/-- Multiply by `b z + c δ` modulo `δ²`. -/
def linear (u : Channels stride w) (b c : Laurent stride w) : Channels stride w :=
  ⟨Laurent.scale b (mulT u.p),addSeries (Laurent.scale c u.p) (Laurent.scale b (mulT u.q))⟩

/-- Multiply by `a + b z² + c z δ`, combining the scalars before touching the modes. -/
def quadratic (u : Channels stride w) (a b c : Laurent stride w) : Channels stride w :=
  let v := u.linear b c
  u.scale a + ⟨mulT v.p,mulT v.q⟩

def power : ℕ → Channels stride w
  | 0 => ⟨constant 1,[]⟩
  | k+1 => ⟨mulT (power k).p,[]⟩

def check (u : Channels stride w) : Bool :=
  let m := max u.p.length u.q.length
  small (measure (charges u.p) m) (measure (charges u.q) m)

noncomputable section
variable {u v : Channels stride w} {a b : Pair} {c e f : Laurent stride w} {r t U : ℝ}

lemma Rep.add (hu : u.Rep x y a) (hv : v.Rep x y b) : (u+v).Rep x y (a+b) :=
  ⟨hu.1.add hv.1,hu.2.add hv.2⟩

lemma Rep.sub (hu : u.Rep x y a) (hv : v.Rep x y b) : (u-v).Rep x y (a-b) :=
  ⟨hu.1.sub hv.1,hu.2.sub hv.2⟩

lemma Rep.scale (hu : u.Rep x y a) (hc : Eval x y c r) : (u.scale c).Rep x y (Pair.C r * a) := by
  refine ⟨hu.1.scale hc,?_⟩
  change Realizes x y _ (fun z => 0*a.p z + r*a.q z)
  simpa only [zero_mul,zero_add] using! hu.2.scale hc

private def lin (b c : ℝ) : Pair := ⟨fun z => b*z,fun _ => c⟩
private def quad (a b c : ℝ) : Pair := ⟨fun z => a+b*z^2,fun z => c*z⟩

private lemma Rep.linear (hu : u.Rep x y a) (hc : Eval x y c r) (he : Eval x y e t) :
    (u.linear c e).Rep x y (lin r t * a) := by
  constructor
  · change Realizes x y _ (fun z => r*z*a.p z)
    simpa only [mul_assoc] using! hu.1.mulT.scale hc
  · change Realizes x y _ (fun z => t*a.p z + r*z*a.q z)
    simpa only [mul_assoc] using! (hu.1.scale he).add (hu.2.mulT.scale hc)

private lemma Rep.quadratic (hu : u.Rep x y a) (hc : Eval x y c r)
    (he : Eval x y e t) (hf : Eval x y f U) :
    (u.quadratic c e f).Rep x y (quad r t U * a) := by
  have hl := hu.linear he hf
  constructor
  · convert (hu.1.scale hc).add hl.1.mulT using 1
    · rfl
    funext z
    change (r+t*z^2)*a.p z = r*a.p z + z*(t*z*a.p z)
    ring
  · convert (hu.2.scale hc).add hl.2.mulT using 1
    · rfl
    funext z
    change U*z*a.p z + (r+t*z^2)*a.q z = r*a.q z + z*(U*a.p z + t*z*a.q z)
    ring

lemma rep_power (x y : ℂ) (k : ℕ) : (power k : Channels stride w).Rep x y (Pair.T.pow k) := by
  induction k with
  | zero =>
    have ho : Eval x y (1 : Laurent stride w) ((1:ℝ):ℂ) := by
      rw [Complex.ofReal_one]; exact eval_one x y
    exact ⟨Realizes.constant ho,Realizes.zero x y⟩
  | succ k ih =>
    have hq : (Pair.T.pow k).q = fun _ => 0 := by
      clear ih
      induction k with
      | zero => rfl
      | succ k hk =>
        change (fun z => (Pair.T.pow k).q z * z + (Pair.T.pow k).p z * 0) = _
        simp [hk]
    constructor
    · change Realizes x y _ (fun z => (Pair.T.pow k).p z * z)
      simpa only [mul_comm] using! ih.1.mulT
    · change Realizes x y ([] : Modes stride w)
        (fun z => (Pair.T.pow k).q z * z + (Pair.T.pow k).p z * 0)
      simp only [hq,zero_mul,mul_zero,add_zero]
      exact Realizes.zero x y

lemma Rep.small (hu : u.Rep x y a) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hc : u.check) : a.Small :=
  small_sound (hu.1.represents_le hx hy (le_max_left _ u.q.length))
    (hu.2.represents_le hx hy (le_max_right u.p.length _)) hc

end
end Channels

/-- In the Y equation, `d X = v z + d δ`. Keep `k-1` signed in the factor,
but use natural subtraction for the index of the previous P. -/
def yRow (s : Strip) (u : Input stride w) (k : ℕ) : Channels stride w :=
  let d := dParam s
  let j : Laurent stride w := rat k 1
  ((u.Y (k+1)).scale d + (u.Q (k+1)).linear (vParam s) d).scale (1+(j-1)*tParam) -
    (u.P s (k-1)).scale (j*(rParam s*tParam)*d) - (Channels.power k).scale d

/-- Clear by `d²` before forming the Q row. The `X²` terms in
`t (z - rt X)² + (1 - t X²) (rt)²` cancel before multiplication by Q. -/
def qRow (s : Strip) (u : Input stride w) (k : ℕ) : Channels stride w :=
  let d : Laurent stride w := dParam s
  let v := vParam s
  let t := tParam
  let h := rParam s*t
  let j : Laurent stride w := rat k 1
  let D := d*d
  let a := h*v
  ((u.Q (k+2)).quadratic D (-(t*v*v)) (-(t*(v+v)*d))).scale (1+j*t) -
    ((u.P s k).linear (d*(d-a)) (-(D*h))).scale (1-t) -
    ((u.Q k).quadratic (D*h*h) (t*d*(d-(a+a))) (-(t*D*(h+h)))).scale j -
    (Channels.power k).quadratic (h*D) (-(t*d*v)) (-(t*D))

def checkY (s : Strip) (u : Input stride w) (k : ℕ) := (yRow s u k).check
def checkQ (s : Strip) (u : Input stride w) (k : ℕ) := (qRow s u k).check

def checkRows (s : Strip) (u : Input stride w) : Bool :=
  (List.range (degree s+1)).all (checkY s u) && (List.range (degree s)).all (checkQ s u)

open Channels
local notation "𝒞" => Pair.C

private lemma pair_ext {a b : Pair} (hp : ∀ z, a.p z = b.p z) (hq : ∀ z, a.q z = b.q z) :
    a = b := congrArg₂ Pair.mk (funext hp) (funext hq)

private lemma add_p (u v : Pair) (z : ℝ) : (u+v).p z = u.p z + v.p z := rfl
private lemma add_q (u v : Pair) (z : ℝ) : (u+v).q z = u.q z + v.q z := rfl
private lemma sub_p (u v : Pair) (z : ℝ) : (u-v).p z = u.p z - v.p z := rfl
private lemma sub_q (u v : Pair) (z : ℝ) : (u-v).q z = u.q z - v.q z := rfl
private lemma mul_p (u v : Pair) (z : ℝ) : (u*v).p z = u.p z * v.p z := rfl
private lemma mul_q (u v : Pair) (z : ℝ) : (u*v).q z = u.q z * v.p z + u.p z * v.q z := rfl

private lemma clear_y (d v t h U j : ℝ) (hv : d*U = v) (Y Q P Z : Pair) :
    𝒞 (1+(j-1)*t) * (𝒞 d * Y + lin v d * Q) - 𝒞 (j*h*d) * P - 𝒞 d * Z =
      𝒞 d * (𝒞 (1+(j-1)*t) * (Y + Pair.X U * Q) - 𝒞 (j*h) * P - Z) := by
  subst v
  apply pair_ext <;> intro z <;>
    simp only [add_p,add_q,sub_p,sub_q,mul_p,mul_q,Pair.C,Pair.X,lin,zero_mul,zero_add] <;> ring

private lemma clear_q (d v t h U j : ℝ) (hv : d*U = v) (R P Q Z : Pair) :
    let D := d*d
    let a := h*v
    let A := Pair.T - 𝒞 h * Pair.X U
    let S := 𝒞 1 - 𝒞 t * (Pair.X U).pow 2
    𝒞 (1+j*t) * (quad D (-(t*v*v)) (-(t*(v+v)*d)) * R) -
      𝒞 (1-t) * (lin (d*(d-a)) (-(D*h)) * P) -
      𝒞 j * (quad (D*h*h) (t*d*(d-(a+a))) (-(t*D*(h+h))) * Q) -
      quad (h*D) (-(t*d*v)) (-(t*D)) * Z =
    𝒞 (d^2) * (𝒞 (1+j*t) * (S * R) - 𝒞 (1-t) * (A * P) -
      𝒞 j * ((𝒞 t * A.pow 2 + S * 𝒞 (h^2)) * Q) -
      (𝒞 h - 𝒞 t * Pair.X U * Pair.T) * Z) := by
  subst v
  apply pair_ext <;> intro z <;>
    simp only [add_p,add_q,sub_p,sub_q,mul_p,mul_q,Pair.C,Pair.X,Pair.T,lin,quad,Pair.pow,
      id_eq,zero_mul,zero_add,one_mul,mul_zero,add_zero,mul_one] <;> ring

private lemma eval_index (x y : ℂ) (k : ℕ) :
    Eval x y (rat k 1 : Laurent stride w) ((k:ℝ):ℂ) := by
  simpa using eval_rat (s := stride) (w := w) x y k (b := 1) (by decide)

variable {u : Input stride w} {a : Approx}

lemma rep_yRow (hs : s.Covers n K) (g : Grid s n K x y) (hu : u.Rep x y a) (k : ℕ) :
    (yRow s u k).Rep x y (a.yResidual (√K) (1/n) (Axis.speed n K) k) := by
  rw [Approx.yResidual,← clear_y _ _ _ _ _ _ (d_speed hs)]
  have ht := g.eval_tParam (stride := stride) (w := w)
  have hr := g.eval_rParam (stride := stride) (w := w)
  have hd := g.eval_dParam (stride := stride) (w := w)
  have hj := eval_index (stride := stride) (w := w) x y k
  push_cast at ht hd hj
  refine Rep.sub (Rep.sub (Rep.scale (Rep.add ((hu.Y _).scale g.eval_dParam)
    ((hu.Q _).linear g.eval_vParam g.eval_dParam)) ?_) ((hu.P g _).scale ?_))
    ((rep_power x y k).scale g.eval_dParam) <;> push_cast
  · exact (eval_one x y).add ((hj.sub (eval_one x y)).mul ht)
  · exact (hj.mul (hr.mul ht)).mul hd

lemma rep_qRow (hs : s.Covers n K) (g : Grid s n K x y) (hu : u.Rep x y a) (k : ℕ) :
    (qRow s u k).Rep x y (a.qResidual (√K) (1/n) (Axis.speed n K) k) := by
  unfold Approx.qResidual
  rw [← clear_q _ _ _ _ _ _ (d_speed hs)]
  have ht := g.eval_tParam (stride := stride) (w := w)
  have hr := g.eval_rParam (stride := stride) (w := w)
  have hd := g.eval_dParam (stride := stride) (w := w)
  have hv := g.eval_vParam (stride := stride) (w := w)
  have hj := eval_index (stride := stride) (w := w) x y k
  push_cast at ht hd hv hj
  have hD := hd.mul hd
  have hh := hr.mul ht
  have hb := hh.mul hv
  refine Rep.sub (Rep.sub (Rep.sub (Rep.scale ((hu.Q _).quadratic ?_ ?_ ?_) ?_)
    (Rep.scale ((hu.P g _).linear ?_ ?_) ?_))
    (Rep.scale ((hu.Q _).quadratic ?_ ?_ ?_) (eval_index x y k)))
    ((rep_power x y k).quadratic ?_ ?_ ?_) <;> push_cast
  · exact hD
  · exact ((ht.mul hv).mul hv).neg
  · exact ((ht.mul (hv.add hv)).mul hd).neg
  · exact (eval_one x y).add (hj.mul ht)
  · exact hd.mul (hd.sub hb)
  · exact (hD.mul hh).neg
  · exact (eval_one x y).sub ht
  · exact (hD.mul hh).mul hh
  · exact (ht.mul hd).mul (hd.sub (hb.add hb))
  · exact ((ht.mul hD).mul (hh.add hh)).neg
  · exact hh.mul hD
  · exact ((ht.mul hd).mul hv).neg
  · exact (ht.mul hD).neg

theorem rows_sound (hs : s.Covers n K) (g : Grid s n K x y) (hu : u.Rep x y a)
    (ha : a.Smooth) (h : checkRows s u) :
    ∀ z ∈ Set.Icc (0:ℝ) 1, Rows (degree s) (√K) (1/n) (Axis.speed n K) z a := by
  intro z hz
  simp only [checkRows,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  apply rows_of_series ha _ _ hz
  · exact fun k hk => (rep_yRow hs g hu k).small g.hx g.hy (h.1 k (by omega))
  · exact fun k hk => (rep_qRow hs g hu k).small g.hx g.hy (h.2 k (by omega))

end SphericalCovering.AngularLoss.Exterior.C16.Laurent
