module

public import ExteriorLaurentSource
public import ExteriorLaurentGrid
public import ExteriorLaurentSeries
public import ExteriorLaurentBudget

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent
open Real JetAssembly

abbrev Modes (stride w : ℕ) := List (Laurent stride w)

structure Channels (stride w : ℕ) where
  p : Modes stride w
  q : Modes stride w

structure Input (stride w : ℕ) where
  M : Channels stride w
  G : Channels stride w
  Q : ℕ → Channels stride w
  Y : ℕ → Channels stride w

variable {stride w n : ℕ} {x y : ℂ} {s : Strip} {K : ℝ}

lemma d_speed (hs : s.Covers n K) : √K*(1-1/(n:ℝ))*Axis.speed n K = (√K)^2-1 := by
  have hn : 1 < (n:ℝ) := lt_of_lt_of_le (by norm_num) hs.1
  have hn₀ := zero_lt_one.trans hn
  have hnm := sub_pos.mpr hn
  have hk := zero_lt_one.trans hs.2.1
  have hr := Real.sqrt_pos.mpr hk
  rw [Axis.speed,regularA,Real.sq_sqrt hk.le]
  field_simp

def Channels.Rep (x y : ℂ) (u : Channels stride w) (a : Pair) : Prop :=
  Realizes x y u.p a.p ∧ Realizes x y u.q a.q

structure Input.Rep (x y : ℂ) (u : Input stride w) (a : Approx) : Prop where
  M : u.M.Rep x y a.M
  G : u.G.Rep x y a.G
  Q : ∀ k, (u.Q k).Rep x y (a.Q k)
  Y : ∀ k, (u.Y k).Rep x y (a.Y k)

lemma Channels.Rep.smooth {u : Channels stride w} {a : Pair} (h : u.Rep x y a)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : a.Smooth := by
  exact ⟨(h.1.represents hx hy).diff,(h.1.represents hx hy).diff₂,(h.2.represents hx hy).diff⟩

variable {u : Input stride w} {a : Approx}

lemma Input.Rep.smooth (h : u.Rep x y a) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : a.Smooth :=
  ⟨h.M.smooth hx hy,h.G.smooth hx hy,fun k => (h.Q k).smooth hx hy,fun k => (h.Y k).smooth hx hy⟩

def Input.P (s : Strip) (u : Input stride w) : ℕ → Channels stride w
  | 0 => u.M
  | k+1 =>
    let r := rParam s * (tParam : Laurent stride w)
    ⟨addSeries (mulT (u.Q (k+1)).p) (scale r (u.Y (k+1)).p),
      addSeries (mulT (u.Q (k+1)).q) (scale r (u.Y (k+1)).q)⟩

lemma Input.Rep.P (h : u.Rep x y a) (g : Grid s n K x y) (m : ℕ) :
    (u.P s m).Rep x y (a.P (√K) (1/n) m) := by
  cases m with
  | zero => exact h.M
  | succ k =>
    have hr : Eval x y (rParam s*tParam : Laurent stride w) ((√K*(1/n) : ℝ):ℂ) := by
      rw [Complex.ofReal_mul]; exact g.eval_rParam.mul g.eval_tParam
    refine ⟨(h.Q (k+1)).1.mulT.add ((h.Y (k+1)).1.scale hr),?_⟩
    change Realizes x y _ (fun z => (0:ℝ)*(a.Q (k+1)).p z + z*(a.Q (k+1)).q z +
        (0*(a.Y (k+1)).p z + √K*(1/n)*(a.Y (k+1)).q z))
    simp only [zero_mul,zero_add]
    exact (h.Q (k+1)).2.mulT.add ((h.Y (k+1)).2.scale hr)

end SphericalCovering.AngularLoss.Exterior.C16.Laurent
