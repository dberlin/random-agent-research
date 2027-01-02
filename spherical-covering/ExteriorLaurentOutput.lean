module

public import ExteriorLaurentInput
public import ExteriorLaurentField

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent
open Real Finset JetAssembly

variable {stride w n : ℕ} {s : Strip} {K : ℝ} {x y : ℂ} {u : Input stride w} {a : Approx}

namespace Output

/-- Multiplication by the shifted coordinate in the quadratic guide. -/
def centered (s : Strip) (l : Modes stride w) :=
  subSeries (mulT l) (scale (rat (offset s).num (offset s).den) l)

def guided (s : Strip) (l : Modes stride w) :=
  addSeries l (scale bias (centered s (centered s l)))

private lemma realizes_guided {l : Modes stride w} {f : ℝ → ℝ} (hf : Realizes x y l f) :
    Realizes x y (guided s l) (fun z => f z * Slope.guide s C16.bias z) := by
  have he : Eval x y (rat (offset s).num (offset s).den : Laurent stride w)
      ((Slope.row s).ζ : ℂ) := by
    rw [← show (offset s : ℝ) = (Slope.row s).ζ by cases s <;> norm_num [offset,Slope.row],
      Complex.ofReal_ratCast,Rat.cast_def]
    exact eval_rat x y _ (offset s).den_pos
  have h := hf.mulT.sub (hf.scale he)
  convert hf.add ((h.mulT.sub (h.scale he)).scale (eval_bias x y)) using 1
  · rfl
  funext z
  unfold Slope.guide
  ring

/-- Accumulate both uses of each H and C column together. The C·Q sum
belongs to the transverse channel, while C·Y contributes to Bstar. -/
structure Sums (stride w : ℕ) where
  hp : Modes stride w
  hq : Modes stride w
  cq : Modes stride w
  cy : Modes stride w
  bp : Modes stride w

def contract (s : Strip) (u : Input stride w) : ℕ → Sums stride w
  | 0 => ⟨[],[],[],[],[]⟩
  | k+1 =>
    let t := contract s u k
    let h := H s k
    let c := C s k
    let d := dParam s
    let q := u.Q (k+1)
    let y := u.Y (k+1)
    ⟨addSeries t.hp (scale h (subSeries (mulT q.p) (scale d y.p))),
      addSeries t.hq (scale h (subSeries (mulT q.q) (scale d y.q))),
      addSeries t.cq (scale c q.p), addSeries t.cy (scale c y.p),
      addSeries t.bp (scale (B s k) (u.P s k).p)⟩

private lemma contract_spec (g : Grid s n K x y) (hu : u.Rep x y a)
    (m : ℕ) (hm : m ≤ degree s + 1) :
    Realizes x y (contract s u m).hp (fun z => ∑ i ∈ range m, C16.H s n K i *
      (z * (a.Q (i+1)).p z - (1-1/(n:ℝ))*√K * (a.Y (i+1)).p z)) ∧
    Realizes x y (contract s u m).hq (fun z => ∑ i ∈ range m, C16.H s n K i *
      (z * (a.Q (i+1)).q z - (1-1/(n:ℝ))*√K * (a.Y (i+1)).q z)) ∧
    Realizes x y (contract s u m).cq (fun z => ∑ i ∈ range m, C16.C s n K i * (a.Q (i+1)).p z) ∧
    Realizes x y (contract s u m).cy (fun z => ∑ i ∈ range m, C16.C s n K i * (a.Y (i+1)).p z) ∧
    Realizes x y (contract s u m).bp (fun z => ∑ i ∈ range m, C16.B s n K i * (a.P (√K) (1/n) i).p z) := by
  induction m with
  | zero => simp only [contract,range_zero,sum_empty,Realizes.zero,and_self]
  | succ k ih =>
    obtain ⟨hp,hq,cq,cy,bp⟩ := ih (by omega)
    have hk : k ≤ degree s := Nat.le_of_succ_le_succ hm
    have hd : Eval x y (dParam s : Laurent stride w) (((1-1/(n:ℝ))*√K : ℝ):ℂ) := by
      rw [mul_comm]; exact g.eval_dParam
    have q := hu.Q (k+1)
    have y' := hu.Y (k+1)
    simp only [contract,sum_range_succ]
    exact ⟨hp.add ((q.1.mulT.sub (y'.1.scale hd)).scale (g.eval_H hk)),
      hq.add ((q.2.mulT.sub (y'.2.scale hd)).scale (g.eval_H hk)),
      cq.add (q.1.scale (g.eval_C hk)), cy.add (y'.1.scale (g.eval_C hk)),
      bp.add ((hu.P g k).1.scale (g.eval_B hk))⟩

/-- Charge only the finished signed outputs, with a common mode count. -/
def check (s : Strip) (f j b : Modes stride w) : Bool :=
  let m := max f.length (max j.length b.length)
  half s (measure (charges f) m) (measure (charges j) m) (measure (charges b) m)

private lemma check_sound {f j b : Modes stride w} (g : Grid s n K x y) (ha : a.Smooth)
    (hf : Realizes x y f (a.F s n K)) (hj : Realizes x y j (a.J s n K))
    (hb : Realizes x y b (a.Bstar s n K)) (h : check s f j b) :
    ∀ z ∈ Set.Icc (0:ℝ) 1, Charges s (a.fj s n K z) (a.b s n K z) := by
  intro z hz
  exact JetAssembly.charges ha (hf.represents_le g.hx g.hy (le_max_left _ _))
    (hj.represents_le g.hx g.hy (le_max_of_le_right (le_max_left _ _)))
    (hb.represents_le g.hx g.hy (le_max_of_le_right (le_max_right _ _))) (half_sound h) hz

end Output

/-- Compile F, J and Bstar before applying any absolute-value bounds. -/
def output (s : Strip) (u : Input stride w) : Bool :=
  let t := Output.contract s u (degree s + 1)
  let l := L s
  let r := rParam s
  let f := subSeries (subSeries (scale l u.G.p) t.hp) (Output.guided s u.M.p)
  let j := subSeries (subSeries (subSeries (scale l u.G.q) t.hq) (scale r t.cq)) (Output.guided s u.M.q)
  let b := subSeries (scale r t.cy) t.bp
  Output.check s f j b

theorem output_sound (g : Grid s n K x y) (hu : u.Rep x y a) (ha : a.Smooth) (h : output s u) :
    ∀ z ∈ Set.Icc (0:ℝ) 1, Charges s (a.fj s n K z) (a.b s n K z) := by
  obtain ⟨hp,hq,cq,cy,bp⟩ := Output.contract_spec g hu (degree s + 1) le_rfl
  exact Output.check_sound g ha
    (((hu.G.1.scale g.eval_L).sub hp).sub (Output.realizes_guided hu.M.1))
    ((((hu.G.2.scale g.eval_L).sub hq).sub (cq.scale g.eval_rParam)).sub (Output.realizes_guided hu.M.2))
    ((cy.scale g.eval_rParam).sub bp) h

end SphericalCovering.AngularLoss.Exterior.C16.Laurent
