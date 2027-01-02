module

public import ExteriorJetAssembly
public import ExteriorSeries

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.JetAssembly

namespace Pair

/-- The value and first transverse coefficient, modulo the square of δ. -/
instance : Add Pair := ⟨fun a b => ⟨a.p + b.p, a.q + b.q⟩⟩
instance : Sub Pair := ⟨fun a b => ⟨a.p - b.p, a.q - b.q⟩⟩
instance : Mul Pair := ⟨fun a b => ⟨a.p * b.p, a.q * b.p + a.p * b.q⟩⟩

def C (c : ℝ) : Pair := ⟨fun _ => c, fun _ => 0⟩
def T : Pair := ⟨id, fun _ => 0⟩
def X (U : ℝ) : Pair := ⟨fun z => U*z, fun _ => 1⟩
def pow (a : Pair) : ℕ → Pair
  | 0 => C 1
  | k+1 => a.pow k * a

structure Smooth (a : Pair) : Prop where
  p : Differentiable ℝ a.p
  dp : Differentiable ℝ (deriv a.p)
  q : Differentiable ℝ a.q

variable {a b : Pair}

lemma smooth_of_series {n : ℕ} {A B : ℕ → ℝ}
    (hp : Series.Represents n A a.p) (hq : Series.Represents n B a.q) : a.Smooth :=
  ⟨hp.diff, hp.diff₂, hq.diff⟩

lemma smooth_C (c : ℝ) : (C c).Smooth := by
  constructor <;> simp [C]

lemma smooth_T : T.Smooth := by
  constructor <;> simp [T]

private lemma deriv_X (U : ℝ) : deriv (X U).p = fun _ => U := by
  funext z
  simp [X]

lemma smooth_X (U : ℝ) : (X U).Smooth := by
  refine ⟨?_, by rw [deriv_X]; exact differentiable_const _, differentiable_const _⟩
  exact (differentiable_id.const_mul U)

lemma jet_C (c z : ℝ) : (C c).jet z = Jet5.C c := by
  simp [jet, C, Seed.jet, Jet5.C]

lemma jet_T (z : ℝ) : T.jet z = Jet5.T z := by
  simp [jet, T, Seed.jet, Jet5.T]

lemma jet_X (U z : ℝ) : (X U).jet z = Jet5.X U z := by
  simp only [jet, Seed.jet, deriv_X]
  simp [X, Jet5.X]

private lemma dp_add (ha : a.Smooth) (hb : b.Smooth) :
    deriv (a+b).p = deriv a.p + deriv b.p := by
  funext z
  exact (((ha.p z).hasDerivAt).add (hb.p z).hasDerivAt).deriv

private lemma dp_sub (ha : a.Smooth) (hb : b.Smooth) :
    deriv (a-b).p = deriv a.p - deriv b.p := by
  funext z
  exact (((ha.p z).hasDerivAt).sub (hb.p z).hasDerivAt).deriv

private lemma dp_mul (ha : a.Smooth) (hb : b.Smooth) :
    deriv (a*b).p = deriv a.p * b.p + a.p * deriv b.p := by
  funext z
  exact (((ha.p z).hasDerivAt).mul (hb.p z).hasDerivAt).deriv

lemma Smooth.add (ha : a.Smooth) (hb : b.Smooth) : (a+b).Smooth :=
  ⟨ha.p.add hb.p, by rw [dp_add ha hb]; exact ha.dp.add hb.dp, ha.q.add hb.q⟩

lemma Smooth.sub (ha : a.Smooth) (hb : b.Smooth) : (a-b).Smooth :=
  ⟨ha.p.sub hb.p, by rw [dp_sub ha hb]; exact ha.dp.sub hb.dp, ha.q.sub hb.q⟩

lemma Smooth.mul (ha : a.Smooth) (hb : b.Smooth) : (a*b).Smooth :=
  ⟨ha.p.mul hb.p, by rw [dp_mul ha hb]; exact (ha.dp.mul hb.p).add (ha.p.mul hb.dp),
    (ha.q.mul hb.p).add (ha.p.mul hb.q)⟩

lemma Smooth.pow (ha : a.Smooth) (k : ℕ) : (a.pow k).Smooth := by
  induction k with
  | zero => exact smooth_C 1
  | succ _ ih => exact ih.mul ha

lemma jet_add (ha : a.Smooth) (hb : b.Smooth) (z : ℝ) :
    (a+b).jet z = a.jet z + b.jet z := by
  unfold jet Seed.jet
  rw [dp_add ha hb]
  exact Jet5.ext rfl rfl (((ha.dp z).hasDerivAt.add (hb.dp z).hasDerivAt).deriv)
    rfl (((ha.q z).hasDerivAt.add (hb.q z).hasDerivAt).deriv)

lemma jet_sub (ha : a.Smooth) (hb : b.Smooth) (z : ℝ) :
    (a-b).jet z = a.jet z - b.jet z := by
  unfold jet Seed.jet
  rw [dp_sub ha hb]
  exact Jet5.ext rfl rfl (((ha.dp z).hasDerivAt.sub (hb.dp z).hasDerivAt).deriv)
    rfl (((ha.q z).hasDerivAt.sub (hb.q z).hasDerivAt).deriv)

lemma jet_mul (ha : a.Smooth) (hb : b.Smooth) (z : ℝ) :
    (a*b).jet z = a.jet z * b.jet z := by
  unfold jet Seed.jet
  rw [dp_mul ha hb]
  refine Jet5.ext rfl rfl ?_ rfl ?_
  · exact (((ha.dp z).hasDerivAt.mul (hb.p z).hasDerivAt).add
      ((ha.p z).hasDerivAt.mul (hb.dp z).hasDerivAt)).deriv.trans (by dsimp; ring)
  · exact (((ha.q z).hasDerivAt.mul (hb.p z).hasDerivAt).add
      ((ha.p z).hasDerivAt.mul (hb.q z).hasDerivAt)).deriv.trans (by dsimp; ring)

lemma jet_pow (ha : a.Smooth) (k : ℕ) (z : ℝ) :
    (a.pow k).jet z = a.jet z ^ k := by
  induction k with
  | zero => rw [pow, jet_C, pow_zero]; rfl
  | succ k ih => rw [pow, jet_mul (ha.pow k) ha, ih, pow_succ]

/-- A common finite cutoff, with separate coefficient envelopes. -/
def Small (a : Pair) : Prop := ∃ n A B, Series.Represents n A a.p ∧
  Series.Represents n B a.q ∧ Series.charge n A B ≤ 1/10^21

lemma Small.norm (h : a.Small) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (a.jet z).norm ≤ 1/10^21 := by
  obtain ⟨_,_,_,hp,hq,hc⟩ := h
  exact (hp.norm hq hz).trans hc

end Pair

namespace Approx
open Pair

structure Smooth (a : Approx) : Prop where
  M : a.M.Smooth
  G : a.G.Smooth
  Q : ∀ k, (a.Q k).Smooth
  Y : ∀ k, (a.Y k).Smooth

def P (a : Approx) (r t : ℝ) : ℕ → Pair
  | 0 => a.M
  | k+1 => T * a.Q (k+1) + Pair.C (r*t) * a.Y (k+1)

lemma Smooth.P {a : Approx} (ha : a.Smooth) (r t : ℝ) (k : ℕ) : (a.P r t k).Smooth := by
  cases k with
  | zero => exact ha.M
  | succ k => exact (smooth_T.mul (ha.Q _)).add ((smooth_C _).mul (ha.Y _))

lemma jet_P {a : Approx} (ha : a.Smooth) (r t z : ℝ) (k : ℕ) :
    (a.P r t k).jet z = a.pJet r t z k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [P, jet_add (smooth_T.mul (ha.Q _)) ((smooth_C _).mul (ha.Y _)),
      jet_mul smooth_T (ha.Q _), jet_mul (smooth_C _) (ha.Y _), jet_T, jet_C]
    rfl

def yResidual (a : Approx) (r t U : ℝ) (k : ℕ) :=
  Pair.C (r*(1-t)) * (Pair.C (1+((k:ℝ)-1)*t) * (a.Y (k+1) + X U * a.Q (k+1)) -
    Pair.C ((k:ℝ)*(r*t)) * a.P r t (k-1) - T.pow k)

def qResidual (a : Approx) (r t U : ℝ) (k : ℕ) :=
  let A := T - Pair.C (r*t) * X U
  let S := Pair.C 1 - Pair.C t * (X U).pow 2
  Pair.C ((r*(1-t))^2) * (Pair.C (1+(k:ℝ)*t) * (S * a.Q (k+2)) -
    Pair.C (1-t) * (A * a.P r t k) -
    Pair.C k * ((Pair.C t * A.pow 2 + S * Pair.C ((r*t)^2)) * a.Q k) -
    (Pair.C (r*t) - Pair.C t * X U * T) * T.pow k)

variable {a : Approx} (ha : a.Smooth) (r t U z : ℝ) (k : ℕ)
include ha

local macro "transfer_row" h:ident : tactic => `(tactic| (
  simp (disch := repeat' first
    | apply Pair.Smooth.add
    | apply Pair.Smooth.sub
    | apply Pair.Smooth.mul
    | apply Pair.Smooth.pow
    | apply smooth_T
    | apply smooth_C
    | apply smooth_X
    | apply Smooth.P $h
    | apply Smooth.Q $h
    | apply Smooth.Y $h) only
    [jet_add, jet_sub, jet_mul, jet_pow, jet_C, jet_X, jet_T, jet_P $h]
  <;> rfl))

lemma jet_yResidual : (a.yResidual r t U k).jet z = a.yDefect r t U z k := by
  unfold yResidual
  transfer_row ha

lemma jet_qResidual : (a.qResidual r t U k).jet z = a.qDefect r t U z k := by
  unfold qResidual
  transfer_row ha

end Approx

theorem rows_of_series {a : Approx} {r t U z : ℝ} {d : ℕ} (ha : a.Smooth)
    (hy : ∀ k ≤ d, (a.yResidual r t U k).Small)
    (hq : ∀ k < d, (a.qResidual r t U k).Small) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Rows d r t U z a := by
  constructor
  · intro k hk
    rw [← Approx.jet_yResidual ha]
    exact (hy k hk).norm hz
  · intro k hk
    rw [← Approx.jet_qResidual ha]
    exact (hq k hk).norm hz

end SphericalCovering.AngularLoss.Exterior.C16.JetAssembly
