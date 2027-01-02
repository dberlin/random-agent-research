module

public import ExteriorConeSignedReduction

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.SignedControl
open BernsteinCone Laurent.Z.Bank

/-- Signed numerators in channel order A,J,V,W. Each slice fixes the radius
and reciprocal dimension; the last coordinate varies fastest. -/
structure Control where
  A : ℤ
  J : ℤ
  V : ℤ
  W : ℤ
  deriving Inhabited

/-- Uniform error allowances, including the model margins, in 2⁻⁴⁹ ticks. -/
structure Errors where
  A : ℕ
  J : ℕ
  V : ℕ
  W : ℕ

abbrev Net (dR dt _dT _dx : ℕ) := Fin (dR+1) → Fin (dt+1) → List Control

def factor (dR dt dT dx i j k l : ℕ) :=
  Nat.fast_choose dR i * Nat.fast_choose dt j * Nat.fast_choose dT k * Nat.fast_choose dx l

def Control.widen (c : Control) (e : Errors) (m : ℕ) : Control :=
  ⟨c.A - (e.A*m:ℕ), (c.J.natAbs + e.J*m:ℕ), (c.V.natAbs + e.V*m:ℕ), c.W - (e.W*m:ℕ)⟩

def av : Strip → ℤ | .first => 12 | .second => 25 | .third => 50
def ajNum : Strip → ℤ | .first => 7 | _ => 13
def ajDen : Strip → ℤ | .first => 50 | _ => 100

/-- The shared denominator cancels in both quadratic inequalities. -/
def Control.test (c : Control) (b : Strip) : Bool :=
  let p := c.A*c.W
  decide (0 < c.A ∧ 0 < c.W ∧ c.V*c.V < av b*p ∧ ajDen b*(c.J*c.J) < ajNum b*p)

def scan (b : Strip) (e : Errors) (dR dt dT dx i j : ℕ) : ℕ → List Control → Bool
  | t, [] => t == (dT+1)*(dx+1)
  | t, c::cs =>
    let m := factor dR dt dT dx i j (t/(dx+1)) (t%(dx+1))
    (c.widen e m).test b && scan b e dR dt dT dx i j (t+1) cs

/-- A single forward traversal checks both the signs and the exact slice length. -/
def checkSlice (b : Strip) (e : Errors) (dR dt dT dx i j : ℕ) (rows : List Control) : Bool :=
  scan b e dR dt dT dx i j 0 rows

variable {b : Strip} {e : Errors} {dR dt dT dx : ℕ}

def Net.Checked (b : Strip) (e : Errors) (net : Net dR dt dT dx) : Prop :=
  ∀ i j, checkSlice b e dR dt dT dx i.val j.val (net i j) = true

private lemma scan_sound {i j t : ℕ} {cs : List Control}
    (h : scan b e dR dt dT dx i j t cs = true) (n : ℕ) (hn : t+n < (dT+1)*(dx+1)) :
    ((cs[n]?.getD default).widen e
      (factor dR dt dT dx i j ((t+n)/(dx+1)) ((t+n)%(dx+1)))).test b = true := by
  induction cs generalizing t n with
  | nil =>
    simp only [scan, beq_iff_eq] at h
    omega
  | cons c cs ih =>
    rw [scan, Bool.and_eq_true_iff] at h
    cases n with
    | zero => exact h.1
    | succ n =>
      rw [show t+n.succ = t+1+n by omega]
      exact ih h.2 n (by omega)

lemma checkSlice_sound {i j : ℕ} {cs : List Control}
    (h : checkSlice b e dR dt dT dx i j cs = true) (k : Fin (dT+1)) (l : Fin (dx+1)) :
    ((cs[k.val*(dx+1)+l.val]?.getD default).widen e
      (factor dR dt dT dx i j k l)).test b = true := by
  have hk := Nat.mul_le_mul_right (dx+1) k.isLt
  rw [Nat.succ_mul] at hk
  unfold checkSlice at h
  have hh := scan_sound h (k.val*(dx+1)+l.val) (by omega)
  rw [zero_add, Nat.mul_comm k.val (dx+1), Nat.mul_add_div (by omega : 0 < dx+1),
    Nat.div_eq_of_lt l.isLt, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt,
    Nat.mul_comm (dx+1) k.val] at hh
  exact hh

noncomputable section

def ticks (n : ℕ) : ℝ := n / 2^49

def unit (m : ℕ) : ℝ := 2^49 * (m:ℝ)

lemma factor_pos (i : Fin (dR+1)) (j : Fin (dt+1)) (k : Fin (dT+1)) (l : Fin (dx+1)) :
    0 < factor dR dt dT dx i j k l := by
  simp only [factor, ← Nat.choose_eq_fast_choose]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (Nat.le_of_lt_succ i.isLt))
    (Nat.choose_pos (Nat.le_of_lt_succ j.isLt))) (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)))
    (Nat.choose_pos (Nat.le_of_lt_succ l.isLt))

lemma Control.test_sound {c : Control} (h : c.test b = true) {D : ℝ} (hd : 0 < D) :
    Feasible b (c.A/D) (c.W/D) (c.V/D) (c.J/D) := by
  simp only [test, decide_eq_true_eq] at h
  obtain ⟨ha,hw,hv,hj⟩ := h
  have hA : (0:ℝ) < c.A := by exact_mod_cast ha
  have hW : (0:ℝ) < c.W := by exact_mod_cast hw
  have hV := (Int.cast_lt (R := ℝ)).mpr hv
  have hJ := (Int.cast_lt (R := ℝ)).mpr hj
  push_cast at hV hJ
  have h₁ : (av b:ℝ) = b.b.av := by cases b <;> norm_num [av, Strip.b]
  have h₂ : (ajNum b:ℝ) = (ajDen b:ℝ)*b.b.aj := by cases b <;> norm_num [ajNum, ajDen, Strip.b]
  have h₃ : (0:ℝ) < ajDen b := by cases b <;> norm_num [ajDen]
  rw [h₁] at hV
  rw [h₂, mul_assoc] at hJ
  have hj' := lt_of_mul_lt_mul_left hJ h₃.le
  refine ⟨(div_pos hA hd).le, (div_pos hW hd).le, ?_, ?_⟩
  · field_simp
    exact le_of_lt (by simpa only [sq, mul_assoc] using hV)
  · field_simp
    exact le_of_lt (by simpa only [sq, mul_assoc] using hj')

lemma Control.widen_sound {c : Control} {m : ℕ} (hm : 0 < m) (h : (c.widen e m).test b = true) :
    Feasible b (c.A/unit m - ticks e.A) (c.W/unit m - ticks e.W)
      (|c.V/unit m| + ticks e.V) (|c.J/unit m| + ticks e.J) := by
  have hd : 0 < unit m := by unfold unit; positivity
  have he (n : ℕ) : ((n*m:ℕ):ℝ) / unit m = ticks n := by
    unfold unit ticks
    rw [Nat.cast_mul, mul_div_mul_right _ _ (by positivity : (m:ℝ) ≠ 0)]
  have ht := test_sound h hd
  simp only [widen, Nat.cast_add, Int.natCast_natAbs, Int.cast_sub, Int.cast_add,
    Int.cast_abs, Int.cast_natCast, sub_div, add_div, he] at ht
  rw [abs_div, abs_div, abs_of_pos hd]
  exact ht

namespace Net

variable {net : Net dR dt dT dx} {p : Tensor.Point} {o : SignedOutputs}

def raw (net : Net dR dt dT dx) (channel : Control → ℤ) : Tensor dR dt dT dx :=
  fun i j k l => (channel ((net i j)[k.val*(dx+1)+l.val]?.getD default) : ℝ) /
    unit (factor dR dt dT dx i j k l)

lemma pointwise (hc : Checked b e net) (i : Fin (dR+1)) (j : Fin (dt+1))
    (k : Fin (dT+1)) (l : Fin (dx+1)) :
    Feasible b (net.raw Control.A i j k l - ticks e.A) (net.raw Control.W i j k l - ticks e.W)
      (|net.raw Control.V i j k l| + ticks e.V) (|net.raw Control.J i j k l| + ticks e.J) :=
  Control.widen_sound (factor_pos i j k l) (checkSlice_sound (hc i j) k l)

/-- The same four error budgets are reserved just once, before mixing,
regardless of the degrees or the local coordinates. -/
structure Bounds (e : Errors) (net : Net dR dt dT dx) (p : Tensor.Point) (o : SignedOutputs) : Prop where
  A : |Tensor.eval p (net.raw Control.A) - o.A| + o.loss + 0.0021 ≤ ticks e.A
  J : |Tensor.eval p (net.raw Control.J) - o.J| + o.charge + 0.0021 ≤ ticks e.J
  V : |Tensor.eval p (net.raw Control.V) - o.V| + 0.0001 ≤ ticks e.V
  W : |Tensor.eval p (net.raw Control.W) - o.W| + 0.0001 ≤ ticks e.W

private lemma lower (p : Tensor.Point) (f : Tensor dR dt dT dx) (ε : ℝ) :
    Tensor.eval p (fun i j k l => f i j k l - ε) = Tensor.eval p f - ε := by
  simp only [Tensor.eval, Weights.mean_sub, Weights.mean_const]

private lemma upper (p : Tensor.Point) (f : Tensor dR dt dT dx) (ε : ℝ) :
    |Tensor.eval p f| + ε ≤ Tensor.eval p (fun i j k l => |f i j k l| + ε) := by
  have step {ι : Type} [Fintype ι] (w : Weights ι) {g h : ι → ℝ}
      (hs : ∀ i, |g i| ≤ h i) : |w.mean g| ≤ w.mean h :=
    (w.abs_mean_le _).trans (w.mean_mono hs)
  simp only [Tensor.eval, Weights.mean_add, Weights.mean_const]
  apply add_le_add_left
  apply step
  intro i
  apply step
  intro j
  apply step
  intro k
  exact Weights.abs_mean_le _ _

theorem feasible (hc : Checked b e net) (hb : Bounds e net p o) :
    Feasible b (o.A - o.loss - 0.0021) (o.W - 0.0001) (|o.V| + 0.0001)
      (|o.J| + o.charge + 0.0021) := by
  have h := Tensor.feasible p (pointwise hc)
  apply h.widen
  · rw [lower]
    linarith only [hb.A, le_abs_self (Tensor.eval p (net.raw Control.A) - o.A)]
  · rw [lower]
    linarith only [hb.W, le_abs_self (Tensor.eval p (net.raw Control.W) - o.W)]
  · rw [abs_of_nonneg (by positivity : 0 ≤ |o.V| + 0.0001)]
    refine le_trans ?_ (upper p (net.raw Control.V) (ticks e.V))
    linarith only [hb.V, abs_sub_abs_le_abs_sub o.V (Tensor.eval p (net.raw Control.V)),
      abs_sub_comm o.V (Tensor.eval p (net.raw Control.V))]
  · have hj : 0 ≤ o.charge := by unfold SignedOutputs.charge; positivity
    rw [abs_of_nonneg (by positivity : 0 ≤ |o.J| + o.charge + 0.0021)]
    refine le_trans ?_ (upper p (net.raw Control.J) (ticks e.J))
    linarith only [hb.J, abs_sub_abs_le_abs_sub o.J (Tensor.eval p (net.raw Control.J)),
      abs_sub_comm o.J (Tensor.eval p (net.raw Control.J))]

theorem safe {s w n : ℕ} {u : ℂ} {d : Laurent.Z.Bank} {v : Decodes d s w u}
    {K T x : ℝ} {positive : Bool} (hc : Checked b e net)
    (hb : Bounds e net p (v.groupedOutputs b n K T x positive))
    (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ)) (hs : b.Covers n K)
    (hne : x ≠ axis n K T) (hside : positive = true ↔ 0 ≤ x) :
    (v.model n K T x).Safe b n K T (axis n K T) x := by
  have h := feasible hc hb
  rw [← v.outputs_eq_grouped hu he hs hne, v.outputs_eq hu he hs hne hside,
    Model.signed_loss, Model.signed_charge] at h
  exact h

end Net
end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.SignedControl
