module

public import ExteriorConeSignedControl
public import ExteriorConeTensorElevation
import all ExteriorSupport

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.SignedControl
open Finset Support

inductive Axis where
  | R | t | T | x

namespace IntegerElevation

/-- The suffix at the start of one x row. Successive rows share the traversal
of their common prefix; each individual lookup is local to a single row. -/
def suffix (dx : ℕ) (cs : List Control) : ℕ → List Control
  | 0 => cs
  | k+1 => (suffix dx cs k).drop (dx+1)

def read (dx : ℕ) (cs : List Control) (k l : ℕ) : Control :=
  (suffix dx cs k)[l]?.getD default

private lemma read_eq (dx : ℕ) (cs : List Control) (k l : ℕ) :
    read dx cs k l = cs[k*(dx+1)+l]?.getD default := by
  have h : suffix dx cs k = cs.drop (k*(dx+1)) := by
    induction k with
    | zero => simp [suffix]
    | succ k ih => rw [suffix,ih,List.drop_drop,Nat.succ_mul]
  rw [read,h,List.getElem?_drop]

/-- One signed dot product. Every matrix entry is an integer numerator;
the four binomial denominators are applied only by `Net.raw`. -/
def component (d i : ℕ) (f : Fin (d+1) → Control) (c : Control → ℤ) : ℤ :=
  zsum (fun j => c (f (Fin.ofNat (d+1) j)) * Tensor.chebNumerator d j i) (d+1)

def dot (d i : ℕ) (f : Fin (d+1) → Control) : Control :=
  let g := component d i f
  ⟨g Control.A,g Control.J,g Control.V,g Control.W⟩

def entry (a : Axis) (dR dt dT dx : ℕ) (src : Net dR dt dT dx)
    (i : Fin (dR+1)) (j : Fin (dt+1)) (k l : ℕ) : Control :=
  match a with
  | .R => dot dR i (fun u => read dx (src u j) k l)
  | .t => dot dt j (fun u => read dx (src i u) k l)
  | .T => dot dT k (fun u => read dx (src i j) u l)
  | .x => dot dx l (fun u => read dx (src i j) k u)

def same (c b : Control) := c.A == b.A && c.J == b.J && c.V == b.V && c.W == b.W

private lemma same_eq {c b : Control} : same c b = true ↔ c = b := by
  cases c; cases b
  simp [same,and_assoc]

end IntegerElevation
open IntegerElevation

/-- Check one fixed `(R,t)` slice of a single axis change. The source is the
previous certified table, not a recursive evaluation of earlier stages. -/
def checkStage (a : Axis) (dR dt dT dx : ℕ) (src dst : Net dR dt dT dx)
    (i : Fin (dR+1)) (j : Fin (dt+1)) : Bool :=
  let cs := dst i j
  cs.length == (dT+1)*(dx+1) && (List.range (dT+1)).all fun k =>
    (List.range (dx+1)).all fun l => same (read dx cs k l) (entry a dR dt dT dx src i j k l)

def Stage (a : Axis) (dR dt dT dx : ℕ) (src dst : Net dR dt dT dx) : Prop :=
  ∀ i j, checkStage a dR dt dT dx src dst i j = true

def Transformed (dR dt dT dx : ℕ) (head net : Net dR dt dT dx) : Prop :=
  ∃ p q r : Net dR dt dT dx, Stage .R dR dt dT dx head p ∧ Stage .t dR dt dT dx p q ∧
    Stage .T dR dt dT dx q r ∧ Stage .x dR dt dT dx r net

variable {dR dt dT dx : ℕ} {head net : Net dR dt dT dx}

private lemma Stage.cell {a : Axis} (h : Stage a dR dt dT dx head net)
    (i : Fin (dR+1)) (j : Fin (dt+1)) (k : Fin (dT+1)) (l : Fin (dx+1)) :
    read dx (net i j) k l = entry a dR dt dT dx head i j k l := by
  have hk := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (h i j)).2 k.val (List.mem_range.mpr k.isLt)
  exact same_eq.mp (List.all_eq_true.mp hk l.val (List.mem_range.mpr l.isLt))

noncomputable section

/-- Signed Chebyshev coefficients of the padded head, before any elevation. -/
def Net.headTicks (head : Net dR dt dT dx) (channel : Control → ℤ) : Tensor dR dt dT dx :=
  fun i j k l => (channel ((head i j)[k.val*(dx+1)+l.val]?.getD default) : ℝ) / 2^49

namespace IntegerElevation

/-- Each field projection commutes definitionally with `dot`. -/
def Projects (c : Control → ℤ) : Prop := ∀ d i f, c (dot d i f) = component d i f c

private lemma cast_dot {c : Control → ℤ} (hc : Projects c) (d i : ℕ) (f : Fin (d+1) → Control) :
    (c (dot d i f) : ℝ) = ∑ j : Fin (d+1), (c (f j):ℝ) * Tensor.chebNumerator d j i := by
  rw [hc,component,cast_zsum,← Fin.sum_univ_eq_sum_range]
  simp only [Int.cast_mul,Fin.ofNat_val_eq_self]

private lemma reverse {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    ∑ l, ∑ k, ∑ j, ∑ i, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
  simp only [sum_comm (s := (univ : Finset D)) (t := (univ : Finset C)),
    sum_comm (s := (univ : Finset D)) (t := (univ : Finset B)),
    sum_comm (s := (univ : Finset D)) (t := (univ : Finset A)),
    sum_comm (s := (univ : Finset C)) (t := (univ : Finset B)),
    sum_comm (s := (univ : Finset C)) (t := (univ : Finset A)),
    sum_comm (s := (univ : Finset B)) (t := (univ : Finset A))]

end IntegerElevation

namespace Transformed

/-- Undo the four certified contractions in reverse order. Each term has the
same denominator, including at endpoints and in degree zero. -/
theorem raw_eq (h : Transformed dR dt dT dx head net) {c : Control → ℤ} (hc : Projects c) :
    net.raw c = Tensor.elevate (head.headTicks c) := by
  obtain ⟨p,q,r,hR,ht,hT,hx⟩ := h
  funext i j k l
  rw [Net.raw,← read_eq,hx.cell i j k l,entry,cast_dot hc]
  simp only [hT.cell,entry,cast_dot hc,ht.cell,hR.cell,sum_mul,sum_div]
  rw [IntegerElevation.reverse]
  unfold Tensor.elevate
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [read_eq,Net.headTicks,unit,factor,Tensor.chebControl,Nat.cast_mul,
    Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem eval_channel (h : Transformed dR dt dT dx head net) (p : Tensor.Point)
    {c : Control → ℤ} (hc : Projects c) :
    Tensor.eval p (net.raw c) = Tensor.chebSum p (head.headTicks c) := by
  rw [h.raw_eq hc,Tensor.eval_elevate]

theorem eval_A (h : Transformed dR dt dT dx head net) (p : Tensor.Point) :
    Tensor.eval p (net.raw Control.A) = Tensor.chebSum p (head.headTicks Control.A) :=
  h.eval_channel p (fun _ _ _ => rfl)

theorem eval_J (h : Transformed dR dt dT dx head net) (p : Tensor.Point) :
    Tensor.eval p (net.raw Control.J) = Tensor.chebSum p (head.headTicks Control.J) :=
  h.eval_channel p (fun _ _ _ => rfl)

theorem eval_V (h : Transformed dR dt dT dx head net) (p : Tensor.Point) :
    Tensor.eval p (net.raw Control.V) = Tensor.chebSum p (head.headTicks Control.V) :=
  h.eval_channel p (fun _ _ _ => rfl)

theorem eval_W (h : Transformed dR dt dT dx head net) (p : Tensor.Point) :
    Tensor.eval p (net.raw Control.W) = Tensor.chebSum p (head.headTicks Control.W) :=
  h.eval_channel p (fun _ _ _ => rfl)

end Transformed
end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.SignedControl
