module

public import AngularFamilyBall
public import AngularFamilyCharge
public import AngularFamilyC
import all AngularRootIntegerDot

/-! Exact signed row arithmetic at a common dyadic precision. A moment
coefficient multiplies a whole integer parameter row, once. Only the
propagated radii are charged before cancellation; the midpoint is charged
after subtraction of the aligned dyadic target. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Dot
open Finset IntegerMatrix Power Radial

variable {b i k j d : ℕ} {s : Samples}

def sample (n d i : ℕ) (f : ℕ → Ball) : Ball :=
  if d ≤ i ∧ i-d < n then f (i-d) else ⟨0,0⟩

private lemma sample_has {n : ℕ} {v : ℕ → Ball} {x : ℕ → ℝ}
    (h : d ≤ i → i-d < n → (v (i-d)).Has b (x (i-d))) (hz : ∀ l, ¬l < n → x l = 0) :
    (sample n d i v).Has b (shift d x i) := by
  unfold sample shift
  by_cases hd : d ≤ i
  · rw [ite_eq_left hd]
    by_cases hi : i-d < n
    · rw [ite_eq_left ⟨hd,hi⟩]; exact h hd hi
    simp [hi,Ball.Has,hz _ hi]
  simp [hd,Ball.Has]

private lemma sample_X (hs : s.Valid b i) {m : ℕ} (hm : m ≤ 31) (hj : j ≤ m) (hd : d ≤ 31) :
    (sample 1121 d i (s.X m j)).Has b (shift d (X m j) i) :=
  sample_has (fun _ hl => hs.X m hm j hj _ (Nat.sub_le _ _) (by omega) hl)
    (fun l hl => by rw [X,ite_eq_right hl])

private lemma sample_M (hs : s.Valid b i) {m : ℕ} (hm : m ≤ 31) (hj : j ≤ m) (hd : d ≤ 30) :
    (sample 1122 d i (s.M m j)).Has b (shift d (M m j) i) :=
  sample_has (fun _ hl => hs.M m hm j hj _ (Nat.sub_le _ _) (by omega) hl)
    (fun l hl => by rw [M,ite_eq_right hl])

def opposite (v : Ball) : Ball := ⟨-v.mid,v.err⟩

private lemma negative {v : Ball} {x : ℝ} (hv : v.Has b x) : (opposite v).Has b (-x) := by
  simpa only [Ball.Has,opposite,Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm] using hv

private lemma mass_bound (v : List ℤ) (n : ℕ) :
    (∑ a ∈ range n, |((v[a]?.getD 0 : ℤ):ℝ)|) ≤ Edge.mass v := by
  induction n generalizing v with
  | zero =>
    have h : 0 ≤ Edge.mass v := by
      induction v with
      | nil => exact le_rfl
      | cons x xs ih => exact add_nonneg (abs_nonneg _) ih
    simpa using (show (0:ℝ) ≤ Edge.mass v by exact_mod_cast h)
  | succ n ih =>
    cases v with
    | nil => simp [Edge.mass]
    | cons x xs =>
      rw [sum_range_succ',Edge.mass,Int.cast_add,Int.cast_abs]
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
      rw [add_comm]
      exact add_le_add le_rfl (ih xs)

structure Acc where
  mid : List ℤ
  err : ℤ

namespace Acc

def empty : Acc := ⟨[],0⟩

/-- Skip the expensive parameter row for an exactly zero input, including
negative radial orders and the zero suffix of every moment stream. -/
def push (u : Acc) (p : List ℤ) (v : Ball) : Acc :=
  ⟨if v.mid = 0 then u.mid else axpy v.mid p u.mid,
   if v.err = 0 then u.err else v.err * Edge.mass p + u.err⟩

def foldRows (step : ℕ → Acc → Acc) : ℕ → Acc → Acc
  | 0, u => u
  | n+1, u => foldRows step n (step n u)

def Controls (u : Acc) (b : ℕ) (f : ℕ → ℝ) : Prop :=
  (∑ a ∈ range 54, |(2:ℝ)^b * denominator * f a - (u.mid[a]?.getD 0 : ℤ)|) ≤ u.err

private lemma empty_controls (b : ℕ) : empty.Controls b (fun _ => 0) := by
  simp [Controls,empty]

private lemma Controls.push_controls {u : Acc} {f : ℕ → ℝ} {v : Ball} {x : ℝ}
    (hu : u.Controls b f) (p : List ℤ) (hv : v.Has b x) :
    (u.push p v).Controls b (fun a => entry p a*x + f a) := by
  have hd : (0:ℝ) < denominator := by exact_mod_cast denominator_pos
  have hm (a : ℕ) : (u.push p v).mid[a]?.getD 0 = v.mid * p[a]?.getD 0 + u.mid[a]?.getD 0 := by
    simp only [push]
    split
    · next h => rw [h,zero_mul,zero_add]
    · exact axpy_eq _ _ _ _
  have he : (u.push p v).err = v.err * Edge.mass p + u.err := by
    simp only [push]
    split
    · next h => rw [h,Nat.cast_zero,zero_mul,zero_add]
    · rfl
  unfold Controls
  rw [he,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  have hp : (∑ a ∈ range 54, |((p[a]?.getD 0 : ℤ):ℝ)| * |(2:ℝ)^b*x - v.mid|) ≤
      (v.err:ℝ) * Edge.mass p := by
    rw [← sum_mul,mul_comm _ (Edge.mass p : ℝ)]
    have hb := mass_bound p 54
    exact mul_le_mul hb hv (abs_nonneg _) ((sum_nonneg fun _ _ => abs_nonneg _).trans hb)
  refine le_trans ?_ (add_le_add hp hu)
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  simp only [hm,Int.cast_add,Int.cast_mul,← abs_mul,entry]
  apply le_trans _ (abs_add_le _ _)
  apply le_of_eq
  congr 1
  field_simp
  ring

private lemma fold_controls (step : ℕ → Acc → Acc) (g : ℕ → ℕ → ℝ) (n : ℕ)
    (h : ∀ k ∈ range n, ∀ {u : Acc} {f : ℕ → ℝ}, u.Controls b f →
      (step k u).Controls b (fun a => g k a + f a))
    {u : Acc} {f : ℕ → ℝ} (hu : u.Controls b f) :
    (foldRows step n u).Controls b (fun a => (∑ k ∈ range n, g k a) + f a) := by
  induction n generalizing u f with
  | zero => simpa only [foldRows,range_zero,sum_empty,zero_add] using hu
  | succ n ih =>
    simp only [foldRows,sum_range_succ,add_assoc]
    exact ih (fun k hk => h k (range_mono (Nat.le_succ n) hk)) (h n (by simp) hu)

end Acc

open Dot.Acc

def pair (s : Samples) (i k j : ℕ) (u : Acc) : Acc :=
  let a := sample 1121 (k-j) i (s.X (k+1) (j+1))
  let b := sample 1121 (k-j+1) i (s.X (k+1) j)
  let d := sample 1122 (k-j) i (s.M (k+1) j)
  (((u.push (factor c k j false) (opposite d)).push (factor h k j false) (opposite b)).push
    (factor h k j true) a)

private noncomputable def term (i k j a : ℕ) :=
  entry (factor h k j true) a * shift (k-j) (X (k+1) (j+1)) i -
  entry (factor h k j false) a * shift (k-j+1) (X (k+1) j) i -
  entry (factor c k j false) a * shift (k-j) (M (k+1) j) i

private lemma pair_controls (hs : s.Valid b i) (hk : k ∈ range 31) (hj : j ∈ range (k+1))
    {u : Acc} {f : ℕ → ℝ} (hu : u.Controls b f) :
    (pair s i k j u).Controls b (fun a => term i k j a + f a) := by
  have hk' := mem_range.mp hk
  have hj' := mem_range.mp hj
  have hm : k+1 ≤ 31 := by omega
  have hd := sample_M hs hm (show j ≤ k+1 by omega) (show k-j ≤ 30 by omega)
  have hb := sample_X hs hm (show j ≤ k+1 by omega) (show k-j+1 ≤ 31 by omega)
  have ha := sample_X hs hm (show j+1 ≤ k+1 by omega) (show k-j ≤ 31 by omega)
  have h₁ := hu.push_controls (factor c k j false) (negative hd)
  have h₂ := h₁.push_controls (factor h k j false) (negative hb)
  simpa only [term,pair,mul_neg,sub_eq_add_neg,add_assoc] using
    h₂.push_controls (factor h k j true) ha

/-- Signed midpoint and total propagated input radius for all 54 columns. -/
def dot (s : Samples) (i : ℕ) : Acc :=
  let u := foldRows (fun k => foldRows (pair s i k) (k+1)) 31 empty
  let v := u.push [denominator] (opposite (sample 1121 0 i (s.X 0 0)))
  v.push (factor [price] 0 0 false) (sample 1121 0 i s.G)

theorem dot_controls (hs : s.Valid b i) : (dot s i).Controls b (uxPower i) := by
  have hu := fold_controls (fun k => foldRows (pair s i k) (k+1))
    (fun k a => ∑ j ∈ range (k+1), term i k j a) 31
    (fun k hk _ _ hv => fold_controls _ (term i k) _ (fun j hj => pair_controls hs hk hj) hv)
    (empty_controls b)
  have hx := sample_X hs (by decide : 0 ≤ 31) (le_refl 0) (by decide : 0 ≤ 31)
  have hg : (sample 1121 0 i s.G).Has b (shift 0 G i) :=
    sample_has (fun _ hl => hs.G hl) (fun l hl => by rw [G,ite_eq_right hl])
  have he (a : ℕ) : entry [denominator] a * (-X 0 0 i) = -(if a = 0 then X 0 0 i else 0) := by
    have hd : (0:ℝ) < denominator := by exact_mod_cast denominator_pos
    cases a <;> simp [entry,hd.ne']
  have h₀ (x : ℕ → ℝ) : shift 0 x i = x i := by simp [shift]
  unfold uxPower
  simpa only [dot,term,h₀,he,sub_eq_add_neg,add_assoc,add_zero] using
    (hu.push_controls [denominator] (negative hx)).push_controls (factor [price] 0 0 false) hg

/-- The scale aligned with the table's 240 dyadic bits. -/
def scale (b : ℕ) : ℤ := denominator * 2^(b-240)

def cost (s : Samples) (b i : ℕ) : ℤ :=
  let u := dot s i
  Edge.mass (axpy (-scale b) ((uxTable.rows[i]?.getD []).take 25) u.mid) + u.err

def check (s : Samples) (b i : ℕ) : Bool := Charge.check i (scale b) (cost s b i)

theorem enclosed (hb : 240 ≤ b) (hs : s.Valid b i) :
    Charge.Enclosed i (scale b) (cost s b i) := by
  let u := dot s i
  let v := (uxTable.rows[i]?.getD []).take 25
  have hu : u.Controls b (uxPower i) := dot_controls hs
  have hv (a : ℕ) : v[a]?.getD 0 = Charge.target i a := by
    unfold v
    rw [List.getElem?_take,Charge.target]
    split <;> rfl
  have he : (2:ℝ)^240 * scale b = 2^b * (denominator:ℝ) := by
    rw [scale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_left_comm,← pow_add,
      Nat.add_sub_of_le hb,mul_comm]
  unfold Charge.Enclosed cost
  rw [Int.cast_add]
  refine le_trans ?_ (add_le_add (mass_bound (axpy (-scale b) v u.mid) 54) hu)
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [he,axpy_eq,hv,Int.cast_add,Int.cast_mul,Int.cast_neg]
  apply le_trans _ (abs_add_le _ _)
  apply le_of_eq
  congr 1
  ring

theorem certified (hb : 240 ≤ b) (hs : s.Valid b i) (hc : check s b i = true) :
    ∃ t e, Charge.Enclosed i t e ∧ Charge.check i t e = true :=
  ⟨scale b,cost s b i,enclosed hb hs,hc⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Dot
