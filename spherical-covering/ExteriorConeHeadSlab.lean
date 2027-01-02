module

public import ExteriorConeIntegerElevation
public import ExteriorConeBands
public import ExteriorConeSeedModes
import all ExteriorLaurentGrid

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
open SignedControl Laurent Ops Finset

namespace Head

/-- Absent terms cost neither a monomial shift nor a denominator alignment. -/
abbrev Term := Option (Laurent 25 127)

def join : Term → Term → Term
  | none, r => r
  | some p, none => some p
  | some p, some q => some (p+q)

def collect : (n : ℕ) → (Fin n → Term) → Term
  | 0, _ => none
  | n+1, f => join (f 0) (collect n (fun j => f j.succ))

def radialFactor (i : ℕ) := if i = 0 then 1 else 2

def term (i j l : ℕ) (a : ℤ) : Term :=
  if a = 0 then none else some (rat a (2^49 * radialFactor i) * xMode j * Seed.zMode l)

end Head

variable {dR dt dT dx : ℕ}

def headBand (head : Net dR dt dT dx) (channel : SignedControl.Control → ℤ) (k : ℕ) : Band := fun i =>
  if h : i < dR+1 ∧ k < dx+1 then
    (Head.collect (dt+1) fun j => Head.collect (dT+1) fun l =>
      Head.term i j l (channel ((head ⟨i,h.1⟩ j)[l.val*(dx+1)+k]?.getD default))).getD 0
  else 0

noncomputable section
variable {u v : ℂ} {p : Tensor.Point}

namespace Head

private def Holds (u v : ℂ) : Term → ℝ → Prop
  | none, z => z = 0
  | some b, z => Eval u v b (z:ℂ)

private lemma get {t : Term} {z : ℝ} (h : Holds u v t z) : Eval u v (t.getD 0) (z:ℂ) := by
  cases t with
  | none => simpa [show z = 0 from h] using eval_zero (s := 25) (w := 127) u v
  | some b => exact h

private lemma joined {r t : Term} {z w : ℝ} (hr : Holds u v r z) (ht : Holds u v t w) :
    Holds u v (join r t) (z+w) := by
  cases r with
  | none => rw [show z = 0 from hr, zero_add]; exact ht
  | some b =>
    cases t with
    | none => rw [show w = 0 from ht, add_zero]; exact hr
    | some c =>
      change Eval u v (b+c) ((z+w:ℝ):ℂ)
      rw [Complex.ofReal_add]
      exact Eval.add hr ht

private lemma collected {n : ℕ} (f : Fin n → Term) (g : Fin n → ℝ)
    (h : ∀ j, Holds u v (f j) (g j)) : Holds u v (collect n f) (∑ j, g j) := by
  induction n with
  | zero => simp [collect, Holds]
  | succ n ih =>
    rw [collect, Fin.sum_univ_succ]
    exact joined (h 0) (ih _ _ fun j => h j.succ)

private lemma evalX {t : ℝ} (hu : ‖u‖ = 1) (ht : u+u⁻¹ = 2*(t:ℂ)) (j : ℕ) :
    Eval u v (xMode j : Laurent 25 127) (cheb t j) := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  refine ⟨show 0 < 2 by decide,_,(Models.xPow (2*j)).add Models.one,?_⟩
  simp [xMode,map_pow,atX,two_mul]
  rw [mul_comm _ (2:ℂ),symmetric hn ht j,pow_add,inv_pow]
  field_simp

private lemma evalY {t : ℝ} (hv : ‖v‖ = 1) (ht : v+v⁻¹ = 2*(t:ℂ)) (l : ℕ) :
    Eval u v (Seed.zMode l : Laurent 25 127) (cheb t l) := by
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  refine ⟨show 0 < 2 by decide,_,(Models.yPow (2*l)).add Models.one,?_⟩
  simp [Seed.zMode,map_pow,atY,two_mul]
  rw [mul_comm _ (2:ℂ),symmetric hn ht l,pow_add,inv_pow]
  field_simp

private lemma term_eval {t T : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ht : u+u⁻¹ = 2*(t:ℂ)) (hT : v+v⁻¹ = 2*(T:ℂ)) (i j l : ℕ) (a : ℤ) :
    Holds u v (term i j l a) ((a:ℝ)/2^49 * cheb t j * cheb T l / radialFactor i) := by
  unfold term
  split
  · next h => simp [Holds,h]
  have hd : 0 < 2^49 * radialFactor i := by unfold radialFactor; split <;> positivity
  rw [Holds]
  convert ((eval_rat u v a hd).mul (evalX hu ht j)).mul (evalY hv hT l) using 1
  push_cast
  ring

private def cell (p : Tensor.Point) (C : Tensor dR dt dT dx) (i k : ℕ) : ℝ :=
  if h : i < dR+1 ∧ k < dx+1 then
    ∑ j, ∑ l, C ⟨i,h.1⟩ j l ⟨k,h.2⟩ * cheb (2*p.t.val-1) j * cheb (2*p.T.val-1) l
  else 0

private lemma cell_eval (head : Net dR dt dT dx) (channel : SignedControl.Control → ℤ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ht : u+u⁻¹ = 2*((2*p.t.val-1:ℝ):ℂ))
    (hT : v+v⁻¹ = 2*((2*p.T.val-1:ℝ):ℂ)) (i k : ℕ) :
    Eval u v (headBand head channel k i)
      ((cell p (head.headTicks channel) i k / radialFactor i : ℝ):ℂ) := by
  unfold headBand cell
  split
  · simp only [sum_div]
    apply get
    apply collected
    intro j
    apply collected
    intro l
    exact term_eval hu hv ht hT _ _ _ _
  simp only [zero_div, Complex.ofReal_zero]
  exact eval_zero _ _

private lemma radial (X : ℝ) (g : ℕ → ℝ) :
    Outer.eval 9 X (fun i => ((g i / radialFactor i : ℝ):ℂ)) =
      ((∑ i ∈ range 10, g i * cheb X i : ℝ):ℂ) := by
  rw [Outer.eval, sum_range_succ' (fun i => g i * cheb X i) 9, add_comm (∑ _ ∈ range 9, _)]
  simp only [radialFactor, ite_true, Nat.succ_ne_zero, ite_false, cheb, Nat.cast_one, div_one,
    mul_one, Complex.ofReal_add, Complex.ofReal_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

private lemma unpad {m n : ℕ} (h : m ≤ n) (g : ℕ → ℝ) (hz : ∀ i, m ≤ i → g i = 0) :
    ∑ i ∈ range n, g i = ∑ i : Fin m, g i := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (sum_subset (range_mono h) fun i _ hi => hz i (not_lt.mp (mt mem_range.mpr hi))).symm

private lemma reorder (p : Tensor.Point) (C : Tensor dR dt dT dx) (hR : dR ≤ 9) (hx : dx ≤ 31) :
    Tensor.chebSum p C = ∑ k ∈ range 32, (∑ i ∈ range 10,
      cell p C i k * cheb (2*p.R.val-1) i) * cheb (2*p.x.val-1) k := by
  rw [unpad (Nat.succ_le_succ hx)]
  · unfold Tensor.chebSum
    conv_rhs =>
      arg 2; ext k
      rw [unpad (Nat.succ_le_succ hR) _ (by intro i hi; simp [cell, not_lt.mpr hi]), sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [cell, i.isLt, Fin.isLt, and_self, dite_true, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
  intro k hk
  simp [cell, not_lt.mpr hk]

end Head

theorem headBand_realizes (head : Net dR dt dT dx) (channel : SignedControl.Control → ℤ) (p : Tensor.Point)
    (hR : dR ≤ 9) (hx : dx ≤ 31) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ht : u+u⁻¹ = 2*((2*p.t.val-1:ℝ):ℂ)) (hT : v+v⁻¹ = 2*((2*p.T.val-1:ℝ):ℂ)) :
    ∃ z : ℕ → ℂ, (∀ k, Realizes u v (2*p.R.val-1) 9 (headBand head channel k) (z k)) ∧
      Tensor.chebSum p (head.headTicks channel) =
        ∑ k ∈ range 32, (z k).re * cheb (2*p.x.val-1) k := by
  let g := fun k i => Head.cell p (head.headTicks channel) i k
  refine ⟨fun k => ((∑ i ∈ range 10, g k i * cheb (2*p.R.val-1) i : ℝ):ℂ), ?_, ?_⟩
  · intro k
    refine ⟨fun i => ((g k i / Head.radialFactor i : ℝ):ℂ),
      fun i => Head.cell_eval head channel hu hv ht hT i k, ?_, Head.radial _ _⟩
    intro i hi
    simp only [g, Head.cell, show ¬ i < dR+1 by omega, false_and, dite_false, zero_div,
      Complex.ofReal_zero]
  simp only [Complex.ofReal_re]
  exact Head.reorder p _ hR hx

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
