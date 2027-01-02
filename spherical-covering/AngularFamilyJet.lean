module

public import AngularFamilyBox
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! Radial derivatives of signed power tables. Differentiate the integer
numerators before the Bernstein conversion, retaining the original common
denominator. The second derivative is computed directly from the input. -/

namespace SphericalCovering.AngularLoss.AngularRoot.Cell.FamilyJet
open IntegerMatrix Set Finset

/-- Scale only the part of a row used by `Transform.eval`. -/
def scaled (w : ℤ) : ℕ → List ℤ → List ℤ
  | 0, _ | _+1, [] => []
  | k+1, x::xs => w*x :: scaled w k xs

def rows (weight : ℕ → ℤ) (width : ℕ) : ℕ → ℕ → List (List ℤ) → List (List ℤ)
  | _, 0, _ | _, _+1, [] => []
  | i, k+1, x::xs => scaled (weight i) width x :: rows weight width (i+1) k xs

/-- Row `i` is `(i+1)` times source row `i+1`. -/
def first (dr dz : ℕ) (p : List (List ℤ)) : List (List ℤ) :=
  rows (fun i => i+1) (dz+1) 0 dr p.tail

/-- Row `i` is `(i+1)(i+2)` times source row `i+2`. -/
def second (dr dz : ℕ) (p : List (List ℤ)) : List (List ℤ) :=
  rows (fun i => (i+1)*(i+2)) (dz+1) 0 (dr-1) p.tail.tail

/-- Constant radial polynomials need no first-derivative matrix. -/
def scan₁ (dr dz : ℕ) (den num scale : ℤ) (p : List (List ℤ)) : Bool :=
  if dr = 0 then decide (0 < den ∧ 0 ≤ num ∧ 0 < scale)
  else FamilyBox.scan (dr-1) dz den num scale (first dr dz p)

/-- Constant and affine radial polynomials need no second-derivative matrix. -/
def scan₂ (dr dz : ℕ) (den num scale : ℤ) (p : List (List ℤ)) : Bool :=
  if dr ≤ 1 then decide (0 < den ∧ 0 ≤ num ∧ 0 < scale)
  else FamilyBox.scan (dr-2) dz den num scale (second dr dz p)

variable {dr dz i j k width : ℕ} {den num scale : ℤ} {p : List (List ℤ)} {r z : ℝ}

private lemma scaled_eq (w : ℤ) (xs : List ℤ) (hj : j < width) :
    (scaled w width xs)[j]?.getD 0 = w * xs[j]?.getD 0 := by
  induction width generalizing j xs with
  | zero => omega
  | succ width ih =>
    cases xs with
    | nil => simp [scaled]
    | cons x xs =>
      cases j with
      | zero => rfl
      | succ j => exact ih xs (by omega : j < width)

private lemma rows_eq (w : ℕ → ℤ) (start k i : ℕ) (p : List (List ℤ)) (hj : j < width) :
    ((rows w width start k p)[i]?.getD [])[j]?.getD 0 =
      if i < k then w (start+i) * (p[i]?.getD [])[j]?.getD 0 else 0 := by
  induction k generalizing start i p with
  | zero => simp [rows]
  | succ k ih =>
    cases p with
    | nil => simp [rows]
    | cons x xs =>
      cases i with
      | zero => simpa [rows] using scaled_eq (w start) x hj
      | succ i =>
        rw [rows,List.getElem?_cons_succ,ih]
        simp [Nat.add_assoc, Nat.add_comm 1 i]

lemma coeff_first (dr dz : ℕ) (den : ℤ) (p : List (List ℤ)) (i : ℕ) (hj : j ≤ dz) :
    coeff₂ den (first dr dz p) i j =
      if i < dr then ((i:ℝ)+1) * coeff₂ den p (i+1) j else 0 := by
  unfold first coeff₂
  rw [rows_eq _ _ _ _ _ (Nat.lt_succ_of_le hj)]
  split <;> simp [List.getElem?_tail,mul_div_assoc]

lemma coeff_second (dr dz : ℕ) (den : ℤ) (p : List (List ℤ)) (i : ℕ) (hj : j ≤ dz) :
    coeff₂ den (second dr dz p) i j =
      if i < dr-1 then ((i:ℝ)+1) * coeff₂ den (first dr dz p) (i+1) j else 0 := by
  rw [coeff_first _ _ _ _ _ hj]
  unfold second coeff₂
  rw [rows_eq _ _ _ _ _ (Nat.lt_succ_of_le hj)]
  by_cases h : i < dr-1
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (by omega : i+1 < dr)]
    simp only [List.getElem?_tail,zero_add,Int.cast_mul,Int.cast_add,Int.cast_natCast,
      Int.cast_one,Int.cast_ofNat,Nat.cast_add,Nat.cast_one]
    ring
  · rw [ite_eq_right h,ite_eq_right h]; simp

/-- Radial differentiation in the power basis, with a zero constant table
when the degree is zero. This identity holds on the whole real line. -/
theorem hasDerivAt_eval {c d : ℕ → ℕ → ℝ}
    (h : ∀ i, ∀ j ≤ dz, d i j = if i < dr then ((i:ℝ)+1)*c (i+1) j else 0) (r z : ℝ) :
    HasDerivAt (fun x => Transform.eval dr dz c x z) (Transform.eval (dr-1) dz d r z) r := by
  have hd : HasDerivAt (fun x => Transform.eval dr dz c x z)
      (∑ i ∈ range (dr+1), ∑ j ∈ range (dz+1), c i j * ((i:ℝ)*r^(i-1)) * z^j) r :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((hasDerivAt_pow i r).const_mul (c i j)).mul_const (z^j)
  refine hd.congr_deriv ?_
  rw [sum_range_succ' (n := dr),Transform.eval]
  simp only [Nat.cast_zero,zero_mul,mul_zero,sum_const_zero,add_zero]
  cases dr with
  | zero =>
    simp only [Nat.zero_sub,zero_add,range_one,sum_singleton,range_zero,sum_empty]
    symm
    exact sum_eq_zero fun j hj => by simp [h 0 j (Nat.le_of_lt_succ (mem_range.mp hj))]
  | succ dr =>
    rw [Nat.add_sub_cancel]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [h i j (Nat.le_of_lt_succ (mem_range.mp hj)),ite_eq_left (mem_range.mp hi)]
    push_cast
    ring

theorem hasDerivAt_first (dr dz : ℕ) (den : ℤ) (p : List (List ℤ)) (r z : ℝ) :
    HasDerivAt (fun x => Transform.eval dr dz (coeff₂ den p) x z)
      (Transform.eval (dr-1) dz (coeff₂ den (first dr dz p)) r z) r :=
  hasDerivAt_eval (fun i _ hj => coeff_first dr dz den p i hj) r z

theorem hasDerivAt_second (dr dz : ℕ) (den : ℤ) (p : List (List ℤ)) (r z : ℝ) :
    HasDerivAt (deriv (fun x => Transform.eval dr dz (coeff₂ den p) x z))
      (Transform.eval (dr-2) dz (coeff₂ den (second dr dz p)) r z) r := by
  rw [show deriv (fun x => Transform.eval dr dz (coeff₂ den p) x z) =
    (fun x => Transform.eval (dr-1) dz (coeff₂ den (first dr dz p)) x z) from
      funext fun x => (hasDerivAt_first dr dz den p x z).deriv]
  exact hasDerivAt_eval (fun i _ hj => coeff_second dr dz den p i hj) r z

private lemma zero_bound (hs : decide (0 < den ∧ 0 ≤ num ∧ 0 < scale) = true)
    (r z : ℝ) (dz : ℕ) :
    |Transform.eval 0 dz (coeff₂ den []) r z| ≤ (num:ℝ)/scale := by
  obtain ⟨_,hn,hq⟩ := of_decide_eq_true hs
  simpa [Transform.eval,coeff₂] using (show (0:ℝ) ≤ (num:ℝ)/scale by positivity)

theorem sound₁ (hs : scan₁ dr dz den num scale p = true)
    (hr : r ∈ Icc (0:ℝ) 2.33) (hz : z ∈ Icc (-1:ℝ) 1) :
    |deriv (fun x => Transform.eval dr dz (coeff₂ den p) x z) r| ≤ (num:ℝ)/scale := by
  rw [(hasDerivAt_first dr dz den p r z).deriv]
  unfold scan₁ at hs
  split at hs
  · next h => subst dr; exact zero_bound hs r z dz
  · exact FamilyBox.sound hs hr hz

theorem sound₂ (hs : scan₂ dr dz den num scale p = true)
    (hr : r ∈ Icc (0:ℝ) 2.33) (hz : z ∈ Icc (-1:ℝ) 1) :
    |deriv (deriv (fun x => Transform.eval dr dz (coeff₂ den p) x z)) r| ≤ (num:ℝ)/scale := by
  rw [(hasDerivAt_second dr dz den p r z).deriv]
  unfold scan₂ at hs
  split at hs
  · next h =>
      rw [second,Nat.sub_eq_zero_of_le h,show dr-2 = 0 by omega]
      exact zero_bound hs r z dz
  · exact FamilyBox.sound hs hr hz

end SphericalCovering.AngularLoss.AngularRoot.Cell.FamilyJet
