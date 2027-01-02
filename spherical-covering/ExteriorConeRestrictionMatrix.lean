module

public import ExteriorConeMiddleChart
public import ExteriorSupportTable
import ExteriorConeOuter
import all ExteriorSupport

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle.Restriction
open Finset Support

/-- Input mode first, then output mode, as in `Slab.transform`. -/
abbrev Matrix := ℕ → ℕ → ℤ

/-- A common denominator of 44 covers all six affine maps. -/
def slope : Strip → Bool → ℤ
  | .second, true => 21
  | .third, false => 18
  | .third, true => 26
  | _, _ => 16

def offset : Strip → Bool → ℤ
  | .first, true => 8
  | .second, true => 13
  | .third, false => -26
  | .third, true => 18
  | _, false => -24

def coeff (v : List ℤ) (j : ℕ) := v[j]?.getD 0

/-- Store symmetric Laurent coefficients, so multiplication by twice the
local coordinate just adds neighbors, with reflection at index zero. -/
def advance (a b : ℤ) (n : ℕ) (u v : List ℤ) : List ℤ :=
  (List.range (n+3)).map fun j =>
    2*b*coeff v j + a*(coeff v (j+1) + coeff v (if j = 0 then 1 else j-1)) - 44^2*coeff u j

/-- Materialize the two most recent columns once per step. Column i represents
`2*44^i*T_i((b+a*X)/44)` in the symmetric convention of `Outer.eval`. -/
def pair (a b : ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([2],[2*b,a])
  | n+1 =>
    let z := pair a b n
    (z.2,advance a b n z.1 z.2)

def column (a b : ℤ) (i : ℕ) := (pair a b i).1

def numerator (v : List ℤ) (j : ℕ) := if j = 0 then coeff v 0 else 2*coeff v j

def denominator (i : ℕ) : ℤ := 2*44^i

def exactEntry (s : Strip) (side : Bool) (i j : ℕ) : ℚ :=
  (numerator (column (slope s side) (offset s side) i) j : ℚ) / denominator i

/-- Clear denominators before taking absolute values. The budget in one
column is 16 ticks at scale 2^38, independent of individual rounding ties. -/
def checkColumn (s : Strip) (side : Bool) (matrix : Matrix) (i : ℕ) : Bool :=
  let v := column (slope s side) (offset s side) i
  let d := denominator i
  decide (zsum (fun j => |2^38*numerator v j - d*matrix i j|) 32 ≤ 16*d)

def check (s : Strip) (side : Bool) (matrix : Matrix) : Bool :=
  (List.range 32).all (checkColumn s side matrix)

noncomputable section
variable {s : Strip} {side : Bool} {matrix : Matrix} {i : ℕ} {X : ℝ}

private lemma column_length (a b : ℤ) (i : ℕ) : (column a b i).length = i+1 := by
  have h : (pair a b i).1.length = i+1 ∧ (pair a b i).2.length = i+2 := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih => exact ⟨ih.2,by simp [pair,advance]⟩
  exact h.1

private lemma coeff_zero (a b : ℤ) (n j : ℕ) (hj : n < j) : coeff (column a b n) j = 0 := by
  rw [coeff,List.getElem?_eq_none (by rw [column_length]; omega)]
  rfl

private def series (v : List ℤ) (j : ℕ) : ℂ := coeff v j

private lemma extend (n : ℕ) (X : ℝ) (c : ℕ → ℂ) (hc : c (n+1) = 0) :
    Outer.eval (n+1) X c = Outer.eval n X c := by
  rw [Outer.eval,sum_range_succ,hc,zero_mul,add_zero,Outer.eval]

private lemma advance_eval (a b : ℤ) (n : ℕ) (X : ℝ) :
    let f := fun i => Outer.eval i X (series (column a b i))
    f (n+2) = 2*((b:ℂ)+a*X)*f (n+1) - 44^2*f n := by
  let u := series (column a b n)
  let v := series (column a b (n+1))
  let w := series (column a b (n+2))
  have hu (j : ℕ) (hj : n < j) : u j = 0 := by simp only [u,series,coeff_zero a b n j hj,Int.cast_zero]
  have hv (j : ℕ) (hj : n+1 < j) : v j = 0 := by
    simp only [v,series,coeff_zero a b (n+1) j hj,Int.cast_zero]
  have hw (j : ℕ) (hj : j < n+3) :
      w j = 2*(b:ℂ)*v j + a*Outer.near v j - 44^2*u j := by
    have he : column a b (n+2) = advance a b n (column a b n) (column a b (n+1)) := rfl
    simp only [w,series,he,advance,coeff,List.getElem?_map,List.getElem?_range hj,
      Option.map_some,Option.getD_some,u,v,Outer.near,Int.cast_sub,Int.cast_add,Int.cast_mul,
      Int.cast_pow,Int.cast_ofNat]
  have h : Outer.eval (n+2) X w = 2*(b:ℂ)*Outer.eval (n+2) X v +
      a*Outer.eval (n+2) X (Outer.near v) - 44^2*Outer.eval (n+2) X u := by
    have hs := sum_congr (s₂ := range (n+2)) rfl (fun j hj => congrArg
      (fun z => z * (cheb X (j+1) : ℂ)) (hw (j+1) (by have := mem_range.mp hj; omega)))
    unfold Outer.eval
    rw [hw 0 (by omega),hs]
    simp only [sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,← mul_sum]
    ring
  rw [extend (n+1) X v (hv _ (by omega)),Outer.eval_near X v hv,
    extend (n+1) X u (hu _ (by omega)),extend n X u (hu _ (by omega))] at h
  change Outer.eval (n+2) X w = 2*((b:ℂ)+a*X)*Outer.eval (n+1) X v - 44^2*Outer.eval n X u
  rw [h]
  ring

private lemma column_eval (a b : ℤ) (i : ℕ) (X : ℝ) :
    Outer.eval i X (series (column a b i)) =
      2*(44:ℂ)^i * (cheb (((b:ℝ)+a*X)/44) i : ℂ) := by
  induction i using Nat.twoStepInduction with
  | zero => norm_num [Outer.eval,series,column,pair,coeff,cheb]
  | one =>
    norm_num [Outer.eval,series,column,pair,coeff,cheb]
    ring
  | more i h₀ h₁ =>
    have h := advance_eval a b i X
    dsimp only at h
    rw [h,h₀,h₁,cheb]
    push_cast
    ring

private lemma affine_eq (s : Strip) (side : Bool) (X : ℝ) :
    ((offset s side:ℝ)+slope s side*X)/44 =
      2*(hi s side+lo s side-1)/11 + 2*(hi s side-lo s side)/11*X := by
  cases s <;> cases side <;> norm_num [offset,slope,hi,lo,left,rightCut] <;> ring

private lemma den_pos (i : ℕ) : 0 < (denominator i : ℝ) := by
  rw [denominator,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat]
  positivity

/-- The exact rational matrix acts by affine substitution, including both
endpoints. Out-of-degree terms are identically zero. -/
theorem exact_eval (s : Strip) (side : Bool) (hi' : i < 32) (X : ℝ) :
    ∑ j ∈ range 32, (exactEntry s side i j : ℝ)*cheb X j =
      cheb (2*(hi s side+lo s side-1)/11 + 2*(hi s side-lo s side)/11*X) i := by
  let a := slope s side
  let b := offset s side
  let v := column a b i
  have hs : (∑ j ∈ range 32, (numerator v j:ℝ)*cheb X j) =
      ∑ j ∈ range (i+1), (numerator v j:ℝ)*cheb X j := by
    symm
    refine sum_subset (range_mono hi') fun j _ hj => ?_
    simp only [mem_range] at hj
    simp [numerator,show j ≠ 0 by omega,v,coeff_zero a b i j (by omega)]
  rw [← affine_eq]
  simp only [exactEntry,Rat.cast_div,Rat.cast_intCast,div_mul_eq_mul_div,← sum_div]
  rw [hs,div_eq_iff (den_pos i).ne',mul_comm _ (denominator i:ℝ)]
  apply Complex.ofReal_injective
  simp only [denominator,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← column_eval]
  rw [sum_range_succ']
  simp only [v,a,b,Outer.eval,series,numerator,Nat.succ_ne_zero,ite_false,ite_true,
    cheb,mul_one,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
    Int.cast_mul,Int.cast_ofNat,Complex.ofReal_ofNat,mul_sum,mul_assoc]
  rw [add_comm]

private lemma scale_error {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    |x/d - y/2^38| = |2^38*x-d*y|/(d*2^38) := by
  rw [← abs_of_pos (show 0 < d*2^38 by positivity),← abs_div]
  congr 1
  field_simp

private lemma residual_bound (v : List ℤ) (m : ℕ → ℤ) (n : ℕ) (d : ℤ)
    (hd : 0 < (d:ℝ)) (hc : zsum (fun j => |2^38*numerator v j - d*m j|) n ≤ 16*d) :
    ∑ j ∈ range n, |(((numerator v j:ℚ)/d:ℚ):ℝ) - (m j:ℝ)/2^38| ≤ 32/2^39 := by
  have hr := (Int.cast_le (R := ℝ)).mpr hc
  simp only [cast_zsum,Int.cast_abs,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hr
  simp only [Rat.cast_div,Rat.cast_intCast,scale_error hd,← sum_div]
  rw [div_le_iff₀ (show 0 < (d:ℝ)*2^38 by positivity)]
  exact hr.trans (le_of_eq (by ring))

/-- A kernel check of the signed integer residuals implies the L¹ column bound. -/
theorem column_bound (h : check s side matrix = true) (hi' : i < 32) :
    ∑ j ∈ range 32, |(exactEntry s side i j:ℝ) - (matrix i j:ℝ)/2^38| ≤ 32/2^39 := by
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi')
  exact residual_bound (column (slope s side) (offset s side) i) (matrix i) 32
    (denominator i) (den_pos i) (of_decide_eq_true hc)

theorem mode_bound (h : check s side matrix = true) (hi' : i < 32) (hx : |X| ≤ 1) :
    |cheb (2*(hi s side+lo s side-1)/11 + 2*(hi s side-lo s side)/11*X) i -
      ∑ j ∈ range 32, (matrix i j:ℝ)/2^38*cheb X j| ≤ 32/2^39 := by
  rw [← exact_eval s side hi' X,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => ?_).trans (column_bound h hi'))
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (cheb_bound hx j)

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle.Restriction
