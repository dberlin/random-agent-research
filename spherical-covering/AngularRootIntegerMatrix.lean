module

public import AngularRootIntegerBasis
public import AngularRootIntegerDot

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.IntegerMatrix
open Finset Transform

/-- The common integer scale of all four transformed channels. -/
def scale (T X : Basis) (den : ℤ) : ℤ := den * T.den * X.den

/-- One time row of `T * p * Xᵀ`. The intermediate row `v` is independent
of the spatial index and the spatial basis is already in dot-product order. -/
def row (X : Basis) (p : List (List ℤ)) (u : List ℤ) : List ℤ :=
  let v := left u p
  X.rows.map (fun x => dot x v)

def apply₂ (T X : Basis) (p : List (List ℤ)) : List (List ℤ) := T.rows.map (row X p)

/-- A constant time polynomial has identical controls in every time row.
Compute them just once, including the common time denominator. -/
def apply₁ (T X : Basis) (p : List ℤ) : List ℤ :=
  X.rows.map (fun x => (T.den:ℤ) * dot x p)

noncomputable def coeff₂ (den : ℤ) (p : List (List ℤ)) (a j : ℕ) : ℝ :=
  (((p[a]?.getD [])[j]?.getD 0 : ℤ):ℝ) / den

noncomputable def coeff₁ (den : ℤ) (p : List ℤ) := coeff₂ den [p]

variable {T X : Basis} {dt dx : ℕ} {t lo hi : ℝ}

theorem scale_pos (ht : T.Valid dt 0 t) (hx : X.Valid dx lo hi) {den : ℤ} (hd : 0 < den) :
    0 < scale T X den :=
  mul_pos (mul_pos hd (by exact_mod_cast ht.pos)) (by exact_mod_cast hx.pos)

@[simp] lemma length_apply₂ (T X : Basis) (p : List (List ℤ)) :
    (apply₂ T X p).length = T.rows.length := by simp [apply₂]

@[simp] lemma length_apply₁ (T X : Basis) (p : List ℤ) :
    (apply₁ T X p).length = X.rows.length := by simp [apply₁]

private lemma map_entry {α : Type} (f : List ℤ → α) (r : List (List ℤ)) (z : α)
    {i : ℕ} (hi : i < r.length) : (r.map f)[i]?.getD z = f (r[i]?.getD []) := by
  rw [List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

lemma width_apply₂ (T X : Basis) (p : List (List ℤ)) {i : ℕ} (hi : i < T.rows.length) :
    ((apply₂ T X p)[i]?.getD []).length = X.rows.length := by
  rw [apply₂,map_entry _ _ _ hi,row,List.length_map]

private lemma dot_control (hx : X.Valid dx lo hi) (v : List ℤ) (i : Fin (dx+1)) :
    (dot (X.rows[i.val]?.getD []) v : ℝ) = ∑ j ∈ range (dx+1),
      (X.den:ℝ) * control dx lo hi i j * (v[j]?.getD 0:ℤ) := by
  have hi := Nat.le_of_lt_succ i.isLt
  rw [dot_eq,hx.width _ hi,Int.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Int.cast_mul,hx.entry _ _ hi (Nat.le_of_lt_succ (mem_range.mp hj))]

/-- Transform a full coefficient lattice. Out-of-range powers do not enter
the product, and short rows are implicitly padded with zeros. -/
theorem apply₂_eq (ht : T.Valid dt 0 t) (hx : X.Valid dx lo hi) (den : ℤ)
    (p : List (List ℤ)) (i : Fin (dt+1) × Fin (dx+1)) :
    ((((apply₂ T X p)[i.1.val]?.getD [])[i.2.val]?.getD 0 : ℤ):ℝ) / scale T X den =
      controls dt dx t lo hi (coeff₂ den p) i := by
  have hi := Nat.le_of_lt_succ i.1.isLt
  have hs : (T.den:ℝ) ≠ 0 := by exact_mod_cast ht.pos.ne'
  have hu : (X.den:ℝ) ≠ 0 := by exact_mod_cast hx.pos.ne'
  rw [apply₂,map_entry _ _ _ (ht.length.symm ▸ i.1.isLt : i.1.val < T.rows.length),row]
  rw [map_entry _ _ _ (hx.length.symm ▸ i.2.isLt : i.2.val < X.rows.length),dot_control hx _ i.2]
  simp only [left_eq,ht.width _ hi,Int.cast_sum,Int.cast_mul,mul_sum,scale,Int.cast_natCast,
    div_eq_mul_inv,sum_mul,controls]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => sum_congr rfl fun j _ => ?_
  rw [ht.entry _ _ hi (Nat.le_of_lt_succ (mem_range.mp ha)),coeff₂,mul_inv_rev,mul_inv_rev]
  field_simp

/-- The optimized one-row product agrees with the full tensor transform,
including at the two time endpoints. -/
theorem apply₁_eq (ht : T.Valid dt 0 t) (hx : X.Valid dx lo hi) (den : ℤ)
    (p : List ℤ) (i : Fin (dt+1) × Fin (dx+1)) :
    (((apply₁ T X p)[i.2.val]?.getD 0 : ℤ):ℝ) / scale T X den =
      controls dt dx t lo hi (coeff₁ den p) i := by
  have hs : (T.den:ℝ) ≠ 0 := by exact_mod_cast ht.pos.ne'
  have hu : (X.den:ℝ) ≠ 0 := by exact_mod_cast hx.pos.ne'
  rw [apply₁,map_entry _ _ _ (hx.length.symm ▸ i.2.isLt : i.2.val < X.rows.length),
    Int.cast_mul,dot_control hx _ i.2,controls,sum_eq_single_of_mem (s := range (dt+1)) 0 (by simp)]
  · have h : Transform.control dt 0 t i.1 0 = 1 := by simp [Transform.control]
    simp only [scale,Int.cast_mul,Int.cast_natCast,mul_sum,div_eq_mul_inv,sum_mul,h,mul_one]
    refine sum_congr rfl fun j _ => ?_
    simp only [coeff₁,coeff₂,List.getElem?_cons_zero,Option.getD_some,mul_inv_rev]
    field_simp
  · intro a _ ha
    simp [coeff₁,coeff₂,ha]

end SphericalCovering.AngularLoss.AngularRoot.Cell.IntegerMatrix
