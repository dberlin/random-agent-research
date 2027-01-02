module

public import AngularFamilyShortRaw
import all AngularFamilyDot
import all AngularRootIntegerDot

/-! Each accumulator is a signed z row with one absolute radius. The two
stencils use an integer version of L=350/100 and R=233/100. Apply them
before taking absolute values; no quotient or rounded reciprocal is used. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short
open Divided Dot Dot.Acc Power IntegerMatrix Finset

abbrev Rows := ℕ → ℕ → Acc

def Encloses (bits : ℕ) (scale : ℤ) (p : Tensor) (v : Rows) : Prop :=
  ∀ a j, (v a j).Controls bits (fun l => scale*p l a j)

variable {bits : ℕ} {p q : Tensor} {scale : ℤ} {v w : Rows}

def combine (x y : ℤ) (u v : Acc) : Acc :=
  ⟨axpy x u.mid (axpy y v.mid []), |x| * u.err + |y| * v.err⟩

private lemma combine_controls {f g : ℕ → ℝ} {u v : Acc}
    (hu : u.Controls bits f) (hv : v.Controls bits g) (x y : ℤ) :
    (combine x y u v).Controls bits (fun l => x*f l + y*g l) := by
  unfold Dot.Acc.Controls
  simp only [combine,Int.cast_add,Int.cast_mul,Int.cast_abs]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg (x:ℝ)))
    (mul_le_mul_of_nonneg_left hv (abs_nonneg (y:ℝ))))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  simp only [axpy_eq,List.getElem?_nil,Option.getD_none,add_zero,Int.cast_add,Int.cast_mul,← abs_mul]
  apply le_trans _ (abs_add_le _ _)
  apply le_of_eq
  congr 1
  ring

def offset (n : ℕ) (v : Rows) : Rows := fun a j =>
  if n ≤ a then v (a-n) (j+n) else empty

def raise (v : Rows) : Rows := fun a j => v a (j+1)

def plusRow (v : Rows) : Rows := fun a j => combine 350 233 (v a j) (offset 1 v a j)

def blockRow (v : Rows) : Rows := fun a j => combine 122500 (-54289) (v a j) (offset 2 v a j)

lemma Encloses.offset (h : Encloses bits scale p v) (n : ℕ) :
    Encloses bits scale (lag n p) (Short.offset n v) := by
  intro a j
  simp only [lag,Short.offset]
  split
  · exact h _ _
  simpa only [mul_zero] using empty_controls bits

lemma Encloses.raise (h : Encloses bits scale p v) :
    Encloses bits scale (up p) (Short.raise v) := fun a j => h a (j+1)

lemma Encloses.plus (h : Encloses bits scale p v) :
    Encloses bits (100*scale) (Short.plus p) (plusRow v) := by
  intro a j
  have hh := combine_controls (h a j) (h.offset 1 a j) 350 233
  convert hh using 1
  · rfl
  funext l
  simp only [Short.plus,Int.cast_mul,Int.cast_ofNat]
  ring

lemma Encloses.block (h : Encloses bits scale p v) :
    Encloses bits (10000*scale) (Short.block p) (blockRow v) := by
  intro a j
  have hh := combine_controls (h a j) (h.offset 2 a j) 122500 (-54289)
  convert hh using 1
  · rfl
  funext l
  simp only [Short.block,Int.cast_mul,Int.cast_ofNat,Int.cast_neg]
  ring

/-- Transpose just the current lattice column. `coeff₂` already regards
missing entries as zero, and the outer if discards out-of-box entries. -/
def column (t : Mid.Powers) (a j : ℕ) : List ℤ :=
  if a < 77 ∧ j < 101 then t.map (fun y => (y[a]?.getD [])[j]?.getD 0) else []

private lemma column_get (t : Mid.Powers) (l a j : ℕ) :
    (((column t a j)[l]?.getD 0:ℤ):ℝ) = 2^64*ticks t l a j := by
  unfold column ticks padded coeff₂
  by_cases ha : a < 77 ∧ j < 101
  · rw [ite_eq_left ha]
    by_cases hl : l < t.length
    · rw [ite_eq_left ⟨hl,ha⟩,List.getElem?_map,List.getElem?_eq_getElem hl]
      simp only [Option.map_some,Option.getD_some,Int.cast_pow,Int.cast_ofNat]
      field_simp
    rw [ite_eq_right (by omega),List.getElem?_eq_none (by rw [List.length_map]; omega)]
    simp
  rw [ite_eq_right ha,ite_eq_right (by omega)]
  simp

def target (bits : ℕ) (t : Mid.Powers) : Rows := fun a j =>
  let m := 2^(bits-64)*denominator*(50*base)
  ⟨axpy m (column t a j) [],0⟩

theorem target_controls (hb : 64 ≤ bits) (t : Mid.Powers) :
    Encloses bits (50*base) (ticks t) (target bits t) := by
  intro a j
  unfold Dot.Acc.Controls
  simp only [target,Int.cast_zero]
  apply le_of_eq
  refine sum_eq_zero fun l _ => ?_
  rw [axpy_eq,List.getElem?_nil,Option.getD_none,add_zero]
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_pow,column_get]
  rw [abs_eq_zero,sub_eq_zero,show (2:ℝ)^bits = 2^(bits-64)*2^64 by rw [← pow_add,Nat.sub_add_cancel hb]]
  ring

/-- Both arguments use `50*base`, absorbing the 11/50 factor in E.
Each `plusRow` contributes 100, while `blockRow` contributes 10000. -/
def stencilD (v : Rows) (bits : ℕ) (t : Mid.Powers) : Rows :=
  let f := plusRow (plusRow (raise (raise v)))
  let g := blockRow (blockRow (target bits t))
  fun a j => combine 10000 (-1) (f a j) (g a j)

def stencilE (v : Rows) (bits : ℕ) (t : Mid.Powers) : Rows :=
  let f := plusRow (raise v)
  let g := blockRow (target bits t)
  fun a j => combine 100 (-1) (f a j) (g a j)

theorem stencilD_controls (hb : 64 ≤ bits) (t : Mid.Powers)
    (h : Encloses bits (50*base) shortRawD v) :
    Encloses bits (100000000*(50*base)) (residualD t) (stencilD v bits t) := by
  intro a j
  have hh := combine_controls (h.raise.raise.plus.plus a j)
    ((target_controls hb t).block.block a j) 10000 (-1)
  convert hh using 1
  · rfl
  funext l
  simp only [residualD,Pi.sub_apply,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
  ring

theorem stencilE_controls (hb : 64 ≤ bits) (t : Mid.Powers)
    (h : Encloses bits (50*base) shortRawE v) :
    Encloses bits (10000*(50*base)) (residualE t) (stencilE v bits t) := by
  intro a j
  have hh := combine_controls (h.raise.plus a j) ((target_controls hb t).block a j) 100 (-1)
  convert hh using 1
  · rfl
  funext l
  simp only [residualE,Pi.sub_apply,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
  ring

def cost (u : Acc) : ℤ := Edge.mass u.mid + u.err

lemma cost_bound (h : Encloses bits scale p v) (hs : 0 ≤ scale) (a j : ℕ) :
    ((2:ℝ)^bits * denominator * scale) * (∑ l ∈ range 54, |p l a j|) ≤ cost (v a j) := by
  have hd : (0:ℝ) < denominator := by exact_mod_cast denominator_pos
  have hc : 0 ≤ (2:ℝ)^bits * denominator * scale := by positivity
  rw [cost,Int.cast_add]
  refine le_trans ?_ (add_le_add (Dot.mass_bound (v a j).mid 54) (h a j))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [← abs_of_nonneg hc,← abs_mul,mul_assoc _ _ (p l a j),add_comm]
  exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short
