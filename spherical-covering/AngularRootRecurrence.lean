module

public import AngularRootExpansion

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
open Real Exterior Exterior.C14
open Exterior.C16 (Gcoef Gcoef_step)

/- The square of the change of scale along the diagonal is rational. Thus
both parities, including the transverse derivative, need just one square
root at initialization and use natural multipliers thereafter. -/
lemma speed_sq : speed 46 6.5 ^ 2 = 128018/26325 := by
  rw [speed,axis,mul_one,div_pow,sq_sqrt (by norm_num)]
  norm_num [regularA]

def numerator (d j l : ℕ) := 128018 * (45+d+l) * (j+l+1)
def divisor (l : ℕ) := 26325 * 46 * (l+1) * (l+2)

def ratio46 (d j l : ℕ) : ℝ := (numerator d j l : ℝ) / divisor l

lemma divisor_pos (l : ℕ) : 0 < divisor l := by unfold divisor; positivity

lemma ratio46_eq (d j l : ℕ) :
    ratio46 d j l = (ratio (invDim 46) d j l:ℝ)*speed 46 6.5^2 := by
  rw [speed_sq]
  unfold ratio46 numerator divisor ratio invDim
  push_cast
  field_simp
  ring

variable {d j l : ℕ} {p : Column}

def Steps (d j : ℕ) (p : Column) : Prop :=
  ∀ l, p (l+2) = (ratio (invDim 46) d j l:ℝ)*p l

lemma guide_steps : Steps 0 0 (fun l => (Gcoef (invDim 46) l:ℝ)) := by
  intro l
  simp only [Gcoef_step,Rat.cast_mul]

lemma moment_steps (d j : ℕ) : Steps d j (coef 46 (d+j) j) :=
  coef_step (by norm_num) d j

def scaled (p : Column) (dx : Bool) (l : ℕ) :=
  (if dx then ((l:ℝ)+1)*p (l+1) else p l) * speed 46 6.5^l

def Follows (d j : ℕ) (p : Column) : Prop := ∀ l, p (l+2) = ratio46 d j l*p l

lemma Steps.scaled (h : Steps d j p) (dx : Bool) :
    Follows (d+dx.toNat) (j+dx.toNat) (Expansion.scaled p dx) := by
  intro l
  rw [ratio46_eq]
  cases dx
  · simp only [Bool.toNat_false,Nat.add_zero,Expansion.scaled,Bool.false_eq_true,↓reduceIte,
      h l,pow_add]
    ring
  simp only [Bool.toNat_true,Expansion.scaled,↓reduceIte,show l+2+1=l+1+2 by omega,h (l+1),pow_add]
  unfold ratio
  push_cast
  field_simp
  ring

lemma ratio_bound (hd : d ≤ 32) (hj : j ≤ 32) (hl : 128 ≤ l) :
    0 ≤ ratio46 d j l ∧ ratio46 d j l ≤ 1/4 := by
  refine ⟨by unfold ratio46; positivity,?_⟩
  rw [ratio46,div_le_div_iff₀ (by exact_mod_cast divisor_pos l) (by norm_num),one_mul]
  suffices numerator d j l * 4 ≤ divisor l by exact_mod_cast this
  unfold numerator divisor
  apply le_trans (b := 128018 * (45+32+l) * (32+l+1) * 4)
  · gcongr
  nlinarith [Nat.mul_le_mul_right l hl]

/-- Orders 128 and 129 bound each later term individually, including the
zero-extended part of the original finite Taylor series. -/
lemma Follows.tail (h : Follows d j p) (hd : d ≤ 32) (hj : j ≤ 32)
    {e : ℝ} (he : |p 128| ≤ e) (ho : |p 129| ≤ e) (hl : 128 ≤ l) : |p l| ≤ e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction k using Nat.twoStepInduction with
  | zero => exact he
  | one => exact ho
  | more k ih _ =>
    obtain ⟨ha,hb⟩ := ratio_bound hd hj (Nat.le_add_right 128 k)
    rw [← Nat.add_assoc,h,abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb.trans (by norm_num))).trans ih

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
end
