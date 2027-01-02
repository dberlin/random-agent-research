module

public import AngularFamilyDividedShort

/-! A two-step inverse test for the short middle-band tensors. For the
one-sided shift S, (L−R S)(L+R S) = L²−R² S². The latter has inverse
norm at most 1/(L²−R²), but only four boundary rows of extra support
are needed. The first-order triangle estimate loses too much here. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short
open Divided Finset
open Division (quotient)

variable {p : Tensor}

/-- A negative radial index always denotes zero, including at the first
step of the repeated quotient. -/
def lag (n : ℕ) (p : Tensor) : Tensor := fun l a j =>
  if n ≤ a then p l (a-n) (j+n) else 0

def up (p : Tensor) : Tensor := fun l a j => p l a (j+1)
def plus (p : Tensor) : Tensor := fun l a j => 3.5*p l a j + 2.33*lag 1 p l a j
def block (p : Tensor) : Tensor := fun l a j => 3.5^2*p l a j - 2.33^2*lag 2 p l a j
def div (p : Tensor) : Tensor := fun l => quotient 2.33 (p l)

lemma lag_zero (p : Tensor) (l j : ℕ) : lag 1 p l 0 j = 0 := rfl

lemma lag_lag (m n : ℕ) (p : Tensor) : lag m (lag n p) = lag (m+n) p := by
  funext l a j
  simp only [lag,Nat.sub_sub,add_assoc]
  split_ifs <;> first | rfl | omega

private lemma lag_add (m : ℕ) (p q : Tensor) : lag m (p+q) = lag m p + lag m q := by
  funext l a j
  simp only [lag,Pi.add_apply]
  split <;> simp

private lemma lag_sub (m : ℕ) (p q : Tensor) : lag m (p-q) = lag m p - lag m q := by
  funext l a j
  simp only [lag,Pi.sub_apply]
  split <;> simp

private lemma lag_scale (m : ℕ) (s : ℝ) (p : Tensor) :
    lag m (fun l a j => s*p l a j) = fun l a j => s*lag m p l a j := by
  funext l a j
  unfold lag
  split <;> simp

lemma lag_plus (m : ℕ) (p : Tensor) : lag m (plus p) =
    fun l a j => 3.5*lag m p l a j + 2.33*lag (m+1) p l a j := by
  change lag m ((fun l a j => 3.5*p l a j) + (fun l a j => 2.33*lag 1 p l a j)) = _
  rw [lag_add,lag_scale,lag_scale,lag_lag]
  rfl

lemma lag_block (m : ℕ) (p : Tensor) : lag m (block p) =
    fun l a j => 3.5^2*lag m p l a j - 2.33^2*lag (m+2) p l a j := by
  change lag m ((fun l a j => 3.5^2*p l a j) - (fun l a j => 2.33^2*lag 2 p l a j)) = _
  rw [lag_sub,lag_scale,lag_scale,lag_lag]
  rfl

private lemma block_sub (p q : Tensor) : block (p-q) = block p - block q := by
  funext l a j
  simp only [block,lag_sub,Pi.sub_apply]
  ring

private lemma commute (p : Tensor) : block (plus p) = plus (block p) := by
  funext l a j
  rw [block,lag_plus,plus,plus,lag_block,block]
  norm_num
  ring

private lemma block_up (p : Tensor) : block (up p) = up (block p) := by
  funext l a j
  simp only [block,up,lag]

private lemma up_plus (p : Tensor) : up (plus p) = plus (up p) := by
  funext l a j
  simp only [plus,up,lag]

private lemma step (p : Tensor) : up p = fun l a j =>
    3.5*div p l a j - 2.33*lag 1 (div p) l a j := by
  funext l a j
  cases a with
  | zero => rw [lag_zero,up,div,Division.quotient_zero]; ring
  | succ a =>
    rw [lag,ite_eq_left (by omega),Nat.add_sub_cancel,up,div,Division.quotient_succ]
    ring

theorem block_div (p : Tensor) : block (div p) = plus (up p) := by
  have he : up p = (fun l a j => 3.5*div p l a j) - (fun l a j => 2.33*lag 1 (div p) l a j) := step p
  funext l a j
  rw [block,plus,he,lag_sub,lag_scale,lag_scale,lag_lag]
  simp only [Pi.sub_apply, Nat.reduceAdd]
  ring

def mass (p : Tensor) := ∑ l ∈ range 54, ∑ a ∈ range 208, ∑ j ∈ range 177, |p l a j|

def Trailing (p : Tensor) : Prop := ∀ l a j, 177 ≤ j → p l a j = 0

lemma Trailing.lagged (hp : Trailing p) (m : ℕ) : Trailing (lag m p) := by
  intro l a j hj
  unfold lag
  split
  · exact hp _ _ _ (by omega)
  rfl

lemma Trailing.blocked (hp : Trailing p) : Trailing (block p) := by
  intro l a j hj
  rw [block,hp l a j hj,hp.lagged 2 l a j hj,mul_zero,mul_zero,sub_zero]

lemma Trailing.divided (hp : Trailing p) : Trailing (div p) := by
  intro l a j hj
  unfold div quotient
  exact sum_eq_zero fun u _ => by rw [hp l _ _ (by omega),mul_zero]

private lemma mass_lag (hp : Trailing p) : mass (lag 1 p) ≤ mass p := by
  unfold mass
  refine sum_le_sum fun l _ => ?_
  let f (a : ℕ) := ∑ j ∈ range 177, |p l a j|
  have row (a : ℕ) : (∑ j ∈ range 177, |lag 1 p l (a+1) j|) ≤ f a := by
    simp only [lag,Nat.le_add_left,↓reduceIte,Nat.add_sub_cancel]
    have h := (sum_range_succ (fun j => |p l a j|) 177).symm.trans
      (sum_range_succ' (fun j => |p l a j|) 177)
    rw [hp l a 177 le_rfl,abs_zero,add_zero] at h
    unfold f
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans_eq h.symm
  rw [sum_range_succ' (n := 207),sum_eq_zero (s := range 177)
    (f := fun j => |lag 1 p l 0 j|) (fun _ _ => by rw [lag_zero,abs_zero]),add_zero]
  exact (sum_le_sum fun a _ => row a).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 207 ≤ 208))
      (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _))

/-- The right boundary uses a subset, not a cyclic shift. The top two
spatial positions are zero-extended before applying S twice. -/
theorem stable (hp : Trailing p) : (3.5^2-2.33^2)*mass p ≤ mass (block p) := by
  have hs := (mass_lag (hp.lagged 1)).trans (mass_lag hp)
  rw [lag_lag] at hs
  have h : 3.5^2*mass p ≤ mass (block p)+2.33^2*mass (lag 2 p) := by
    simp only [mass,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun l _ => sum_le_sum fun a _ => sum_le_sum fun j _ => ?_
    rw [← abs_of_nonneg (sq_nonneg (3.5:ℝ)),← abs_mul,
      ← abs_of_nonneg (sq_nonneg (2.33:ℝ)),← abs_mul]
    exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
  change mass (lag 2 p) ≤ mass p at hs
  linarith only [hs,h]

private lemma short_tail (f : ℕ → ℝ) {i : ℕ} (hi : 177 ≤ i) :
    cut f i = 0 ∧ Radial.shift 1 (cut f) i = 0 := by
  simp only [cut,Radial.shift,ite_eq_right (show ¬ i < 176 by omega),
    ite_eq_right (show ¬ i-1 < 176 by omega),ite_self,and_self]

private lemma rawD_tail : Trailing shortRawD := by
  intro l a i hi
  simp only [shortRawD,shortCorrection,atom,(short_tail _ hi).1,(short_tail _ hi).2,
    mul_zero,zero_mul,ite_self,sub_zero,sum_const_zero,add_zero]

private lemma rawE_tail : Trailing shortRawE := by
  intro l a i hi
  simp only [shortRawE,shortCorrection,atom,(short_tail _ hi).1,(short_tail _ hi).2,
    mul_zero,zero_mul,ite_self,sub_zero,sum_const_zero,add_zero]

def ticks (t : Mid.Powers) : Tensor := padded 76 100 t

private lemma tick_tail (t : Mid.Powers) : Trailing (ticks t) := by
  intro l a j hj
  simp [ticks,padded,show ¬j < 100+1 by omega]

/-- Defects in the two-step inverse, not absolute costs of isolated terms. -/
def residualD (t : Mid.Powers) : Tensor := plus (plus (up (up shortRawD))) - block (block (ticks t))
def residualE (t : Mid.Powers) : Tensor := plus (up shortRawE) - block (ticks t)

theorem stableD (t : Mid.Powers) (h : mass (residualD t) ≤ 1) : ShortCharge 76 100 shortD t := by
  have ht : Trailing (div (div shortRawD) - ticks t) := by
    intro l a j hj
    simp only [Pi.sub_apply,rawD_tail.divided.divided l a j hj,tick_tail t l a j hj,sub_zero]
  have hs := stable ht.blocked
  have hs' := stable ht
  have he : block (block (div (div shortRawD) - ticks t)) = residualD t := by
    rw [block_sub,block_sub,block_div,commute,block_up,block_div,up_plus]
    rfl
  rw [he] at hs
  change mass (div (div shortRawD) - ticks t) ≤ 0.022
  linarith only [hs,hs',h]

theorem stableE (t : Mid.Powers) (h : mass (residualE t) ≤ 0.14) : ShortCharge 76 100 shortE t := by
  have ht : Trailing (div shortRawE - ticks t) := by
    intro l a j hj
    simp only [Pi.sub_apply,rawE_tail.divided l a j hj,tick_tail t l a j hj,sub_zero]
  have hs := stable ht
  rw [block_sub,block_div] at hs
  unfold residualE at h
  change mass (div shortRawE - ticks t) ≤ 0.022
  linarith only [hs,h]

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short
