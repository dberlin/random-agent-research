module

public import AngularFamilyDividedFit
public import AngularRootQuotientTable

/-! Coefficients in z = 2K−13, u = r/2.33, y = x/3.5, in that order.
The x−r terms produce *two* shifted rows before synthetic division.
The extra x index 1122 stores the shifted last Taylor coefficient. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
open AngularBands Exterior Radial Finset Power
open Exterior.C14 (series)

abbrev Tensor := ℕ → ℕ → ℕ → ℝ

def eval (n : ℕ) (p : Tensor) (z u y : ℝ) :=
  ∑ l ∈ range 54, z^l * ∑ a ∈ range n, ∑ j ∈ range 1123, p l a j * u^a * y^j

def atom (f : ℕ → ℝ) (d : ℕ) (g : ℕ → ℝ) (l a j : ℕ) :=
  if a = d then f l * 2.33^d * g j * 3.5^j else 0

def correction (k j : ℕ) (l a i : ℕ) :=
  let v := entry (factor c k j false)
  atom v (k-j) (shift 1 (M (k+1) j)) l a i - atom v (k-j+1) (M (k+1) j) l a i

def rawD (l a i : ℕ) :=
  atom (entry (factor [price] 0 0 false)) 0 guide l a i -
    atom (fun m => if m = 0 then 1 else 0) 0 (M 0 0) l a i +
    ∑ k ∈ range 31, ∑ j ∈ range (k+1),
      (atom (entry (factor h k j true)) (k-j) (M (k+1) (j+1)) l a i -
       atom (entry (factor h k j false)) (k-j+1) (M (k+1) j) l a i - correction k j l a i)

def rawE (l a i : ℕ) :=
  ∑ k ∈ range 31, ∑ j ∈ range (k+1),
    (atom (entry (factor c k j false)) (k-j) (M (k+1) (j+1)) l a i -
     atom (entry (factor b k j false)) (k-j) (M k j) l a i + theta*correction k j l a i)

private def value (K r x : ℝ) (p : Tensor) := eval 32 p (2*K-13) (r/2.33) (x/3.5)
private def spatial (g : ℕ → ℝ) (x : ℝ) := ∑ i ∈ range 1123, g i*x^i

variable (K r x : ℝ)

private lemma spatial_M (m j : ℕ) : spatial (M m j) x = polynomial x m j := by
  rw [spatial,sum_range_succ]
  have h : M m j 1122 = 0 := by rw [M,ite_eq_right (lt_irrefl _)]
  rw [h,zero_mul,add_zero,polynomial,series]
  exact sum_congr rfl fun i hi => by rw [M,ite_eq_left (mem_range.mp hi)]

private lemma spatial_guide : spatial guide x = C16.Gseries 46 1122 x := by
  rw [spatial,sum_range_succ]
  have h : guide 1122 = 0 := by rw [guide,ite_eq_right (lt_irrefl _)]
  rw [h,zero_mul,add_zero,C16.Gseries]
  exact sum_congr rfl fun i hi => by rw [guide,ite_eq_left (mem_range.mp hi)]

private lemma spatial_shift (m j : ℕ) : spatial (shift 1 (M m j)) x = x*polynomial x m j := by
  rw [spatial,sum_range_succ',show shift 1 (M m j) 0 = 0 by simp [shift],zero_mul,add_zero,
    polynomial,series,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [shift,ite_eq_left (show 1 ≤ i+1 by omega),Nat.add_sub_cancel,M,ite_eq_left (mem_range.mp hi),pow_succ]
  ring

private lemma value_atom (f g : ℕ → ℝ) {d : ℕ} (hd : d < 32) :
    value K r x (atom f d g) = (∑ l ∈ range 54, f l*(2*K-13)^l) * r^d * spatial g x := by
  rw [value,eval,sum_mul,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single d _ (by exact fun h => (h (mem_range.mpr hd)).elim),spatial,mul_sum,mul_sum]
  · refine sum_congr rfl fun j _ => ?_
    rw [atom,ite_eq_left rfl,div_pow,div_pow]
    field_simp
  · intro a _ ha
    simp [atom,ha]

private lemma value_factor (p : List (List ℤ)) (k j : ℕ) (hj : j ≤ 30) (extra : Bool)
    {d : ℕ} (hd : d < 32) (g : ℕ → ℝ) :
    value K r x (atom (entry (factor p k j extra)) d g) =
      Family.w 46 K k j * (if extra then K-1 else 1) * decode p K k * r^d * spatial g x := by
  rw [value_atom _ _ _ _ _ hd,factor_eval p K k j hj extra]

private lemma value_add (p q : Tensor) :
    value K r x (fun l a j => p l a j+q l a j) = value K r x p+value K r x q := by
  simp only [value,eval,add_mul,sum_add_distrib,mul_add]

private lemma value_sub (p q : Tensor) :
    value K r x (fun l a j => p l a j-q l a j) = value K r x p-value K r x q := by
  simp only [value,eval,sub_mul,sum_sub_distrib,mul_sub]

private lemma value_scale (p : Tensor) (c : ℝ) :
    value K r x (fun l a j => c*p l a j) = c*value K r x p := by
  simp only [value,eval,mul_sum,mul_assoc]
  refine sum_congr rfl fun l _ => sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  ring

private lemma value_sum (n : ℕ) (p : ℕ → Tensor) :
    value K r x (fun l a j => ∑ i ∈ range n, p i l a j) = ∑ i ∈ range n, value K r x (p i) := by
  simp only [value,eval,sum_mul,mul_sum]
  rw [sum_comm (s := range n)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm (s := range n)]
  exact sum_congr rfl fun a _ => sum_comm

private lemma value_correction {k j : ℕ} (hk : k < 31) (hj : j ≤ 30) :
    value K r x (correction k j) =
      Family.w 46 K k j*family.c K k*r^(k-j)*((x-r)*polynomial x (k+1) j) := by
  unfold correction
  rw [value_sub,value_factor _ _ _ _ _ _ hj _ (by omega),value_factor _ _ _ _ _ _ hj _ (by omega),
    spatial_shift,spatial_M]
  simp only [Bool.false_eq_true,↓reduceIte,mul_one,pow_succ,family]
  ring

theorem U_eq_eval : U K r x = eval 32 rawD (2*K-13) (r/2.33) (x/3.5) := by
  change U K r x = value K r x rawD
  unfold U rawD
  rw [value_add,value_sub,value_factor _ _ _ _ _ _ (by decide) _ (by decide),
    value_atom _ _ _ _ _ (by decide),spatial_guide,spatial_M,value_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [Family.w,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,mul_one,
      Bool.false_eq_true,↓reduceIte,ite_mul,zero_mul,sum_ite_eq',mem_range]
    simp [polynomial,family]
  refine sum_congr rfl fun k hk => ?_
  rw [value_sum]
  refine sum_congr rfl fun j hj => ?_
  have hk' := mem_range.mp hk
  have hj' : j ≤ 30 := by have := mem_range.mp hj; omega
  rw [value_sub,value_sub,value_factor _ _ _ _ _ _ hj' _ (by omega),
    value_factor _ _ _ _ _ _ hj' _ (by omega),spatial_M,spatial_M,value_correction _ _ _ hk' hj']
  simp only [termU,Bool.false_eq_true,↓reduceIte,mul_one,family]

theorem V_eq_eval : V K r x = eval 32 rawE (2*K-13) (r/2.33) (x/3.5) := by
  change V K r x = value K r x rawE
  unfold V rawE
  rw [value_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [value_sum]
  refine sum_congr rfl fun j hj => ?_
  have hk' := mem_range.mp hk
  have hj' : j ≤ 30 := by have := mem_range.mp hj; omega
  rw [value_add,value_sub,value_factor _ _ _ _ _ _ hj' _ (by omega),
    value_factor _ _ _ _ _ _ hj' _ (by omega),spatial_M,spatial_M,value_scale,value_correction _ _ _ hk' hj']
  simp only [termV,Bool.false_eq_true,↓reduceIte,mul_one,family]

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
