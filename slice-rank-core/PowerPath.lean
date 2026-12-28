module

public import PowerLoss
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.BigOperators.Field

/-! The two deletion paths on actual arrays and their scalar derivatives.
Only the energy of the power mean is differentiated; individual coordinates
need not be differentiable at a vanishing old weight. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Finset Filter Topology

variable {ι : Type*} {X : ι → Type*} [Fintype ι] [∀ i, Fintype (X i)]
variable {s h : ℝ} {ρ : ι → ℝ} {w v : ∀ i, X i → ℝ}

def pathEnergy (s : ℝ) (ρ : ι → ℝ) (w : ∀ i, X i → ℝ) :=
  ∑ i, ∑ j, ρ i * (w i j)^s

def pathDrop (s : ℝ) (ρ : ι → ℝ) (w v : ∀ i, X i → ℝ) :=
  s * ∑ i, ∑ j, ρ i * (w i j)^(s-1) * (w i j-v i j)

def segment (w v : ∀ i, X i → ℝ) (h t : ℝ) := fun i j => w i j + t/h * (v i j - w i j)

def powerMean (s : ℝ) (w v : ∀ i, X i → ℝ) (t : ℝ) := fun i j =>
  ((1-t)^s*(w i j)^s + (1-(1-t)^s)*(v i j)^s)^(1/s)

/-- Compare right germs at equality. No differentiability away from the
base parameter, or continuity of any choice of bases, enters the proof. -/
theorem germ_le {f g : ℝ → ℝ} {u z : ℝ} (df : HasDerivAt f u 0) (dg : HasDerivAt g z 0)
    (eq : f 0 = g 0) (le : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t) : u ≤ z := by
  have p := (hasDerivAt_iff_tendsto_slope.mp df).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have q := (hasDerivAt_iff_tendsto_slope.mp dg).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  apply le_of_tendsto_of_tendsto p q
  filter_upwards [le,self_mem_nhdsWithin] with t h ht
  have ht' : 0 < t := ht
  rw [slope_def_field,slope_def_field,eq]
  exact div_le_div_of_nonneg_right (by linarith only [h]) (by linarith)

theorem segment_deriv (hs : 1 < s) (ρ : ι → ℝ) (w v : ∀ i, X i → ℝ) (h : ℝ) :
    HasDerivAt (fun t => pathEnergy s ρ (segment w v h t)) (-(pathDrop s ρ w v/h)) 0 := by
  have point (i : ι) (j : X i) : HasDerivAt (fun t => ρ i * (segment w v h t i j)^s)
      (-(s * (ρ i * (w i j)^(s-1) * (w i j-v i j))/h)) 0 := by
    have dx := (((hasDerivAt_id' (0 : ℝ)).div_const h).mul_const (v i j-w i j)).const_add (w i j)
    have ds := Real.hasDerivAt_rpow_const (x := segment w v h 0 i j) (p := s) (Or.inr hs.le)
    have d := (ds.comp 0 dx).const_mul (ρ i)
    convert d using 1 <;> try rfl
    simp only [segment,zero_div,zero_mul,add_zero]
    ring
  unfold pathDrop pathEnergy
  simp_rw [Finset.mul_sum,Finset.sum_div,← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => point i j

theorem mean_energy (hs : 1 < s) (ρ : ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hv : ∀ i j, 0 ≤ v i j) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    pathEnergy s ρ (powerMean s w v t) =
      (1-t)^s*pathEnergy s ρ w + (1-(1-t)^s)*pathEnergy s ρ v := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 ≤ 1-t := by linarith
  have hp : 0 ≤ 1-(1-t)^s := sub_nonneg.mpr (Real.rpow_le_one ht0 (by linarith) hs0.le)
  unfold pathEnergy
  simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have x := hw i j
  have y := hv i j
  have nn : 0 ≤ (1-t)^s*(w i j)^s + (1-(1-t)^s)*(v i j)^s := by positivity
  rw [powerMean,← Real.rpow_mul nn,div_mul_cancel₀ _ hs0.ne',Real.rpow_one]
  ring

/-- The affine line in the two energies agrees with the power mean path
on the feasible interval, even when the mean has a singular derivative. -/
def meanLine (s M V t : ℝ) := (1-t)^s*M + (1-(1-t)^s)*V

theorem mean_deriv (hs : 1 < s) (M V : ℝ) :
    HasDerivAt (meanLine s M V) (-(s*(M-V))) 0 := by
  have dx := (hasDerivAt_id' (0 : ℝ)).const_sub 1
  have ds := (Real.hasDerivAt_rpow_const (x := 1-(0 : ℝ)) (p := s) (Or.inr hs.le)).comp 0 dx
  have d := (ds.mul_const M).add ((ds.const_sub 1).mul_const V)
  convert d using 1 <;> try rfl
  rw [sub_zero,Real.one_rpow]; ring

#check germ_le
#print axioms germ_le
#check segment_deriv
#print axioms segment_deriv
#check mean_energy
#print axioms mean_energy
#check mean_deriv
#print axioms mean_deriv
end SliceCore.TensorTransport.Power
