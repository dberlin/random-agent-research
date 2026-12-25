module

public import CliqueThreshold
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Clique
open Filter Topology

private theorem middle (t : ℕ) : (2*t+1).choose ((2*t+1)/2) = (2*t+1).choose t := by
  rw [show (2*t+1)/2 = t by omega]

theorem threshold_exists (m : ℕ) : ∃ t : ℕ, m < (2*t+1).choose t := by
  refine ⟨m, ?_⟩
  have h := (Nat.choose_le_middle 1 (2*m+1)).trans_eq (middle m)
  rw [Nat.choose_one_right] at h
  omega

/-- Least number of generic columns sufficient uniformly in the axis sizes. -/
def worstColumns (m : ℕ) : ℕ := Nat.find (threshold_exists m)

theorem worstColumns_le_iff (m t : ℕ) : worstColumns m ≤ t ↔ m < (2*t+1).choose t := by
  refine ⟨fun h => ?_, Nat.find_min' (threshold_exists m)⟩
  have lt : m < (2*worstColumns m+1).choose (worstColumns m) := Nat.find_spec (threshold_exists m)
  exact lt.trans_le ((Nat.choose_le_choose _ (by omega : 2*worstColumns m+1 ≤ 2*t+1)).trans
    ((Nat.choose_le_middle _ _).trans_eq (middle t)))

private theorem zero_failure (k : Type) [Field k] (m : ℕ) : attainable k 0 0 m ↔ 0 < m := by
  constructor
  · rintro ⟨I,J,O,_,_,_,A,rfl,_,_,v,hv,_⟩
    by_contra! h
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    exact hv (funext fun i => isEmptyElim i)
  intro hm
  refine ⟨Fin m,Unit,Fin m,inferInstance,inferInstance,inferInstance,fun _ => 1,
    Fintype.card_fin _,fun v hv => ?_,?_,?_⟩
  · simpa using hv ()
  · intro U B sub
    have le : U ≤ B := by
      intro v hv
      exact sub () ⟨v,hv,by simp⟩
    exact Submodule.finrank_mono le
  · refine ⟨fun _ => 1,fun h => one_ne_zero (congrFun h ⟨0,hm⟩),?_⟩
    exact funext fun i => Fin.elim0 i.1

/-- At every dimension, every smaller budget fails on some faithful
price-zero space over the specified field, and none fails at or above it. -/
theorem generic_worst (k : Type) [Field k] (m t : ℕ) :
    attainable k t 0 m ↔ t < worstColumns m := by
  rw [← not_le, worstColumns_le_iff, not_lt]
  cases t with
  | zero => simp [zero_failure, Nat.succ_le_iff]
  | succ t => simpa using generic_threshold k (Nat.succ_pos t) 0 m

theorem worstColumns_atTop : Tendsto worstColumns atTop atTop := by
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [eventually_ge_atTop ((2*t+1).choose t)] with m hm
  exact (lt_of_not_ge fun h => hm.not_gt ((worstColumns_le_iff m t).mp h)).le

private theorem log_bounds (m w : ℕ) (hm : 0 < m) (hw : 0 < w) (eq : worstColumns m = w) :
    2 * Real.log 2 - (2 * Real.log 2 / w + Real.log w / w) ≤ Real.log m / w ∧
    Real.log m / w ≤ 2 * Real.log 2 + Real.log 2 / w := by
  have wp : (0 : ℝ) < w := by exact_mod_cast hw
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · have prev : (2*(w-1)+1).choose (w-1) ≤ m :=
      le_of_not_gt fun h => (show w-1 < worstColumns m by omega).not_ge
        ((worstColumns_le_iff m (w-1)).mpr h)
    have lo := (Nat.four_pow_le_add_one_mul_choose (w-1)).trans (Nat.mul_le_mul_left _ prev)
    rw [Nat.sub_add_cancel hw] at lo
    have bound : (2 : ℝ) ^ (2*(w-1)) ≤ (w : ℝ) * m := by
      rw [pow_mul]
      norm_num
      exact_mod_cast lo
    have lg := Real.log_le_log (by positivity) bound
    rw [Real.log_pow, Real.log_mul wp.ne' mp.ne', Nat.cast_mul, Nat.cast_sub hw,
      Nat.cast_one, Nat.cast_ofNat] at lg
    field_simp
    linarith
  · have hi := ((worstColumns_le_iff m w).mp eq.le).trans_le (Nat.choose_le_two_pow _ _)
    have bound : (m : ℝ) ≤ 2 ^ (2*w+1) := by exact_mod_cast hi.le
    have lg := Real.log_le_log mp bound
    rw [Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at lg
    field_simp
    linarith

theorem worstColumns_limit :
    Tendsto (fun m : ℕ => (worstColumns m : ℝ) / Real.logb 2 m) atTop (𝓝 (1/2 : ℝ)) := by
  have h : Tendsto (fun m : ℕ => (worstColumns m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp worstColumns_atTop
  have small : Tendsto (fun m : ℕ => Real.log (worstColumns m) / worstColumns m) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
  have bounds := (eventually_gt_atTop (0 : ℕ)).and
    (worstColumns_atTop.eventually (eventually_gt_atTop 0))
  have ratio : Tendsto (fun m : ℕ => Real.log m / worstColumns m) atTop (𝓝 (2 * Real.log 2)) := by
    have lo := tendsto_const_nhds (x := 2 * Real.log 2) |>.sub
      (((tendsto_const_nhds (x := 2 * Real.log 2)).div_atTop h).add small)
    have hi := tendsto_const_nhds (x := 2 * Real.log 2) |>.add
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop h)
    rw [zero_add, sub_zero] at lo
    rw [add_zero] at hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
      (bounds.mono fun m hm => (log_bounds m _ hm.1 hm.2 rfl).1)
      (bounds.mono fun m hm => (log_bounds m _ hm.1 hm.2 rfl).2)
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lim := (tendsto_const_nhds (x := Real.log 2)).div ratio (by positivity)
  rw [show Real.log 2 / (2 * Real.log 2) = 1/2 by field_simp] at lim
  exact lim.congr fun m => by
    rw [Pi.div_apply, Real.logb, div_div_eq_mul_div, div_div_eq_mul_div, mul_comm]

/-- The same sharp worst count works simultaneously over all fields.
The limit is through all natural dimensions, not just the wedge examples. -/
theorem generic_column_asymptotic :
    (∀ (k : Type) [Field k] (m t : ℕ), attainable k t 0 m ↔ t < worstColumns m) ∧
    Tendsto (fun m : ℕ => (worstColumns m : ℝ) / Real.logb 2 m) atTop (𝓝 (1/2 : ℝ)) :=
  ⟨fun k _ => generic_worst k, worstColumns_limit⟩

/-- On infinite fields the same count also describes optimized ground-field tests. -/
theorem infinite_ground_worst (k : Type) [Field k] [Infinite k] (m t : ℕ) :
    (∃ (I J O : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype O) (A : J → Matrix O I k),
      Fintype.card I = m ∧ (∀ v, (∀ j, (A j).mulVecLin v = 0) → v = 0) ∧
      Price (fun j => (A j).mulVecLin) 0 ∧ ∀ y : Fin t → J → k, fails (tests A y)) ↔
    t < worstColumns m := by
  rw [← generic_worst k]
  simp only [attainable, generic_iff_ground]

#check infinite_ground_worst
#print axioms infinite_ground_worst
#check worstColumns_le_iff
#print axioms worstColumns_le_iff
#check generic_column_asymptotic
#print axioms generic_column_asymptotic
end SliceCore.Block.JointKernel.Clique
