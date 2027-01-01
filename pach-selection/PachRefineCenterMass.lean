module

public import PachRefineCenterCells

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset WithLp Metric MeasureTheory
open scoped Pointwise
variable {d : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
variable (X : Ω → Fin d → ℝ) (p : Ω → ℝ) (r : ℝ) (S : Finset Ω)

def portion (t : Finset Ω) (j : Ω) := if j ∈ t then p j else 0

def mass (t : Finset Ω) := ∑ j, portion p t j

def joint (t : Finset Ω) := volume.real (cell X r S t) * mass p t / (ballKappa d * r^d)

def keptCells := (univ : Finset (Finset Ω)).filter fun t => 0 < volume.real (cell X r S t) ∧
  ballKappa d * r^d ≤ (d:ℝ)^12 * size X r S * mass p t

omit [Fintype Ω] in
lemma portion_nn (hp : ∀ j, 0 < p j) (t : Finset Ω) (j) : 0 ≤ portion p t j :=
  ite_nonneg (hp j).le le_rfl

lemma joint_nn (hp : ∀ j, 0 < p j) (hb : 0 < ballKappa d * r^d) (t) : 0 ≤ joint X p r S t :=
  div_nonneg (mul_nonneg measureReal_nonneg (sum_nonneg fun j _ => portion_nn p hp t j)) hb.le

lemma ball_mass (hr : 0 ≤ r) (hb : 0 < ballKappa d * r^d) (j : Ω) :
    (∑ t : Finset Ω, volume.real (cell X r S t) * portion p t j / (ballKappa d * r^d)) = portion p S j := by
  by_cases hj : j ∈ S
  · simp only [portion,ite_eq_left hj,mul_ite,mul_zero,ite_div,zero_div]
    rw [← sum_filter,← sum_div,← sum_mul,balls_volume X r S hr j hj,mul_comm, mul_div_cancel_right₀ _ hb.ne']
  rw [show portion p S j = 0 from ite_eq_right hj]
  refine sum_eq_zero fun t _ => ?_
  by_cases h : j ∈ t
  · have emp : cell X r S t = ∅ := Set.eq_empty_of_forall_notMem fun _ hx => hj (((hx.2 j).mp h).1)
    simp [emp]
  simp [portion,h]

lemma total_mass (hr : 0 ≤ r) (hb : 0 < ballKappa d * r^d) :
    (∑ t : Finset Ω, joint X p r S t) = ∑ j ∈ S, p j := by
  simp only [joint,mass,mul_sum,Finset.sum_div]
  rw [sum_comm]
  simp only [ball_mass X p r S hr hb]
  exact Fintype.sum_ite_mem S p

lemma dropped (hd : 0 < d) (hr : 0 < r) (hb : 0 < ballKappa d * r^d)
    (t : Finset Ω) (h : t ∉ keptCells X p r S) :
    joint X p r S t ≤ volume.real (cell X r S t) / ((d:ℝ)^12 * size X r S) := by
  by_cases he : 0 < volume.real (cell X r S t)
  · have lo : (d:ℝ)^12 * size X r S * mass p t ≤ ballKappa d * r^d :=
      le_of_not_gt fun bad => h (mem_filter.mpr ⟨mem_univ _,he,bad.le⟩)
    have dp : 0 < (d:ℝ) := by exact_mod_cast hd
    rw [joint,div_le_div_iff₀ hb (mul_pos (pow_pos dp 12) (size_pos X hd hr S))]
    exact (le_of_eq (by ring : volume.real (cell X r S t)*mass p t*((d:ℝ)^12*size X r S) =
      volume.real (cell X r S t)*((d:ℝ)^12*size X r S*mass p t))).trans (mul_le_mul_of_nonneg_left lo he.le)
  have zero : volume.real (cell X r S t) = 0 := le_antisymm (le_of_not_gt he) measureReal_nonneg
  simp [joint,zero]

theorem mass_kept (hd : 0 < d) (hr : 0 < r) (hb : 0 < ballKappa d * r^d) :
    (∑ j ∈ S, p j) - 1/(d:ℝ)^12 ≤ ∑ t ∈ keptCells X p r S, joint X p r S t := by
  let K := keptCells X p r S
  have loss : (∑ t ∈ Kᶜ, joint X p r S t) ≤ 1/(d:ℝ)^12 := by
    refine le_trans (sum_le_sum (fun t ht => dropped X p r S hd hr hb t (mem_compl.mp ht))) ?_
    have dp : 0 < (d:ℝ) := by exact_mod_cast hd
    have pos := size_pos X hd hr S
    rw [← sum_div]
    refine (div_le_div_of_nonneg_right (cells_le X r S Kᶜ) (mul_pos (pow_pos dp 12) pos).le).trans_eq ?_
    field_simp
  have e := sum_add_sum_compl K (joint X p r S)
  rw [total_mass X p r S hr.le hb] at e
  change _ ≤ ∑ t ∈ K, joint X p r S t
  linarith only [loss,e]

end PachSelection.Refine
