module

public import AngularFamilyDividedPower

/-! Exact synthetic division in the two normalized coordinates. It is
performed separately on all 54 parameter coefficients, then recombined.
In particular the inner quotient is evaluated as a polynomial even at
its repeated node, not by assigning zero to a singular fraction. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
open Exterior.C16.Cone (diffAt)
open Division (table quotient first_table second_table)
open Set (Icc)
open Finset

/-- Extend the input rectangle by zero before applying a quotient. -/
def rect (p : Tensor) (l a j : ℕ) := if a < 32 ∧ j < 1123 then p l a j else 0

def D (l : ℕ) := quotient 2.33 (quotient 2.33 (rect rawD l))
def E (l : ℕ) := quotient 2.33 (rect rawE l)

private def project (p : Tensor) (z : ℝ) (a j : ℕ) := ∑ l ∈ range 54, z^l * p l a j

private lemma project_rect (p : Tensor) (z : ℝ) (a j : ℕ) (h : 32 ≤ a ∨ 1123 ≤ j) :
    project (rect p) z a j = 0 := by
  simp [project,rect,show ¬(a < 32 ∧ j < 1123) by omega]

private lemma project_quotient (p : Tensor) (z : ℝ) :
    quotient 2.33 (project p z) = project (fun l => quotient 2.33 (p l)) z := by
  funext a j
  simp only [quotient,project,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

private lemma project_eval (n : ℕ) (p : Tensor) (z u y : ℝ) :
    (∑ a ∈ range n, ∑ j ∈ range 1123, project p z a j * u^a * y^j) = eval n p z u y := by
  simp only [eval,project,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm (s := range 54)]
  exact sum_congr rfl fun a _ => sum_comm

private lemma table_eval (p : Tensor) (z u : ℝ) :
    (fun x => eval 32 p z u (x/3.5)) = table 32 (project (rect p) z) u := by
  funext x
  rw [← project_eval,table]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : project (rect p) z a j = project p z a j := by
    simp only [project,rect,ite_eq_left (And.intro (mem_range.mp ha) (mem_range.mp hj))]
  rw [h]
  ring

variable {K r x : ℝ}

theorem second (K : ℝ) (hne : x ≠ r) :
    diffAt r (diffAt r (U K r)) x = eval 2278 D (2*K-13) (r/2.33) (x/3.5) := by
  have h : 2.33*(r/2.33) = r := by ring
  have e := second_table (b := 2.33) (T := r/2.33) (project_rect rawD (2*K-13))
    (show x ≠ 2.33*(r/2.33) by rwa [h])
  rw [h,project_quotient,project_quotient,project_eval] at e
  rw [funext (U_eq_eval K r),table_eval]
  exact e

theorem first (K : ℝ) (hne : x ≠ r) :
    diffAt r (V K r) x = eval 1155 E (2*K-13) (r/2.33) (x/3.5) := by
  have h : 2.33*(r/2.33) = r := by ring
  have e := first_table (b := 2.33) (T := r/2.33) (project_rect rawE (2*K-13))
    (show x ≠ 2.33*(r/2.33) by rwa [h])
  rw [h,project_quotient,project_eval] at e
  rw [funext (V_eq_eval K r),table_eval]
  exact e

/-- The actual middle-band divided values differ from the two fully
specified power tensors only by the order-1122 truncation error. -/
theorem finite (hk : K ∈ Icc (6:ℝ) 7) (hr : r ∈ Icc (0:ℝ) 2.33)
    (hx : x ∈ Icc (-3.5:ℝ) 3.5) (hne : x ≠ r) :
    |diffAt r (diffAt r (family.rawU 46 K r)) x - eval 2278 D (2*K-13) (r/2.33) (x/3.5)| ≤ 1/10^80 ∧
    |diffAt r (family.rawV 46 K r) x - eval 1155 E (2*K-13) (r/2.33) (x/3.5)| ≤ 1/10^80 := by
  obtain ⟨hu,hv⟩ := taylor_fit hk hr hx hne
  rw [← second K hne,← first K hne]
  exact ⟨hu.2.2.2.2,hv.2.2.2.1⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
