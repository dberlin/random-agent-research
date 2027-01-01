module

public import PromiseSharpRate

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset
open scoped Classical
variable {G : ℕ}

lemma cut_decay (i j : Fin G) (adj : j.val = i.val+1) : 2*counts j ≤ counts i := by
  apply Nat.le_floor
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ cut j by unfold cut; positivity))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [cut,cut,adj,pow_succ,← mul_assoc]
  rw [← mul_div_assoc,mul_comm (2:ℝ),mul_div_mul_right _ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma geom_tail {k : Fin G → ℕ} (decay : ∀ i j : Fin G, j.val = i.val+1 → 2*k j ≤ k i)
    (s : Fin G) : (∑ i ∈ univ.filter (s ≤ ·), k i) ≤ 2*k s := by
  by_cases last : s.val+1 < G
  · let t : Fin G := ⟨s.val+1,last⟩
    have eq : univ.filter (s ≤ ·) = insert s (univ.filter (t ≤ ·)) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,Fin.le_def,t]
      omega
    have no : s ∉ univ.filter (t ≤ ·) := by simp [Fin.le_def,t]
    rw [eq,sum_insert no]
    have ih := geom_tail decay t
    have a := decay s t rfl
    omega
  have eq : univ.filter (s ≤ ·) = {s} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff,Fin.le_def]
    omega
  rw [eq,sum_singleton]; omega
termination_by G - s.val

theorem suffix_dimensions (s : Fin G) :
    G+(∑ i ∈ univ.filter (s ≤ ·), dim (100*G) counts i) ≤ (100*G)*30*counts s := by
  have pos := Nat.zero_lt_of_lt s.isLt
  have atLeast := (scales pos).lower s
  have part := geom_tail cut_decay s
  simp only [dim,← mul_sum]
  calc
    _ ≤ 100*G*(1+2*counts s) := by
      rw [mul_add,mul_one]
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ part)
    _ ≤ _ := by rw [mul_assoc (100*G)]; exact Nat.mul_le_mul_left _ (by omega)

end PartialComposition.Sharp
