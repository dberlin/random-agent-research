module

public import DepthLeaves

@[expose] public section
noncomputable section
namespace Multi.DepthLadder
open Finset Multi.ParityEdges Classical

variable {b : ℕ}

private theorem contributions (r : Row b) (F : Cube b → Prop)
    (ok : ∀ x, (run x r).1 = true ↔ F x) (c : Bool) :
    ∑ x ∈ side b c, vote x (run x r).1 = (if c then (1:ℝ) else -1) *
      (2 * ((side b c ∩ univ.filter F).card : ℝ) - (side b c).card) := by
  let A := univ.filter F
  let mark (x : Cube b) : ℝ := if x ∈ A then 1 else 0
  have term (x) (hx : x ∈ side b c) : vote x (run x r).1 =
      (if c then (1:ℝ) else -1) * (2*mark x - 1) := by
    have lit : x ∈ A ↔ (run x r).1 = true := by simp [A,ok]
    simp only [vote,(mem_filter.mp hx).2,mark,lit]
    cases c <;> cases (run x r).1 <;> norm_num
  have count : ∑ x ∈ side b c, mark x = ((side b c ∩ A).card : ℝ) := by
    simp [mark,sum_ite_mem]
  rw [sum_congr rfl term,← mul_sum,sum_sub_distrib,← mul_sum,count]
  simp [A]

/-- Exact normalization. Counting only the accepting leaves directly
    loses a factor of two; signed votes cancel the two side sizes. -/
theorem vote_identity (hb : 0 < b) (r : Row b) (F : Cube b → Prop)
    (ok : ∀ x, (run x r).1 = true ↔ F x) :
    (∑ x, vote x (run x r).1) =
      (2 : ℝ)^b * (prob true (univ.filter F) - prob false (univ.filter F)) := by
  have two : (2 : ℝ)^b = 2^(b-1) * 2 := by rw [← pow_succ,Nat.sub_add_cancel hb]
  rw [← Multi.ParityEdges.both false,contributions r F ok,contributions r F ok]
  simp only [Bool.not_false,Bool.false_eq_true,ite_false,ite_true,prob,side_card hb,
    Nat.cast_pow,Nat.cast_ofNat,two]
  field_simp
  ring

theorem tree_correlation (hb : 0 < b) (r : Row b) (F : Cube b → Prop)
    (ok : ∀ x, (run x r).1 = true ↔ F x) :
    |prob false (univ.filter F) - prob true (univ.filter F)| ≤ leafCount r / (2:ℝ)^b := by
  have rect : Rect (univ : Finset (Cube b)) := fun _ => .inr fun _ _ => mem_univ _
  have bound := leaf_sum r rect
  rw [vote_identity hb r F ok,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^b),abs_sub_comm] at bound
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact bound

end Multi.DepthLadder
