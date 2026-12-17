import SparseLists
import LocalMoment
import LiftedDigits

/-! Transport the full lifted trace, not just the operator norm, between
absolute bit assignments and flips around the marked exterior. -/
noncomputable section
namespace LocalAcceptance.Sparse
open Finset GrowingBudget.FreqModel
open scoped Classical symmDiff
variable {m t : ℕ}

private lemma eval_digits (f : Fin m → ℕ) :
    Nat.ofDigits 2 (List.ofFn f) = ∑ i, 2^i.val * f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,Nat.ofDigits_cons,ih,Fin.sum_univ_succ,mul_sum]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ']
    simp only [mul_assoc]

theorem number_word (x : Cube m) : number x = GrowingBudget.value (word m x) := by
  rw [number,digits,eval_digits,value_bits_sum]
  simp [word,mul_ite]

private def flip (x E : Cube m) (u : GrowingBudget.Bits E) : Cube m :=
  E ∩ (x ∆ ((E.attach.filter fun i => u i).image Subtype.val))

private def pattern (x E z : Cube m) : GrowingBudget.Bits E :=
  fun i => decide (i.val ∈ x ∆ z)

private theorem flip_in (x E : Cube m) (u : GrowingBudget.Bits E) (i : Fin m) (h : i ∈ E) :
    i ∈ flip x E u ↔ (i ∈ x ∧ u ⟨i,h⟩ = false) ∨ (u ⟨i,h⟩ = true ∧ i ∉ x) := by
  have eq : i ∈ ((E.attach.filter fun j => u j).image Subtype.val) ↔ u ⟨i,h⟩ = true := by
    rw [mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩; exact (mem_filter.mp hj).2
    · exact fun hu => ⟨⟨i,h⟩,mem_filter.mpr ⟨mem_attach ..,hu⟩,rfl⟩
  simp [flip,mem_symmDiff,eq,h]

private theorem flip_mem (x E : Cube m) (u : GrowingBudget.Bits E) : flip x E u ∈ E.powerset := by
  rw [mem_powerset]
  exact inter_subset_left

private theorem flip_inv (x E z : Cube m) (hz : z ∈ E.powerset) : flip x E (pattern x E z) = z := by
  ext i
  by_cases hi : i ∈ E
  · rw [flip_in _ _ _ i hi]
    simp [pattern,mem_symmDiff]; tauto
  · exact iff_of_false (fun h => hi (mem_powerset.mp (flip_mem _ _ _) h))
      (fun h => hi (mem_powerset.mp hz h))

private theorem pattern_inv (x E : Cube m) (u : GrowingBudget.Bits E) :
    pattern x E (flip x E u) = u := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [pattern,decide_eq_true_eq,mem_symmDiff,flip_in x E u i.val i.property]
  cases u i <;> simp
  tauto

private theorem sum_bits (x E : Cube m) (f : Cube m → ℝ) :
    (∑ z ∈ E.powerset, f z) = ∑ u : GrowingBudget.Bits E, f (flip x E u) := by
  symm
  exact sum_nbij' (flip x E) (pattern x E) (fun u _ => flip_mem _ _ u)
    (fun _ _ => mem_univ _) (fun u _ => pattern_inv _ _ u) (flip_inv x E) (fun _ _ => rfl)

private theorem sum_rows (x A : Cube m) (f : (Fin t → Cube m) → ℝ) :
    (∑ z ∈ tuples t A.powerset, f z) =
      ∑ u : Fin t → GrowingBudget.Bits A, f (fun i => flip x A (u i)) := by
  symm
  refine sum_nbij' (fun u i => flip x A (u i)) (fun z i => pattern x A (z i))
    (fun u _ => Fintype.mem_piFinset.mpr fun _ => flip_mem _ _ _) (fun _ _ => mem_univ _)
    (fun u _ => funext fun _ => pattern_inv _ _ _) ?_ (fun _ _ => rfl)
  intro z hz
  exact funext fun i => flip_inv _ _ _ (Fintype.mem_piFinset.mp hz i)

private theorem box_flip (x A B : Cube m) (hd : Disjoint A B)
    (u : GrowingBudget.Bits A) (v : GrowingBudget.Bits B) :
    word m ((x ∆ flip x B v) ∆ flip x A u) = GrowingBudget.box A B (word m x) u v := by
  funext i
  have no {E : Cube m} (a : GrowingBudget.Bits E) (hi : i ∉ E) : i ∉ flip x E a :=
    fun hi' => hi (mem_powerset.mp (flip_mem _ _ _) hi')
  by_cases ha : i ∈ A
  · have hb := disjoint_left.mp hd ha
    apply Bool.eq_iff_iff.mpr
    simp [word,GrowingBudget.box,ha,mem_symmDiff,no v hb,flip_in x A u i ha]
    cases u ⟨i,ha⟩ <;> simp
    tauto
  by_cases hb : i ∈ B
  · apply Bool.eq_iff_iff.mpr
    simp [word,GrowingBudget.box,ha,hb,mem_symmDiff,no u ha,flip_in x B v i hb]
    cases v ⟨i,hb⟩ <;> simp
    tauto
  simp [word,GrowingBudget.box,ha,hb,mem_symmDiff,no u ha,no v hb]

private theorem centered_word (d : ℕ) (x : Cube m) : centered d x =
    2 * GrowingBudget.centered (GrowingBudget.bin d) (GrowingBudget.value (word m x)) := by
  rw [← number_word]
  unfold centered load divisors GrowingBudget.centered GrowingBudget.bin GrowingBudget.primeBin bin
  rw [sum_filter]
  push_cast
  ring

private theorem tensor_word (d : ℕ) (x A B : Cube m) (hd : Disjoint A B)
    (u : Fin t → GrowingBudget.Bits A) (v : GrowingBudget.Bits B) :
    tensor d x (fun i => flip x A (u i)) (flip x B v) =
      2^t * GrowingBudget.lifted A B (word m x) (GrowingBudget.bin d) t u v := by
  simp only [tensor,centered_word,box_flip x A B hd,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,GrowingBudget.lifted]

private theorem row_gram {α β : Type} (U : Finset α) (V : Finset β) (T : α → β → ℝ) :
    fourth U V T = ∑ i ∈ U, ∑ j ∈ U, (∑ v ∈ V, T i v * T j v)^2 := by
  unfold fourth
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_product]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem transport (d t : ℕ) (A B x : Cube m) (hd : Disjoint A B) :
    traceMoment d t A B x = 2^(4*t) * GrowingBudget.trace4
      (GrowingBudget.lifted A B (word m x) (GrowingBudget.bin d) t) := by
  rw [traceMoment,row_gram,GrowingBudget.trace4,Fintype.sum_prod_type]
  rw [sum_rows x A, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_rows x A,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_bits x B,GrowingBudget.gram]
  simp only [tensor_word d x A B hd,mul_mul_mul_comm (2^t : ℝ) _ (2^t : ℝ),← mul_sum]
  rw [mul_pow,show 4*t = t+t+(t+t) by omega, pow_add,pow_add,sq (2^t * 2^t : ℝ)]

#print axioms transport
end LocalAcceptance.Sparse
