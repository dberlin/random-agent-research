module
public import ReadTail
import Mathlib.Combinatorics.Pigeonhole

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace AlignedCells
variable {I G : Type} [DecidableEq I] {L : ℕ}

def degree (s : Finset G) (F : G → Finset I) (i : I) := (s.filter fun g => i ∈ F g).card

theorem degree_sum (s : Finset G) (F : G → Finset I) (A : Finset I) :
    ∑ i ∈ A, degree s F i ≤ ∑ g ∈ s, (F g).card := by
  have e (i : I) : degree s F i = ∑ g ∈ s, if i ∈ F g then 1 else 0 := by
    rw [← sum_filter]; simp [degree]
  simp only [e]
  rw [sum_comm]
  apply sum_le_sum; intro g _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact card_le_card fun i hi => (mem_filter.mp hi).2

def cheap (s : Finset G) (F : G → Finset I) (A : Finset I) (k : ℕ) :=
  A.filter fun i => degree s F i ≤ k

theorem cheap_size (s : Finset G) (F : G → Finset I) (A : Finset I) {k : ℕ}
    (hk : 0 < k) (h : 2 * (∑ g ∈ s, (F g).card) ≤ A.card * k) :
    A.card ≤ 2 * (cheap s F A k).card := by
  have hh : (A \ cheap s F A k).card * k ≤ ∑ g ∈ s, (F g).card := by
    rw [← smul_eq_mul,← sum_const]
    apply le_trans _ (degree_sum s F (A \ cheap s F A k))
    apply sum_le_sum; intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact le_of_not_ge fun he => hn (mem_filter.mpr ⟨hi,he⟩)
  rw [card_sdiff_of_subset (show cheap s F A k ⊆ A from filter_subset ..)] at hh
  have h' : 2 * (A.card - (cheap s F A k).card) ≤ A.card := by
    apply le_of_mul_le_mul_right _ hk
    rw [mul_assoc]; exact (Nat.mul_le_mul_left _ hh).trans h
  omega

def group (A : Finset I) (c : I → Fin L) (j : Fin L) := A.filter fun i => c i = j

omit [DecidableEq I] in
theorem sum_groups (A : Finset I) (c : I → Fin L) (v : I → ℝ) :
    (∑ j, ∑ i ∈ group A c j, v i) = ∑ i ∈ A, v i :=
  sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

omit [DecidableEq I] in
theorem group_sizes (A : Finset I) (c : I → Fin L) :
    (∑ j, ((group A c j).card:ℝ)) = A.card := by
  simpa using sum_groups A c (fun _ => 1)

theorem group_inter (A B : Finset I) (c : I → Fin L) (j : Fin L) :
    group A c j ∩ B = group (A ∩ B) c j := by ext; simp [group,and_assoc,and_comm]

/-- A purely static greedy coloring. Shared gates with two or more inputs of
    one color have load at most twice their average times the read budget. -/
theorem color (s : Finset G) (F : G → Finset I) (A : Finset I) {k : ℕ}
    (hc : ∀ i ∈ A, degree s F i ≤ k) (hL : 0 < L) :
    ∃ c : I → Fin L, ∀ g ∈ s, ∀ j, 2 ≤ (group A c j ∩ F g).card →
      L * (group A c j ∩ F g).card ≤ 2*k*(F g).card := by
  let _ : NeZero L := ⟨hL.ne'⟩
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [group]⟩
  | @insert i A hi ih =>
    obtain ⟨c,hc'⟩ := ih fun j hj => hc j (mem_insert_of_mem hj)
    let T := s.filter fun g => i ∈ F g
    let load := fun (j : Fin L) g => ((group A c j ∩ F g).card:ℝ) / (F g).card
    have total (g) : (∑ j, load j g) ≤ 1 := by
      simp only [load,group_inter,← sum_div,group_sizes]
      exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_card inter_subset_right)) (by positivity)
    have cost : (∑ j, ∑ g ∈ T, load j g) ≤ ∑ _j : Fin L, (k:ℝ)/L := by
      rw [sum_comm]
      refine (sum_le_sum fun g _ => total g).trans ?_
      simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,mul_div_cancel₀ _
        (by positivity : (L:ℝ) ≠ 0)]
      exact Nat.cast_le.mpr (hc i (mem_insert_self ..))
    obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty cost
    let d := Function.update c i j
    refine ⟨d,?_⟩
    intro g hg l
    have eq : group (insert i A) d l ∩ F g = if i ∈ F g ∧ j = l then
        insert i (group A c l ∩ F g) else group A c l ∩ F g := by
      ext a
      by_cases ha : a = i
      · subst a; by_cases e : j = l <;> by_cases h : i ∈ F g <;> simp [group,d,hi,e,h]
      simp [group,d,ha]; split <;> simp [ha]
    rw [eq]
    split
    · rename_i e
      obtain ⟨hi',rfl⟩ := e
      rw [card_insert_of_notMem (by simp [group,hi])]
      intro hh
      have bound := (single_le_sum (f := load j) (s:=T) (fun _ _ => by unfold load; positivity)
        (mem_filter.mpr ⟨hg,hi'⟩)).trans hj
      have fp : 0 < (F g).card := card_pos.mpr ⟨i,hi'⟩
      unfold load at bound
      have hr := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
      have hn : (group A c j ∩ F g).card * L ≤ k*(F g).card := by exact_mod_cast hr
      nlinarith
    · exact hc' g hg l

#print axioms color
end AlignedCells
