module
public import FourModel

@[expose] public section
namespace ThreePoint.Four
open Finset
noncomputable section

/-- Each unordered edge, followed by its complementary edge. -/
private def edges : List (Row × Row × Row × Row) :=
  [(0,1,2,3), (0,2,1,3), (0,3,1,2), (1,2,0,3), (1,3,0,2), (2,3,0,1)]

private theorem edge_mem : ∀ a b c d : Row, FourRows a b c d →
    (min a b, max a b, min c d, max c d) ∈ edges := by
  unfold FourRows
  decide +kernel

private theorem sort_alone {T : Finset Tag} {t : Tag} {a b : Row} (h : Alone T t a b) :
    Alone T t (min a b) (max a b) := by
  rcases le_total a b with hab | hba
  · rwa [min_eq_left hab, max_eq_right hab]
  · rw [min_eq_right hba, max_eq_left hba]
    exact ⟨h.1.symm, fun u hu ne => (h.2 u hu ne).symm⟩

private theorem sort_paired {T : Finset Tag} {a b c d : Row} (h : Paired T a b c d) :
    Paired T (min a b) (max a b) (min c d) (max c d) := by
  obtain ⟨u, hu, h₁, h₂, h₃⟩ := h
  refine ⟨u, hu, ?_⟩
  rw [h₁, h₂] at h₃
  simp only [min_def, max_def]
  split <;> split <;> simp [h₁, h₂, h₃]

/-- `allowPair` admits a paired witness in place of the second isolated edge. -/
private def eligible (T : Finset Tag) (allowPair : Bool) (t : Tag) : Prop :=
  ∃ e ∈ edges, Alone T t e.1 e.2.1 ∧
    (Alone T t e.2.2.1 e.2.2.2 ∨ allowPair = true ∧ Paired T e.1 e.2.1 e.2.2.1 e.2.2.2)

private instance (T : Finset Tag) (t : Tag) (a b : Row) : Decidable (Alone T t a b) :=
  @instDecidableAnd (bit t a ≠ bit t b) _ inferInstance
    (@Multiset.decidableForallMultiset Tag T.val
      (fun u => u ≠ t → bit u a = bit u b) (fun _ => inferInstance))

private instance (T : Finset Tag) (a b c d : Row) : Decidable (Paired T a b c d) :=
  @Multiset.decidableExistsMultiset Tag T.val
    (fun u => bit u a = bit u b ∧ bit u c = bit u d ∧ bit u a ≠ bit u c) (fun _ => inferInstance)

private instance (T : Finset Tag) (p : Bool) : DecidablePred (eligible T p) := by
  intro t
  unfold eligible
  infer_instance

private theorem of_double {T : Finset Tag} {t : Tag} (p : Bool) (h : Double T t) :
    eligible T p t := by
  obtain ⟨a,b,c,d,rows,h₁,h₂⟩ := h
  exact ⟨_, edge_mem a b c d rows, sort_alone h₁, Or.inl (sort_alone h₂)⟩

private theorem of_discount {T : Finset Tag} {t : Tag} (h : Discount T t) :
    eligible T true t := by
  rcases h with h | ⟨a,b,c,d,rows,h₁,h₂⟩
  · exact of_double true h
  · exact ⟨_, edge_mem a b c d rows, sort_alone h₁, Or.inr ⟨rfl, sort_paired h₂⟩⟩

private def mask (a b c d e f g : Bool) : Tag → Bool
  | (false,false,false) => false
  | (false,false,true) => a
  | (false,true,false) => b
  | (false,true,true) => c
  | (true,false,false) => d
  | (true,false,true) => e
  | (true,true,false) => f
  | (true,true,true) => g

private def table (a b c d e f g : Bool) : Finset Tag :=
  univ.filter fun t => mask a b c d e f g t

set_option maxHeartbeats 1200000 in
private theorem tabulated : ∀ a b c d e f g : Bool,
    let T := table a b c d e f g
    fee T + (T.filter (eligible T true)).card + (T.filter (eligible T false)).card ≤ 4 := by
  decide +kernel

open scoped Classical in
/-- Isolation credits and the initial fee draw on the same four units. -/
theorem credits (T : Finset Tag) (clean : zero ∉ T) :
    fee T + (T.filter (Discount T)).card + (T.filter (Double T)).card ≤ 4 := by
  let m (t : Tag) := decide (t ∈ T)
  have eq : table (m (false,false,true)) (m (false,true,false)) (m (false,true,true))
      (m (true,false,false)) (m (true,false,true)) (m (true,true,false)) (m (true,true,true)) = T := by
    unfold zero at clean
    ext ⟨x,y,z⟩
    simp only [table, mem_filter, mem_univ, true_and]
    cases x <;> cases y <;> cases z <;> simp [mask, m, clean]
  have h := tabulated (m (false,false,true)) (m (false,true,false)) (m (false,true,true))
    (m (true,false,false)) (m (true,false,true)) (m (true,true,false)) (m (true,true,true))
  rw [eq] at h
  exact le_trans (Nat.add_le_add (Nat.add_le_add (le_refl _)
    (card_le_card (monotone_filter_right T fun _ _ => of_discount)))
    (card_le_card (monotone_filter_right T fun _ _ => of_double false))) h

#check credits
#print axioms credits
end
end ThreePoint.Four
