module
public import WeightedDeletion

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

variable {n a b c : ℕ}

def segment (w : Fin n → ℕ) (h r : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin n => h ≤ i.val ∧ i.val < r), (w i : ℝ)

def outside (w : Fin n → ℕ) (r : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin n => r ≤ i.val), (w i : ℝ)^2

private theorem shift_sum (h : ℕ) (f : Fin n → ℝ)
    (p : ℕ → Prop) [DecidablePred p] (q : ℕ → Prop) [DecidablePred q]
    (eq : ∀ k, q k ↔ h ≤ k ∧ p (k-h)) :
    (∑ j ∈ univ.filter (fun j : Fin (n-h) => p j.val), f ⟨h+j.val, by omega⟩) =
      ∑ i ∈ univ.filter (fun i : Fin n => q i.val), f i := by
  refine sum_bij (fun j _ => ⟨h+j.val, by omega⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (eq _).mpr ⟨Nat.le_add_right _ _, by
      rw [Nat.add_sub_cancel_left]; exact (mem_filter.mp hj).2⟩⟩
  · intro i _ j _ e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  · intro i hi
    obtain ⟨lo, hp⟩ := (eq _).mp (mem_filter.mp hi).2
    exact ⟨⟨i.val-h, by omega⟩, mem_filter.mpr ⟨mem_univ _, hp⟩, Fin.ext (Nat.add_sub_of_le lo)⟩

theorem suffix_gauge (w : Fin n → ℕ) {h r : ℕ} (hr : h ≤ r) :
    gauge (suffix w h) (r-h) = segment w h r + Real.sqrt ((↑(r-h) : ℝ) * outside w r) := by
  unfold gauge segment outside suffix
  refine congrArg₂ (· + ·) ?_ (congrArg Real.sqrt (congrArg ((↑(r-h) : ℝ) * ·) ?_))
  · exact shift_sum h (fun i => (w i : ℝ)) (· < r-h) (fun k => h ≤ k ∧ k < r) (by intros; omega)
  · exact shift_sum h (fun i => (w i : ℝ)^2) (r-h ≤ ·) (r ≤ ·) (by intros; omega)

theorem segment_add (w : Fin n → ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    segment w a b + segment w b c = segment w a c := by
  unfold segment
  rw [← sum_union]
  · apply sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  · exact disjoint_left.mpr fun _ hi hj => (mem_filter.mp hi).2.2.not_ge (mem_filter.mp hj).2.1

private theorem segment_const (hab : a ≤ b) (hbn : b ≤ n) (B : ℝ) :
    (∑ _i ∈ univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val < b), B) = ↑(b-a) * B := by
  rw [sum_const, nsmul_eq_mul]
  suffices (univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val < b)).card = b-a by rw [this]
  rw [← card_range (b-a)]
  refine card_bij (fun i _ => i.val-a) ?_ ?_ ?_
  · intro i hi
    obtain ⟨_, lo, hi⟩ := mem_filter.mp hi
    exact mem_range.mpr (by omega)
  · intro i hi j hj e
    have := (mem_filter.mp hi).2.1
    have := (mem_filter.mp hj).2.1
    exact Fin.ext (by omega)
  · intro k hk
    have := mem_range.mp hk
    exact ⟨⟨a+k, by omega⟩, mem_filter.mpr ⟨mem_univ _, Nat.le_add_right _ _,
      show a+k < b by omega⟩, Nat.add_sub_cancel_left _ _⟩

theorem segment_le (w : Fin n → ℕ) {B : ℝ} (hab : a ≤ b) (hbn : b ≤ n)
    (bound : ∀ i : Fin n, a ≤ i.val → i.val < b → (w i : ℝ) ≤ B) :
    segment w a b ≤ ↑(b-a) * B := by
  rw [← segment_const hab hbn]
  exact sum_le_sum fun i hi => bound i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2

theorem le_segment (w : Fin n → ℕ) {B : ℝ} (hab : a ≤ b) (hbn : b ≤ n)
    (bound : ∀ i : Fin n, a ≤ i.val → i.val < b → B ≤ (w i : ℝ)) :
    ↑(b-a) * B ≤ segment w a b := by
  rw [← segment_const hab hbn]
  exact sum_le_sum fun i hi => bound i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2

#check suffix_gauge
#print axioms suffix_gauge
#check segment_add
#print axioms segment_add
#check segment_le
#print axioms segment_le
#check le_segment
#print axioms le_segment
end PartialComposition.Weighted
