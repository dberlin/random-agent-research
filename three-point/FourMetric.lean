module
public import FourPoint

@[expose] public section
namespace ThreePoint.Four
open Finset
noncomputable section

variable {I : Type} [Fintype I]

/-- Hamming distance between two labeled rows. -/
def distance (X : Rows I) (j k : Row) : ℕ :=
  (univ.filter fun i => X j i ≠ X k i).card

/-- Number of coordinates inducing the given cut, ignoring orientation. -/
def cutCount (X : Rows I) (t : Tag) : ℕ :=
  (univ.filter fun i => tag X (input i) = t).card

-- Singleton cuts indexed by their isolated row, balanced cuts by the partner of row 0.
local notation "s₀" => ((true,true,true) : Tag)
local notation "s₁" => ((true,false,false) : Tag)
local notation "s₂" => ((false,true,false) : Tag)
local notation "s₃" => ((false,false,true) : Tag)
local notation "b₁" => ((false,true,true) : Tag)
local notation "b₂" => ((true,false,true) : Tag)
local notation "b₃" => ((true,true,false) : Tag)

private theorem sum_tags (f : Tag → ℕ) :
    ∑ t, f t = f zero + f s₀ + f s₁ + f s₂ + f s₃ + f b₁ + f b₂ + f b₃ := by
  rw [show (univ : Finset Tag) = {zero,s₀,s₁,s₂,s₃,b₁,b₂,b₃} by decide]
  simp [zero, Nat.add_assoc]

private theorem by_cut (X : Rows I) (p : Tag → Prop) [DecidablePred p] :
    (univ.filter fun i => p (tag X (input i))).card = ∑ t, if p t then cutCount X t else 0 := by
  rw [card_filter, ← sum_fiberwise univ (fun i => tag X (input i))]
  refine sum_congr rfl fun t _ => ?_
  calc
    _ = ∑ _i ∈ univ.filter (fun i => tag X (input i) = t), if p t then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by by_cases h : p t <;> simp [h, cutCount]

/-- Each cut contributes its multiplicity precisely to the pairs it separates. -/
theorem distance_counts (X : Rows I) (j k : Row) :
    distance X j k =
      let d := fun t => if bit t j ≠ bit t k then cutCount X t else 0
      d s₀ + d s₁ + d s₂ + d s₃ + d b₁ + d b₂ + d b₃ := by
  have bit_at (i : I) (r : Row) : bit (tag X (input i)) r = (X r i ^^ X 0 i) := by
    rcases (show ∀ r : Row, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by decide) r with rfl | rfl | rfl | rfl
    · exact (Bool.xor_self _).symm
    all_goals rfl
  have eq : distance X j k =
      (univ.filter fun i => bit (tag X (input i)) j ≠ bit (tag X (input i)) k).card := by
    simp [distance, bit_at]
  rw [eq, by_cut X (fun t => bit t j ≠ bit t k), sum_tags]
  simp only [show ∀ r, bit zero r = false by decide, ne_eq, not_true_eq_false, ite_false, zero_add]

private theorem span_counts (X : Rows I) :
    (spanCols X).card = cutCount X s₀ + cutCount X s₁ + cutCount X s₂ + cutCount X s₃ +
      cutCount X b₁ + cutCount X b₂ + cutCount X b₃ := by
  rw [spanCols, by_cut X (fun t => t ≠ zero), sum_tags]
  simp [zero]

/-- Before any gates the available nonconstant cuts are exactly those with positive count. -/
theorem types_counts (X : Rows I) :
    types X [] = univ.filter fun t => t ≠ zero ∧ 0 < cutCount X t := by
  ext t
  simp only [types, mem_filter, mem_univ, true_and, cutCount, card_pos, Finset.Nonempty]
  refine and_congr_right fun nz => ⟨?_, ?_⟩
  · rintro ⟨f, af, rfl⟩
    rcases af with ⟨b, h⟩ | ⟨i, b, h⟩ | ⟨g, hg, _⟩
    · exact (nz (by simp [tag, norm, h, zero])).elim
    · have cancel (x y : Bool) : ((x ^^ b) ^^ (y ^^ b)) = (x ^^ y) := by
        cases x <;> cases y <;> cases b <;> rfl
      exact ⟨i, by simp only [tag, norm, h, cancel]⟩
    · cases hg
  · rintro ⟨i, rfl⟩
    exact ⟨input i, .inr (.inl ⟨i, Signed.refl _⟩), rfl⟩

private theorem fee_counts (X : Rows I) :
    fee (types X []) =
      let p := fun t => if 0 < cutCount X t then 1 else 0
      min 4 (max (p s₀ + p s₁ + p s₂ + p s₃)
        (p s₀ + p s₁ + p s₂ + p s₃ + p b₁ + p b₂ + p b₃ - 2)) := by
  rw [fee, types_counts, filter_filter, card_filter, card_filter, sum_tags, sum_tags]
  simp [zero, oddTag]

/-- Explicit price in terms of the seven nonconstant cut multiplicities. -/
theorem price_counts (X : Rows I) :
    price X =
      let c := cutCount X
      let p := fun t => if 0 < c t then 1 else 0
      Fintype.card I + (c s₀ + c s₁ + c s₂ + c s₃ + c b₁ + c b₂ + c b₃) +
        min 4 (max (p s₀ + p s₁ + p s₂ + p s₃)
          (p s₀ + p s₁ + p s₂ + p s₃ + p b₁ + p b₂ + p b₃ - 2)) - 5 := by
  rw [price, span_counts, fee_counts]

/-- The change in the number of varying coordinates is the change in each singleton
multiplicity and the negative of the change in each balanced multiplicity. -/
private theorem count_shift {X Y : Rows I} (h : ∀ j k, distance X j k = distance Y j k) :
    let x := (spanCols X).card
    let y := (spanCols Y).card
    cutCount X s₀ + y = cutCount Y s₀ + x ∧ cutCount X s₁ + y = cutCount Y s₁ + x ∧
    cutCount X s₂ + y = cutCount Y s₂ + x ∧ cutCount X s₃ + y = cutCount Y s₃ + x ∧
    cutCount X b₁ + x = cutCount Y b₁ + y ∧ cutCount X b₂ + x = cutCount Y b₂ + y ∧
    cutCount X b₃ + x = cutCount Y b₃ + y := by
  have h01 := h 0 1
  have h02 := h 0 2
  have h03 := h 0 3
  have h12 := h 1 2
  have h13 := h 1 3
  have h23 := h 2 3
  simp [distance_counts, bit] at h01 h02 h03 h12 h13 h23
  simp only [span_counts]
  omega

/-- Equal labeled distances leave at most a quarter of the coordinates and three fee
units ambiguous. The numerical estimate does not require the rows to be distinct. -/
theorem distance_gap {X Y : Rows I} (h : ∀ j k, distance X j k = distance Y j k) :
    price X ≤ price Y + Fintype.card I / 4 + 3 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := count_shift h
  have upperFee : fee (types X []) ≤ 4 := min_le_left _ _
  rcases lt_trichotomy (spanCols X).card (spanCols Y).card with lt | eq | gt
  · unfold price
    omega
  · rw [eq] at a b c d e f g
    simp only [Nat.add_right_cancel_iff] at a b c d e f g
    simp only [price_counts, a, b, c, d, e, f, g]
    omega
  · have delta : (spanCols X).card ≤ (spanCols Y).card + Fintype.card I / 4 := by
      have bound := card_le_univ (spanCols X)
      have total := span_counts X
      omega
    have lowerFee : 1 ≤ fee (types Y []) := by
      have he : 0 < cutCount Y b₁ := by omega
      have hf : 0 < cutCount Y b₂ := by omega
      have hg : 0 < cutCount Y b₃ := by omega
      simp only [fee_counts, ite_eq_left he, ite_eq_left hf, ite_eq_left hg]
      omega
    unfold price
    omega

#check distance_gap
#print axioms distance_gap
end
end ThreePoint.Four
