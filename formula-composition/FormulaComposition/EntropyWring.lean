module

public import FormulaComposition.EntropyCoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω α β γ ι : Type} {s : Finset Ω} {c : Ω → γ} {a : Ω → α} {b : Ω → β}

def deficit (s : Finset Ω) (c : Ω → γ) (a : Ω → α) (b : Ω → β) :=
  2 * H s c + H s a + H s b - H s (join c a) - H s (join c b)

/-- Splitting on a bit of the context cancels *both* occurrences of its
entropy against the entropy of the sample space. -/
theorem split_deficit (s : Finset Ω) (c : Ω → γ) (a : Ω → α) (b : Ω → β)
    (e : Ω → Bool) (hc : Knows s c e) (d : ℝ)
    (hd : H s (join e a) + H s (join e b) + d ≤ 2 * H s e + H s a + H s b) :
    (∑ i ∈ s.image e, deficit (fiber s e i) c a b) + d ≤ deficit s c a b := by
  have he : Knows s c (join e c) := hc.both (fun _ _ _ _ h => h)
  have hh := he.le
  have ha : Knows s (join e (join c a)) (join c a) := fun _ _ _ _ h => congrArg Prod.snd h
  have hb : Knows s (join e (join c b)) (join c b) := fun _ _ _ _ h => congrArg Prod.snd h
  have h1 := ha.le
  have h2 := hb.le
  rw [chain s e] at hh h1 h2
  rw [chain,chain s e b] at hd
  unfold deficit
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum]
  have h3 : s.image e = @Finset.image Ω Bool (fun x y => Classical.propDecidable (x = y)) e s := by
    congr!
  rw [h3]; linarith

/-- An exact prediction from the context forbids the opposite prediction
by either child. The children jointly cover the truth bit. -/
theorem split_gain (s : Finset Ω) (c : Ω → γ) (a : Ω → α) (b : Ω → β)
    (p : γ → Prop) (q : α → Prop) (r : β → Prop) (X : Ω → Bool) (v : Bool)
    (hp : ∀ x ∈ s, p (c x) → X x = v)
    (hq : ∀ x ∈ s, X x ≠ v ↔ q (a x) ∨ r (b x)) :
    let e := fun x => decide (p (c x))
    (∑ i ∈ s.image e, deficit (fiber s e i) c a b) +
        ((s.filter fun x => p (c x)).card : ℝ) * ((s.filter fun x => X x ≠ v).card / (s.card : ℝ))
      ≤ deficit s c a b := by
  intro e
  apply split_deficit _ _ _ _ _ (fun _ _ _ _ h => by simp [e,h])
  have qa := disjoint_gain s e a (· = true) q (by
    intro x hx h h'; exact ((hq x hx).mpr (.inl h')) (hp x hx (of_decide_eq_true h)))
  have qb := disjoint_gain s e b (· = true) r (by
    intro x hx h h'; exact ((hq x hx).mpr (.inr h')) (hp x hx (of_decide_eq_true h)))
  have ht : s.filter (fun x => X x ≠ v) ⊆
      s.filter (fun x => q (a x)) ∪ s.filter (fun x => r (b x)) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rcases (hq x hx).mp he with h | h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,h⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hx,h⟩))
  have hh := (Nat.cast_le (α := ℝ)).mpr ((card_le_card ht).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  have hi := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (Nat.cast_nonneg s.card))
    (Nat.cast_nonneg (α := ℝ) (s.filter fun x => p (c x)).card)
  rw [add_div,mul_add] at hi
  simp only [e,decide_eq_true_eq] at qa qb ⊢
  linarith

/-- Explicit entropy charge for a biased coordinate. -/
theorem bit_charge (s : Finset Ω) (X : Ω → Bool) (v : Bool)
    (h : ((s.filter fun x => X x ≠ v).card : ℝ) ≤ s.card / 5) :
    H s X + s.card / 8 ≤ s.card * log 2 := by
  let w (a : Bool) : ℝ := if a = v then 3/4 else 1/4
  have hw (a : Bool) : 0 < w a := by unfold w; split <;> norm_num
  have hu : ∑ a ∈ @Finset.image Ω Bool (fun x y => Classical.propDecidable (x = y)) X s, w a ≤ 1 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => (hw a).le))
    cases v <;> norm_num [w]
  have hg := gibbs s X w (fun x _ => hw (X x))
  have h0 : -log (3/4) ≤ 1/3 := by
    rw [← log_inv]; exact (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h1 : -log (1/4) ≤ 7/5 := by
    rw [← log_inv,show ((1:ℝ)/4)⁻¹ = 2^2 by norm_num,log_pow]
    push_cast; linarith [log_two_lt_d9]
  have hh (x) (_ : x ∈ s) : -log (w (X x)) ≤ 1 / 3 + (if X x ≠ v then 16/15 else 0) := by
    by_cases hx : X x = v
    · simpa [w,hx] using h0
    simp only [w,hx,ite_false,ne_eq,not_false_eq_true,ite_true]; exact h1.trans (by norm_num)
  have hi := sum_le_sum hh
  rw [sum_add_distrib,← sum_filter] at hi
  simp only [sum_const,nsmul_eq_mul] at hi
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) s.card)]

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.split_gain
