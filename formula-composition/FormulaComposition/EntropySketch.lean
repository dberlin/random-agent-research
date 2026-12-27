module

public import FormulaComposition.EntropyLedger
public import FormulaComposition.EntropyPaint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω α β ι : Type} [Fintype ι]

theorem H_options (s : Finset Ω) (f : Ω → α) (g : Ω → β) (S : α → Finset β)
    (hs : ∀ x ∈ s, g x ∈ S (f x)) {r : ℝ} (hr : ∀ a, log (S a).card ≤ r) :
    H s (join f g) ≤ H s f + s.card * r := by
  rw [chain,← fiber_mass s f, sum_mul]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro a _
  refine (H_range _ _ (S a) ?_).trans (mul_le_mul_of_nonneg_left (hr a) (Nat.cast_nonneg _))
  intro x hx
  obtain ⟨hx',rfl⟩ := mem_fiber.mp hx
  exact hs x hx'

theorem H_known (s : Finset Ω) (X : Ω → Row ι) (f : Ω → α) (U : α → Part ι)
    (h : ∀ x ∈ s, ∀ i v, U (f x) i = some v → X x i = v) :
    H s (join f X) + (∑ x ∈ s, known (U (f x))) * log 2 ≤
      H s f + s.card * Fintype.card ι * log 2 := by
  have hc (a : α) (_ : a ∈ s.image f) :
      H (fiber s f a) X + (fiber s f a).card * known (U a) * log 2 ≤
        (fiber s f a).card * Fintype.card ι * log 2 := by
    let t := fiber s f a
    have hi (i : ι) (_ : i ∈ univ) : H t (fun x => X x i) +
        (if U a i ≠ none then (t.card : ℝ) * log 2 else 0) ≤ (t.card : ℝ) * log 2 := by
      cases he : U a i with
      | none => simpa using bit_bound t (fun x => X x i)
      | some v =>
        have hh (x) (hx : x ∈ t) : X x i = v := h x (mem_fiber.mp hx).1 i v (by rw [(mem_fiber.mp hx).2, he])
        have hk : Knows t (fun _ => v) (fun x => X x i) :=
          fun x hx y hy _ => (hh x hx).trans (hh y hy).symm
        simpa only [H_const,reduceCtorEq,ne_eq,not_false_eq_true,ite_true,add_le_iff_nonpos_left] using hk.le
    have hh := sum_le_sum hi
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hh
    change H t X + t.card * known (U a) * log 2 ≤ t.card * Fintype.card ι * log 2
    unfold known; linarith [H_pi t X]
  have hi := sum_le_sum hc
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,fiber_mass] at hi
  rw [chain,mass s f (fun a => known (U a))]; linarith

theorem H_sparse [Nonempty ι] (s : Finset Ω) (f : Ω → Row ι) {ε : ℝ}
    (h : ∀ x ∈ s, prob (fun i => f x i = true) ≤ ε) :
    H s f ≤ (1/10^45 + 200 * ε) * (s.card : ℝ) * Fintype.card ι := by
  have ht := H_patch_bound s f (fun _ _ => false) (ε := ε) (by
    intro x hx
    have hi := h x hx
    rw [prob_card,div_le_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card ι : ℝ))] at hi
    simpa [mistakes] using hi)
  rwa [H_const,zero_add] at ht

def Accurate (X : Row ι) (U : Part ι) := ∀ i v, U i = some v → X i = v

def Outside (M : Mask ι) (U : Part ι) := avg (fun i j => U i = none ∧ M i j ≠ none)

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.H_known
