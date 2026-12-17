module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace CorrelationFacets
open Finset

/-- A nonempty helper set contributes at most K-1 before ordinary items.
    `inside` counts ordinary items common to the selected sets. -/
theorem helper_bound (k t inside outside cost : ℤ) (hk : 1 ≤ k)
    (charge : inside * (inside - 1) + 2 * outside ≤ 2 * cost) :
    2 * (t * (k - 1) + inside + outside - cost) - t * (t - 1) * (k - 1) ≤ 2 * k := by
  have step (u : ℤ) : 0 ≤ (u - 1) * (u - 2) := by
    by_cases h : u ≤ 1
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have aux := mul_nonneg (step t) (sub_nonneg.mpr hk)
  linarith only [charge, step inside, aux]

section Elimination
variable {V H A : Type} [AddCommGroup A]

/-- Subtracting the empty and singleton rows in either mixed control layer. -/
theorem mixed_layer (base l r : A) (empty : base = 0) (one : base + l + r = 0) :
    r = -l := by
  rw [empty, zero_add] at one
  exact eq_neg_of_add_eq_zero_right one

/-- Reduced equations of the tight rows. `cover` selects one helper for each
    ordinary vertex; `star` is the common member. Pairs are indexed only
    where the corresponding coefficient is still unknown. -/
structure Rows (star : V) (cover : V → H) (conflict : V → V → Prop)
    (outside : H → V → Prop) (clique : Finset V) (c : A) (l : V → A) (u : H → A)
    (p : V → V → A) (q : H → V → A) (r : H → H → A) : Prop where
  hub : ∀ a, c - u a - l star = 0
  tie : ∀ i, c - u (cover i) - l i = 0
  pin : c - ∑ i ∈ clique, l i = 0
  edge : ∀ i j, conflict i j → ∃ a, c - u a - l i - l j + p i j = 0
  cross : ∀ a i, outside a i → ∃ j, c - u a - l j - l i + q a i = 0
  double : ∀ a b, a ≠ b → c - u a - u b - l star + r a b = 0

theorem rigidity {star : V} {cover : V → H} {conflict : V → V → Prop}
    {outside : H → V → Prop} {clique : Finset V} {c : A} {l : V → A} {u : H → A}
    {p : V → V → A} {q : H → V → A} {r : H → H → A}
    (z : Rows star cover conflict outside clique c l u p q r) :
    c = clique.card • l star ∧ (∀ i, l i = l star) ∧ (∀ a, u a = c - l star) ∧
    (∀ i j, conflict i j → p i j = l star) ∧
    (∀ a i, outside a i → q a i = l star) ∧ (∀ a b, a ≠ b → r a b = c - l star) := by
  have hl (i : V) : l i = l star :=
    (sub_eq_zero.mp (z.tie i)).symm.trans (sub_eq_zero.mp (z.hub (cover i)))
  have hu (a : H) : u a = c - l star := by
    rw [← sub_eq_zero.mp (z.hub a)]; abel
  refine ⟨?_, hl, hu, ?_, ?_, ?_⟩
  · rw [sub_eq_zero.mp z.pin, sum_congr rfl (fun i _ => hl i), sum_const]
  · intro i j hij
    obtain ⟨a, ha⟩ := z.edge i j hij
    rw [sub_eq_zero.mp (z.hub a), hl i, hl j, sub_self, zero_sub] at ha
    exact neg_add_eq_zero.mp ha |>.symm
  · intro a i hai
    obtain ⟨j, hj⟩ := z.cross a i hai
    rw [sub_eq_zero.mp (z.hub a), hl j, hl i, sub_self, zero_sub] at hj
    exact neg_add_eq_zero.mp hj |>.symm
  · intro a b hab
    have h := z.double a b hab
    rw [sub_eq_zero.mp (z.hub a), hu b] at h
    calc
      r a b = r a b - (l star - (c - l star) - l star + r a b) := by rw [h, sub_zero]
      _ = c - l star := by abel

end Elimination

/-- The two-copy join distinguishes the ordered SAT/UNSAT pair. -/
theorem cliff (f g : ℤ) (hg : g = 0 ∨ g = 1) :
    2 * f + g = 2 ↔ f = 1 ∧ g = 0 := by omega

#print axioms helper_bound
#print axioms mixed_layer
#print axioms rigidity
#print axioms cliff
end CorrelationFacets
