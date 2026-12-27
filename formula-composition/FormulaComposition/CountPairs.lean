module

public import FormulaComposition.CountGreedy
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Finset Real
open scoped Classical
noncomputable section

variable {A B X Y : Type} [Fintype Y]

def fiber (S : Finset A) (f : A → Y) (y : Y) := S.filter fun a => f a = y

omit [Fintype Y] in
theorem mem_fiber {S : Finset A} {a : A} {f : A → Y} {y : Y} :
    a ∈ fiber S f y ↔ a ∈ S ∧ f a = y := mem_filter

theorem fiber_sum (S : Finset A) (f : A → Y) : ∑ y, ((fiber S f y).card : ℝ) = S.card := by
  have hh (y : Y) : ((fiber S f y).card : ℝ) = ∑ a ∈ S, if f a = y then (1 : ℝ) else 0 := by
    simp [fiber]
  simp_rw [hh]
  rw [sum_comm]; simp

/-- When two encodings both reveal the shared key and together determine
the object, one copy of the key can be saved. No uniformity assumption on
the key is needed, just a bound on the size of its fibers. -/
theorem pair_card (U : Finset X) (S : Finset A) (T : Finset B)
    (key : X → Y) (f : A → Y) (g : B → Y) (h : A → B → X) (t : ℝ) (ht : 0 ≤ t)
    (hk : ∀ y, ((fiber U key y).card : ℝ) ≤ t)
    (hu : ∀ x ∈ U, ∃ a ∈ S, ∃ b ∈ T, f a = key x ∧ g b = key x ∧ h a b = x) :
    (U.card : ℝ) ^ 2 ≤ t * S.card * T.card := by
  let p (y : Y) := Real.sqrt (fiber S f y).card
  let q (y : Y) := Real.sqrt (fiber T g y).card
  have hp (y) : p y ^ 2 = ((fiber S f y).card : ℝ) := Real.sq_sqrt (by positivity)
  have hq (y) : q y ^ 2 = ((fiber T g y).card : ℝ) := Real.sq_sqrt (by positivity)
  have hle (y : Y) : ((fiber U key y).card : ℝ) ≤ Real.sqrt t * (p y * q y) := by
    have hsub : fiber U key y ⊆ (fiber S f y ×ˢ fiber T g y).image (fun z => h z.1 z.2) := by
      intro x hx
      obtain ⟨hux, rfl⟩ := mem_fiber.mp hx
      obtain ⟨a, ha, b, hb, hf, hg, he⟩ := hu x hux
      exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨mem_filter.mpr ⟨ha, hf⟩,
        mem_filter.mpr ⟨hb, hg⟩⟩, he⟩
    have hc := (card_le_card hsub).trans card_image_le
    rw [card_product] at hc
    have hcr : ((fiber U key y).card : ℝ) ≤ (fiber S f y).card * ((fiber T g y).card : ℝ) := by exact_mod_cast hc
    have hh := mul_le_mul (hk y) hcr (Nat.cast_nonneg _) ht
    apply le_of_sq_le_sq _ (by unfold p q; positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt ht, hp, hq, sq]
    exact hh
  have hi : (U.card : ℝ) ≤ Real.sqrt t * ∑ y, p y * q y := by
    simpa only [fiber_sum, ← Finset.mul_sum] using sum_le_sum (s := univ) (fun y _ => hle y)
  have hj := Finset.sum_mul_sq_le_sq_mul_sq univ p q
  simp_rw [hp, hq, fiber_sum] at hj
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [mul_pow, Real.sq_sqrt ht, mul_assoc]
  exact mul_le_mul_of_nonneg_left hj ht

variable {k u : ℕ}

def eraseKey (J : Finset (Fin k)) (R : Tables k (Bits u)) : Tables k (Bits u) :=
  fun i => if i ∈ J then fun _ => false else R i

theorem erase_fiber (U : Finset (Tables k (Bits u))) (J : Finset (Fin k)) (y : Tables k (Bits u)) :
    ((fiber U (eraseKey J) y).card : ℝ) ≤ ((2 : ℝ) ^ (2 ^ u : ℕ)) ^ J.card := by
  let f (R : Tables k (Bits u)) (j : J) := R j
  have hi : Set.InjOn f (fiber U (eraseKey J) y) := by
    intro R hR V hV he
    funext i
    by_cases h : i ∈ J
    · exact congrFun he ⟨i, h⟩
    · have hh := congrFun ((mem_fiber.mp hR).2.trans (mem_fiber.mp hV).2.symm) i
      simpa [eraseKey, h] using hh
  have hh := (card_image_of_injOn hi).symm.le.trans (card_le_univ _)
  simpa [Bits] using (Nat.cast_le.mpr hh : ((fiber U (eraseKey J) y).card : ℝ) ≤ _)

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.pair_card
