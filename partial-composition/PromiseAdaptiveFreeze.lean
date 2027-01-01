module

public import PromiseAdaptiveAccounting

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open WeightedRounding (tensor)
variable {I K : Type} {S : Finset K} {s : Finset ℕ} {N j : ℕ} {a : K → ℝ}
    {U : K → ℕ → Finset I}


def raw (U : K → ℕ → Finset I) (y : ℕ → I → ℝ) (k : K) (j : ℕ) := ∏ i ∈ U k j, y j i

def Bounded (s : Finset ℕ) (S : Finset K) (a : K → ℝ) (U : K → ℕ → Finset I) :=
  ∀ y : ℕ → I → ℝ, (∀ j i, |y j i| ≤ 1) → |tensor s S a (raw U y)| ≤ 1

def freeze (a : K → ℝ) (U : K → ℕ → Finset I) (j : ℕ) (y : I → ℝ) (k : K) :=
  (∏ i ∈ U k j,y i)*a k

lemma freeze_eq (fresh : j ∉ s) (y : ℕ → I → ℝ) :
    tensor (insert j s) S a (raw U y) = tensor s S (freeze a U j (y j)) (raw U y) := by
  unfold tensor
  apply sum_congr rfl
  intro k _
  rw [prod_insert fresh,freeze,raw]
  ring

lemma freeze_bound (h : Bounded (insert j s) S a U) (fresh : j ∉ s) {y : I → ℝ}
    (cap : ∀ i, |y i| ≤ 1) : Bounded s S (freeze a U j y) U := by
  intro z hz
  let v := Function.update z j y
  have c (l i) : |v l i| ≤ 1 := by
    by_cases e : l = j
    · subst l; simpa [v] using cap i
    simpa [v,e] using hz l i
  have t := h v c
  rw [freeze_eq fresh,show v j = y from Function.update_self ..] at t
  apply le_trans _ t
  apply le_of_eq
  congr 1
  unfold tensor
  apply sum_congr rfl
  intro k _
  congr 1
  apply prod_congr rfl
  intro l hl
  have e : l ≠ j := by rintro rfl; contradiction
  simp [raw,v,e]

def remaining (s : Finset ℕ) (a : K → ℝ) (R : K → ℕ → ℝ) (k : K) := (∏ l ∈ s, R k l)*a k

lemma freeze_sum (R : K → ℕ → ℝ) (y : I → ℝ) : tensor s S (freeze a U j y) R =
    ∑ k ∈ S, (∏ i ∈ U k j, y i) * remaining s a R k := by
  unfold tensor freeze remaining
  apply sum_congr rfl
  intro k _
  ring

end PartialComposition.Adaptive
