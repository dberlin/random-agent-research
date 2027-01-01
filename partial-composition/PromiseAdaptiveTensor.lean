module

public import PromiseAdaptiveFreeze

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open WeightedRounding (tensor)
variable {I K : Type} {S : Finset K} {s : Finset ℕ} {N j : ℕ} {a : K → ℝ}
    {U : K → ℕ → Finset I}


/-- A single relative-error step is enough. By conditioning on any
remaining real column we retain a bound on the whole processed polynomial. -/
def Step (S : Finset K) (U : K → ℕ → Finset I) (y : ℕ → I → ℝ)
    (R : K → ℕ → ℝ) (N j : ℕ) :=
  ∀ b : K → ℝ, (∀ t : I → ℝ, (∀ i, |t i| ≤ 1) → |∑ l ∈ S, (∏ i ∈ U l j, t i)*b l| ≤ 2) →
    |(∑ l ∈ S, raw U y l j*b l) - ∑ l ∈ S, R l j*b l| ≤ 2*allowance N j

theorem telescope (y : ℕ → I → ℝ) (valid : ∀ j i, |y j i| ≤ 1) (R : K → ℕ → ℝ)
    (fit : ∀ j ∈ s, j ≤ N) (localize : ∀ j ∈ s, Step S U y R N j)
    (cap : Bounded s S a U) :
    |tensor s S a (raw U y)-tensor s S a R| ≤ 2*∑ j ∈ s, allowance N j := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp [tensor]
  | @insert j s fresh ih =>
    have sub : ∀ i ∈ s, i ≤ N := fun i hi => fit i (mem_insert_of_mem hi)
    have loc : ∀ i ∈ s, Step S U y R N i := fun i hi => localize i (mem_insert_of_mem hi)
    have prev (t : I → ℝ) (ht : ∀ i, |t i| ≤ 1) := ih sub loc (freeze_bound cap fresh ht)
    have u (t : I → ℝ) (ht : ∀ i, |t i| ≤ 1) :
        |∑ l ∈ S, (∏ i ∈ U l j,t i)*remaining s a R l| ≤ 2 := by
      rw [← freeze_sum]
      have b := abs_le.mp (prev t ht)
      have c := abs_le.mp (freeze_bound cap fresh ht y valid)
      have e := allowance_sum sub
      rw [abs_le]
      constructor <;> linarith only [b,c,e]
    have step := localize j (mem_insert_self ..) _ u
    have eq : tensor (insert j s) S a R = ∑ l ∈ S, R l j*remaining s a R l := by
      unfold tensor remaining
      apply sum_congr rfl
      intro l _
      rw [prod_insert fresh,mul_assoc]
    rw [freeze_eq fresh y,eq,sum_insert fresh]
    apply (abs_sub_le _ (tensor s S (freeze a U j (y j)) R) _).trans
    rw [show 2*(allowance N j + ∑ i ∈ s, allowance N i) =
      2*(∑ i ∈ s, allowance N i) + 2*allowance N j by ring]
    apply add_le_add (prev _ (valid j))
    rw [freeze_sum]; exact step

variable {Ω : Type}

def processed (U : K → ℕ → Finset I) (u : ℕ → I → Ω → ℝ) (v : I → Ω → Bool)
    (N : ℕ) (d : ℕ → ℕ) (δ : ℕ → ℝ) (z : Ω) (l : K) (j : ℕ) :=
  term (u j) v (keep N j (d j) (δ j)) (U l j) z

theorem tensor_error (u : ℕ → I → Ω → ℝ) (v : I → Ω → Bool) (z : Ω)
    (d : ℕ → ℕ) (δ : ℕ → ℝ) (prec : ∀ j ∈ s, 0 ≤ δ j)
    (acc : ∀ j ∈ s, ∀ i, Accurate (v i z) (δ j) (u j i z))
    (hd : ∀ j ∈ s, ∀ l ∈ S, (U l j).card ≤ d j)
    (fit : ∀ j ∈ s, j ≤ N) (cap : Bounded s S a U) :
    |tensor s S a (raw U (fun _ i => sgn (v i z)))-tensor s S a (processed U u v N d δ z)| ≤ 1/128 := by
  have h (j) (hj : j ∈ s) : Step S U (fun _ i => sgn (v i z)) (processed U u v N d δ z) N j := by
    intro b hb
    exact band_error S b (fun l => U l j) (hd j hj) (by norm_num) hb (u j) v z (acc j hj) (prec j hj) (fit j hj)
  exact (telescope _ (fun _ _ => (abs_sgn _).le) _ fit h cap).trans (by linarith only [allowance_sum fit])

end PartialComposition.Adaptive
