module

public import PromiseAdaptiveSupport
public import SmallAccuracy

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Weighted ProductLaw FractionalPacking ParityReset
open WeightedRounding (tensor)
variable {I : Type} [Fintype I] {w : I → ℕ} {D j : ℕ} {p : Cube I → ℝ}


def baseCost (p : Cube I → ℝ) (b : I → ℕ) := (active p).sup fun S => ∑ i ∈ S, b i

def peak (w : I → ℕ) (p : Cube I → ℝ) (b : I → ℕ) (j : ℕ) := (band w (used p) j).sup b

def orders (D : ℕ) (w : I → ℕ) (p : Cube I → ℝ) (δ : ℕ → ℝ) (j : ℕ) :=
  keep (Nat.log 2 D) j (occupancy w p j) (δ j)

def bill (D : ℕ) (w : I → ℕ) (p : Cube I → ℝ) (δ : ℕ → ℝ) (b : I → ℕ) :=
  baseCost p b + ∑ j ∈ bands w p, orders D w p δ j * (peak w p b j + peak w p b j)

variable {Ω T : Type} {x : T → Ω → ℝ}

lemma degree_prod (s : Finset ℕ) (f : ℕ → Ω → ℝ) (d : ℕ → ℕ) (h : ∀ j ∈ s, Deg x (d j) (f j)) :
    Deg x (∑ j ∈ s, d j) (fun z => ∏ j ∈ s, f j z) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact Deg.const 1
  | insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- The individual high-precision bills are summed within each monomial
before the maximum is taken. -/
lemma one_cost (D : ℕ) (δ : ℕ → ℝ) (w b : I → ℕ) (u : ℕ → I → Ω → ℝ) (v : I → Ω → Bool)
    (h : ∀ i ∈ used p, Deg x (b i) (u (slot w i) i)) {S : Finset I} (hs : S ∈ active p) :
    Deg x (bill D w p δ b) (fun z => ∏ j ∈ bands w p,
      processed (band w) u v (Nat.log 2 D) (occupancy w p) δ z S j) := by
  let c (j) := ∑ i ∈ band w S j, b i
  let e (j) := peak w p b j+peak w p b j
  have d (j) : Deg x (c j + orders D w p δ j*e j)
      (term (u j) v (orders D w p δ j) (band w S j)) := by
    apply term_degree _ _ _ b
    · intro i hi
      obtain ⟨a,eq⟩ := mem_filter.mp hi
      rw [← eq]
      exact h _ (in_used hs a)
    · intro i hi
      obtain ⟨a,eq⟩ := mem_filter.mp hi
      have peak_le : b i ≤ peak w p b j := le_sup (f:=b) (mem_filter.mpr ⟨in_used hs a,eq⟩)
      exact Nat.add_le_add peak_le peak_le
  apply (degree_prod (bands w p) _ _ (fun j _ => d j)).mono
  rw [sum_add_distrib,bill,show (∑ j ∈ bands w p, c j) = ∑ i ∈ S, b i from
    sum_fiberwise_of_maps_to (participates w hs) b]
  exact Nat.add_le_add (le_sup (f:=fun T => ∑ i ∈ T, b i) hs) le_rfl

def synthesis (D : ℕ) (w : I → ℕ) (p : Cube I → ℝ) (δ : ℕ → ℝ)
    (u : ℕ → I → Ω → ℝ) (v : I → Ω → Bool) (z : Ω) :=
  tensor (bands w p) (active p) (walshCoeff p)
    (processed (band w) u v (Nat.log 2 D) (occupancy w p) δ z)

theorem synthesis_degree (D : ℕ) (δ : ℕ → ℝ) (w b : I → ℕ) (u : ℕ → I → Ω → ℝ) (v : I → Ω → Bool)
    (h : ∀ i ∈ used p, Deg x (b i) (u (slot w i) i)) :
    Deg x (bill D w p δ b) (synthesis D w p δ u v) := by
  unfold synthesis tensor
  apply Deg.sum _ (fun S z => (∏ j ∈ bands w p,
    processed (band w) u v (Nat.log 2 D) (occupancy w p) δ z S j)*walshCoeff p S)
  intro S hS
  convert (one_cost D δ w b u v h hS).smul (walshCoeff p S) using 1
  funext z
  exact mul_comm ..

theorem synthesis_error (hp : Budget w bit D p) (unit : ∀ z, |p z| ≤ 1) (δ : ℕ → ℝ)
    (lo : ∀ j ∈ bands w p, 0 ≤ δ j) (u : ℕ → I → Ω → ℝ) (v : I → Ω → Bool)
    (prec : ∀ j ∈ bands w p, ∀ i z, Accurate (v i z) (δ j) (u j i z)) (z : Ω) :
    |p (fun i => v i z) - synthesis D w p δ u v z| ≤ 1/128 := by
  have e := tensor_error u v z (occupancy w p) δ lo (fun j hj i => prec j hj i z)
    (fun j _ S hS => le_sup (f:=fun T => (band w T j).card) hS) (fun _ hj => fit hp hj) (unit_tensor w unit)
  rw [tensor_eq,SmallError.corner p (fun i => v i z)] at e
  exact e

end PartialComposition.Adaptive
