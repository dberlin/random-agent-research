module

public import FilteredWords.MomentsProb

@[expose] public section

/-! # Independent coordinates of a uniform dependent tuple

The tape of the estimator is a uniform element of a dependent function type `∀ i, Ω i` (one coin per
gate). This file proves the independence facts used in note §3:

* `pl_Ex_merge`: resampling the coordinates in `S` from an independent copy does not change
  expectations;
* `pl_Ex_marginal`: a single coordinate is uniform;
* `pl_Ex_indep`: functions of disjoint coordinate sets are independent;
* `pl_Ex_coin`: a coordinate that enters only through the last argument can be integrated out
  first. -/

namespace FilteredWords

open Finset

variable {ι : Type*} {Ω : ι → Type*}

/-- A function of the tape depends only on the coordinates in `S`. -/
def pl_DepOn (S : Finset ι) (f : (∀ i, Ω i) → ℝ) : Prop :=
  ∀ ω ω' : ∀ i, Ω i, (∀ i ∈ S, ω i = ω' i) → f ω = f ω'

lemma pl_DepOn_mono {S T : Finset ι} (h : S ⊆ T) {f : (∀ i, Ω i) → ℝ} (hf : pl_DepOn S f) :
    pl_DepOn T f :=
  fun ω ω' e => hf ω ω' fun i hi => e i (h hi)

lemma pl_DepOn_mul {S : Finset ι} {f g : (∀ i, Ω i) → ℝ} (hf : pl_DepOn S f) (hg : pl_DepOn S g) :
    pl_DepOn S (fun ω => f ω * g ω) :=
  fun ω ω' e => show f ω * g ω = f ω' * g ω' by rw [hf ω ω' e, hg ω ω' e]

lemma pl_DepOn_prod {S : Finset ι} {κ : Type*} (s : Finset κ) {f : κ → (∀ i, Ω i) → ℝ}
    (hf : ∀ k ∈ s, pl_DepOn S (f k)) : pl_DepOn S (fun ω => ∏ k ∈ s, f k ω) :=
  fun ω ω' e => prod_congr rfl fun k hk => hf k hk ω ω' e

lemma pl_DepOn_const (S : Finset ι) (c : ℝ) : pl_DepOn S (fun _ : ∀ i, Ω i => c) :=
  fun _ _ _ => rfl

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]

/-- Coordinates in `S` from `a`, the others from `b`. -/
def pl_merge (S : Finset ι) (a b : ∀ i, Ω i) : ∀ i, Ω i := fun i => if i ∈ S then a i else b i

lemma pl_Ex_merge (S : Finset ι) (f : (∀ i, Ω i) → ℝ) :
    Ex f = Ex (fun b => Ex (fun a => f (pl_merge S a b))) := by
  let σ : (∀ i, Ω i) × (∀ i, Ω i) → (∀ i, Ω i) × (∀ i, Ω i) :=
    fun p => (pl_merge S p.1 p.2, pl_merge S p.2 p.1)
  have hσ : Function.Involutive σ := by
    intro p
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases hi : i ∈ S <;> simp [σ, pl_merge, hi]
  have key : ∑ b, ∑ a, f (pl_merge S a b) =
      (Fintype.card (∀ i, Ω i) : ℝ) * ∑ a, f a := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type' (fun a b => f (pl_merge S a b))]
    have := Equiv.sum_comp (Function.Involutive.toPerm σ hσ)
      (fun p : (∀ i, Ω i) × (∀ i, Ω i) => f p.1)
    simp only [Function.Involutive.coe_toPerm] at this
    change ∑ p, f (σ p).1 = _
    rw [this, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  simp only [Ex]
  rw [← Finset.sum_div, key]
  rcases eq_or_ne (Fintype.card (∀ i, Ω i) : ℝ) 0 with hN | hN
  · rw [hN]; simp
  · field_simp

lemma pl_Ex_marginal [∀ i, Nonempty (Ω i)] (i : ι) (h : Ω i → ℝ) :
    Ex (fun ω : ∀ j, Ω j => h (ω i)) = Ex h := by
  let e := Equiv.piSplitAt i Ω
  have h1 : ∑ ω : ∀ j, Ω j, h (ω i) = ∑ p : Ω i × (∀ j : {j // j ≠ i}, Ω j), h p.1 :=
    e.sum_comp (fun p => h p.1)
  have h2 : Fintype.card (∀ j, Ω j) =
      Fintype.card (Ω i) * Fintype.card (∀ j : {j // j ≠ i}, Ω j) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hR : (Fintype.card (∀ j : {j // j ≠ i}, Ω j) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hC : (Fintype.card (Ω i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Ex]
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
  rw [← Finset.mul_sum]
  field_simp

lemma pl_Ex_indep (S : Finset ι) {f₁ f₂ : (∀ i, Ω i) → ℝ} (h₁ : pl_DepOn S f₁)
    (h₂ : pl_DepOn (univ \ S) f₂) : Ex (fun ω => f₁ ω * f₂ ω) = Ex f₁ * Ex f₂ := by
  rw [pl_Ex_merge S]
  have e : ∀ a b : ∀ i, Ω i, f₁ (pl_merge S a b) * f₂ (pl_merge S a b) = f₁ a * f₂ b := by
    intro a b
    congr 1
    · exact h₁ _ _ fun i hi => by simp [pl_merge, hi]
    · exact h₂ _ _ fun i hi => by
        simp only [mem_sdiff, mem_univ, true_and] at hi
        simp [pl_merge, hi]
  simp only [e]
  simp only [Ex_mul_const]
  exact Ex_const_mul _ _

lemma pl_Ex_coin [∀ i, Nonempty (Ω i)] (i : ι) (Fn : (∀ j, Ω j) → Ω i → ℝ)
    (hF : ∀ ω ω' : ∀ j, Ω j, (∀ j, j ≠ i → ω j = ω' j) → ∀ c, Fn ω c = Fn ω' c) :
    Ex (fun ω => Fn ω (ω i)) = Ex (fun ω => Ex (Fn ω)) := by
  rw [pl_Ex_merge {i}]
  refine Ex_congr fun b => ?_
  have e : ∀ a : ∀ j, Ω j, Fn (pl_merge {i} a b) (pl_merge {i} a b i) = Fn b (a i) := by
    intro a
    rw [show pl_merge {i} a b i = a i by simp [pl_merge]]
    exact hF _ _ (fun j hj => by simp [pl_merge, hj]) _
  simp only [e]
  exact pl_Ex_marginal i (Fn b)

end FilteredWords
