module

public import WeightedOptimum

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
variable {n : ℕ} {μ : Fin n → ℝ} {B : ℝ} {P : (Fin n → ℝ) → ℝ}

/-- The roots must be real polynomials. Their degrees need not be
    supplied as half-integers or as multiples of a common denominator. -/
def PolynomialRoot (P : (Fin n → ℝ) → ℝ) :=
  ∃ d, Deg (fun (i : Fin n) (t : Fin n → ℝ) => t i) d P

lemma Cost.polynomial (h : Cost μ B P) : PolynomialRoot P := by
  induction h with
  | const a => exact ⟨0,Deg.const a⟩
  | var i => exact ⟨1,Deg.var i⟩
  | add _ _ ih jh =>
    obtain ⟨d,l⟩ := ih
    obtain ⟨e,r⟩ := jh
    exact ⟨max d e,(l.mono (le_max_left ..)).add (r.mono (le_max_right ..))⟩
  | mul _ _ ih jh =>
    obtain ⟨d,l⟩ := ih
    obtain ⟨e,r⟩ := jh
    exact ⟨d+e,l.mul r⟩
  | mono _ _ ih => exact ih

lemma Cost.square (h : Cost μ B P) : Cost μ (B+B) (fun t => P t ^ 2) := by
  simp only [pow_two]
  exact h.mul h

private lemma generator (hn : 0 ≤ B) (i : Fin n) (pos : 0 ≤ μ i)
    {q : (Fin n → ℝ) → ℝ} (h : q = 0 ∨ Cost μ (B/2 - μ i) q) :
    PolynomialRoot q ∧ Cost μ B (fun t => (1-t i^2)*q t^2) := by
  rcases h with rfl|h
  · refine ⟨⟨0,Deg.const 0⟩,?_⟩
    simp only [Pi.zero_apply,pow_two,mul_zero]
    exact (Cost.const 0).mono hn
  have base : Cost μ (μ i + μ i) (fun t => 1-t i^2) := by
    have s := (Cost.var (μ:=μ) i).square
    have neg := (Cost.const (-1)).mul s
    rw [zero_add] at neg
    simp only [neg_one_mul] at neg
    simp only [sub_eq_add_neg]
    exact ((Cost.const 1).mono (add_nonneg pos pos)).add neg
  exact ⟨h.polynomial,(base.mul h.square).mono (by linarith)⟩

/-- Literal common budget: charge the functions P, m², each pⱼ² and
    each (1−tᵢ²)qᵢⱼ². There is no syntactic hypothesis on root budgets. -/
def Displayed (μ : Fin n → ℝ) (B : ℝ) (P : (Fin n → ℝ) → ℝ) : Prop :=
  Cost μ B P ∧ ∃ (m : (Fin n → ℝ) → ℝ) (r : ℕ)
    (p : Fin r → (Fin n → ℝ) → ℝ) (q : Fin n → Fin r → (Fin n → ℝ) → ℝ),
    PolynomialRoot m ∧ (∀ j, PolynomialRoot (p j)) ∧ (∀ i j, PolynomialRoot (q i j)) ∧
    Cost μ B (fun t => m t ^ 2) ∧ (∀ j, Cost μ B (fun t => p j t ^ 2)) ∧
    (∀ i j, Cost μ B (fun t => (1-t i^2)*q i j t^2)) ∧
    (∀ t, (1+P t)/2 = m t ^ 2) ∧
    ∀ t, (1-P t)/2 = (∑ j, p j t ^ 2) + ∑ i, (1-t i^2) * ∑ j, q i j t ^ 2

lemma Certified.displayed (h : Certified μ B P) (pos : ∀ i, 0 ≤ μ i) : Displayed μ B P := by
  obtain ⟨main,m,r,p,q,hm,hp,hq,a,b⟩ := h
  have nn : 0 ≤ B := by
    obtain ⟨u,_,le⟩ := main.tight
    exact (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pos i)).trans le
  have g (i j) := generator nn i (pos i) (hq i j)
  exact ⟨main,m,r,p,q,hm.polynomial,fun j => (hp j).polynomial,fun i j => (g i j).1,
    hm.square.mono (by linarith),fun j => (hp j).square.mono (by linarith),
    fun i j => (g i j).2,a,b⟩

end PartialComposition.Weighted
