module
public import WeightedReal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

variable {n : ℕ} {μ γ : Fin n → ℝ} {W : ℝ} {f : Promise (Cube (Fin n))}

/-- Both identities are on all real space. A nonzero generator root pays for
its multiplier before squaring; a discarded generator has only zero roots. -/
def Certified (μ : Fin n → ℝ) (B : ℝ) (P : (Fin n → ℝ) → ℝ) : Prop :=
  Cost μ B P ∧ ∃ (m : (Fin n → ℝ) → ℝ) (r : ℕ)
    (p : Fin r → (Fin n → ℝ) → ℝ) (q : Fin n → Fin r → (Fin n → ℝ) → ℝ),
    Cost μ (B/2) m ∧ (∀ j, Cost μ (B/2) (p j)) ∧
    (∀ i j, q i j = 0 ∨ Cost μ (B/2 - μ i) (q i j)) ∧
    (∀ t, (1 + P t)/2 = m t ^ 2) ∧
    ∀ t, (1 - P t)/2 = (∑ j, p j t ^ 2) + ∑ i, (1 - t i ^ 2) * ∑ j, q i j t ^ 2

def Robust (f : Promise (Cube (Fin n))) (γ : Fin n → ℝ) (P : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ t, (∀ i, |t i| ≤ 1) → |P t| ≤ 1) ∧ ∀ t b, Forced f γ t b → 3/5 ≤ sgn b * P t

/-- The unequal-margin upper theorem for every partial outer promise. -/
theorem HasWitness.margins
    (h : HasWitness (fun i => μ i / γ i) {x | f x = some false} {y | f y = some true} W)
    (pos : ∀ i, 0 < μ i) (hg : ∀ i, 0 < γ i) (nn : 0 ≤ W) :
    ∃ P, Certified μ (38600*W) P ∧ Robust f γ P := by
  obtain ⟨L,hL,lo⟩ := integer_prices pos
  let w (i : Fin n) := ⌈L * μ i⌉₊
  have low (i) : L * μ i ≤ (w i : ℝ) := Nat.le_ceil _
  have wp (i) : 0 < w i := Nat.cast_pos (α:=ℝ) |>.mp ((mul_pos hL (pos i)).trans_le (low i))
  have high (i) : (w i : ℝ) / γ i ≤ 2*L * (μ i / γ i) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (hg i).le
    have up : (w i : ℝ) < L * μ i + 1 := Nat.ceil_lt_add_one (mul_pos hL (pos i)).le
    linarith [lo i]
  have h' := h.reweight (by positivity : 0 ≤ 2*L) high
  obtain ⟨D,P,m,cap,hp,hm,he,hc,good⟩ := h'.integer_margins wp hg (by positivity)
  obtain ⟨r,a,b,ha,hb,zero,eq⟩ := hc.split
  have d : (D : ℝ) / L ≤ 38600*W/2 := by
    rw [div_le_iff₀ hL]; push_cast at cap; linarith
  refine ⟨P,⟨(hp.cost hL low).mono ?_,m,r,a,b,(hm.cost hL low).mono d,
    fun j => ((ha j).cost hL low).mono d,?_,he,eq⟩,good⟩
  · rw [div_le_iff₀ hL]; linarith
  · intro i j
    rcases le_or_gt (w i) D with hle|hlt
    · right
      apply ((hb i j).cost hL low).mono
      rw [Nat.cast_sub hle, sub_div]
      exact sub_le_sub d ((le_div_iff₀ hL).mpr ((mul_comm _ _).trans_le (low i)))
    · exact .inl (zero i hlt j)

#check HasWitness.margins
#print axioms HasWitness.margins
end PartialComposition.Weighted
