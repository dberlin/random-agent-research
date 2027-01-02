module

public import ChartGaussian
public import AngularEnergy
public import LocalWitness

@[expose] public section

namespace SphericalCovering

open Module Real MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {r : ℝ}

/-- The four finite chart ranges, excluding the exterior interval. -/
def ChartRange (n : ℕ) (K : ℝ) : Prop :=
  (41 ≤ n ∧ n ≤ 45 ∧ 992*n ≤ 1600*((n : ℝ)-K) ∧ 1600*((n : ℝ)-K) ≤ (directEnd n : ℝ)*n) ∨
  (46 ≤ n ∧ n ≤ 99 ∧ (lowStart n : ℝ) ≤ K ∧ 1000*K ≤ (exteriorCut n : ℝ)*n) ∨
  (n = 100 ∧ 12 ≤ K ∧ K ≤ 34) ∨
  (101 ≤ n ∧ n ≤ 365 ∧ (highStart n : ℝ) ≤ K ∧ 1000*K ≤ (exteriorCut n : ℝ)*n)

def ExteriorRange (n : ℕ) (K : ℝ) : Prop :=
  (1 ≤ K ∧ 400*K ≤ 2401) ∨ (n ≤ 399 ∧ (exteriorCut n : ℝ)*n ≤ 1000*K)

theorem LocalRange.split {K : ℝ} (h : LocalRange n K) :
    ExteriorRange n K ∨ ChartRange n K ∨
      ∃ d : AngularLoss.Band, d ≠ .calibration ∧ d.Covers n K := by
  cases h with
  | initial _ h k => exact .inl (.inl ⟨h,k⟩)
  | exterior _ h k => exact .inl (.inr ⟨h,k⟩)
  | direct a b c d => exact .inr (.inl (.inl ⟨a,b,c,d⟩))
  | low a b c d => exact .inr (.inl (.inr (.inl ⟨a,b,c,d⟩)))
  | hundred a b c => exact .inr (.inl (.inr (.inr (.inl ⟨a,b,c⟩))))
  | high a b c d => exact .inr (.inl (.inr (.inr (.inr ⟨a,b,c,d⟩))))
  | angular6 a b c d =>
    exact .inr (.inr ⟨.initial, (by intro e; cases e), show (46 : ℝ) ≤ n by exact_mod_cast a,
      show (n : ℝ) ≤ 599 by exact_mod_cast b, c,d⟩)
  | angular7 a b c d =>
    exact .inr (.inr ⟨.low, (by intro e; cases e), show (46 : ℝ) ≤ n by exact_mod_cast a,
      show (n : ℝ) ≤ 399 by exact_mod_cast b, .inl ⟨c,d⟩⟩)
  | angular9 a b c d =>
    have a' : 46 ≤ n := by omega
    exact .inr (.inr ⟨.low, (by intro e; cases e), show (46 : ℝ) ≤ n by exact_mod_cast a',
      show (n : ℝ) ≤ 399 by exact_mod_cast b,
      .inr ⟨by exact_mod_cast a,c,d⟩⟩)
  | angular12 a b c d =>
    exact .inr (.inr ⟨.bridge, (by intro e; cases e), show (101 : ℝ) ≤ n by exact_mod_cast a,
      show (n : ℝ) ≤ 399 by exact_mod_cast b, .inl ⟨c,d⟩⟩)
  | angular18 a b c d =>
    exact .inr (.inr ⟨.high, (by intro e; cases e), show (181 : ℝ) ≤ n by exact_mod_cast a,
      show (n : ℝ) ≤ 321 by exact_mod_cast b, c,d⟩)
  | angular24 a b c d =>
    have a' : 101 ≤ n := by omega
    have b' : n ≤ 399 := by omega
    exact .inr (.inr ⟨.bridge, (by intro e; cases e), show (101 : ℝ) ≤ n by exact_mod_cast a',
      show (n : ℝ) ≤ 399 by exact_mod_cast b',
      .inr ⟨by exact_mod_cast a,by exact_mod_cast b,c,d⟩⟩)

namespace ChartGaussian

/-- The chart test after localization to a putative counterexample. Both the
rational minorants and the exact tangents are permitted. The two chart
methods bound the same Taylor remainder by different fourth integrals. -/
def MomentTest (b : Basis (Fin n) ℝ E) : Prop :=
  let u := parameter b
  0 < epsilon b u → ∃ p q : ℝ, (∀ w : ℝ, 1 + w + p*w^2 + q*w^3 ≤ exp w) ∧
    mean u (positiveCone n) (fun x => remainder (W b u x)) / epsilon b u ^ 2 <
      A b u p + epsilon b u * B b u q

theorem price_of_moment_test [FiniteDimensional ℝ E] (b : Basis (Fin n) ℝ E)
    (hn : 1 < n) (hr : r ∈ Set.Ioo 0 (π/2)) (hk : 1 < capParameter n r)
    (hb : ∀ i, ‖b i‖ = 1) (hs : SignedCondition b r)
    (hnot : ¬ RegularChamber b (capParameter n r))
    (hmono : StrictMonoOn (regularPrice n) (Set.Ioo 0 n)) (htest : MomentTest b) :
    regularPrice n (capParameter n r) < price (basisForm b) := by
  obtain ⟨hl, hu⟩ := parameter_bounds b hn hb hs
  have mono := hmono (capParameter_bounds (by omega : 0 < n) hr)
    (show parameter b ∈ Set.Ioo (0 : ℝ) n from ⟨by linarith, hu⟩)
  rcases (show 0 ≤ epsilon b (parameter b) from Real.sqrt_nonneg _).eq_or_lt with h | h
  · rw [price_of_epsilon_zero b h.symm]
    exact mono (lt_of_le_of_ne hl (fun e => hnot (e.symm ▸ (epsilon_zero_iff b).mp h.symm)))
  obtain ⟨p, q, hm, ht⟩ := htest h
  exact (hmono.monotoneOn (capParameter_bounds (by omega) hr) ⟨by linarith, hu⟩ hl).trans_lt
    (price_of_test b hn (hk.le.trans hl) hu rfl hb h hm ht)

end ChartGaussian

end SphericalCovering
