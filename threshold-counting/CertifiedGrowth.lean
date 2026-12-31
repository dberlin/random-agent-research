module

public import CertifiedTables
public import Clock2Corollary

@[expose] public section
namespace ThresholdCounting.Certified
open ProductPanel

/-- The two growth regimes of Theorem 1, at the charged input length L.
The range bounds concern the complete cleared scores, not a sum of norms. -/
inductive WidthGrowth {K : Type} [Fintype K] (U : K → ℕ) (L e : ℕ) : Prop where
  | polynomial (c t : ℕ) (ranges : ∀ k, U k ≤ L^c)
      (count : Fintype.card K * Nat.log 2 (Nat.log 2 L) ≤ t * Nat.log 2 L)
      (power : polyC c t ≤ e)
  | bounded (c t : ℕ) (ranges : ∀ k, U k ≤ c)
      (count : Fintype.card K ≤ t * Nat.log 2 L) (power : bddC c t ≤ e)

theorem WidthGrowth.width_power {K : Type} [Fintype K] {U : K → ℕ} {L e : ℕ}
    (growth : WidthGrowth U L e) (big : 2 ≤ L) (rows : Fintype.card K ≤ L) :
    PanelCost.size (fun i => extraBits (U i)) ≤ L^e := by
  cases growth with
  | polynomial c t ranges count power =>
    exact (prod_widths_le (fun i => extraBits (U i)) L c t big rows
      (fun i => log_le_of_le_pow (ranges i)) count).trans
      (Nat.pow_le_pow_right (by omega) power)
  | bounded c t ranges count power =>
    exact (prod_widths_le_bdd (fun i => extraBits (U i)) L c t big
      (fun i => Nat.log_mono_right (ranges i)) count).trans
      (Nat.pow_le_pow_right (by omega) power)

lemma growth_cost {L E B e p : ℕ} (big : 2 ≤ L) (width : B ≤ L^e) :
    (L + E + B)^p ≤ (L + E)^((e+2)*p) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Nat.add_le_add le_rfl width).trans
    (base_le_pow (by omega) (Nat.le_add_right L E))) p

variable {I K : Type} {A : I → Type} {J : K → Type} [DecidableEq I] [Fintype I]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [Fintype K] [DecidableEq K]
    [∀ k, Fintype (J k)] {d e : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → RationalTable A d) (a : K → ℚ) (D U : K → ℕ) (he : 0 < ε)

/-- Growing comparison counts for the same `tablesRun` as in `tables`.
Both supplied arrays, the original tables, thresholds, law and precision are charged. -/
theorem growing_tables (hd : Clears (frac f a) D)
    (hu : ∀ y k, (scores (cleared (frac f a) D) y k).natAbs ≤ U k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1)
    (growth : WidthGrowth U (2 * tableInputSize w letters io ko js f a ε + certificateSize D U) e) :
    let L := 2 * tableInputSize w letters io ko js f a ε + certificateSize D U
    PanelCost.size (fun i => extraBits (U i)) ≤ L^e ∧
    (tablesRun letters io f a w ko js D U he).cost ≤
      (L + ⌈1/ε⌉₊)^((e+2)*(2*(18620*2^d))) := by
  intro L
  have raw : tableInputSize w letters io ko js f a ε ≤ L := by unfold L; omega
  have big := (tis_two w letters io ko js f a ε).trans raw
  have rows : Fintype.card K ≤ L := by
    rw [← ko.length]
    exact (tis_ko w letters io ko js f a ε).trans raw
  have width := growth.width_power big rows
  have cost := (tables letters io f a w ko js D U hd hu hw total he).2.2.2.2
  exact ⟨width,cost.trans (growth_cost big width)⟩

end ThresholdCounting.Certified
