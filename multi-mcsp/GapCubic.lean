module

public import GapPrinted

@[expose] public section
noncomputable section
namespace Multi.CoverScan.Gap
open Exec Finset Classical OrderReversal

/-- The same three polynomial-time transducers work for all graphs and all
    budgets. The verifier receives the exact printed word. On cubic graphs
    one can replace the budget field of the source by that very certificate
    and recover a cover; extraction does not read the requested columns.
    The decision and sparse promise-gap parts do not require cubicity. -/
theorem printed_extraction : ∃ W V F, TM.Prints W ∧ Reduces W ∧ TM.Prints V ∧ ReadsWitness V ∧
    TM.Prints F ∧ Correct W V ∧
    ∀ {n : ℕ} (E : Finset (Finset (Fin n))) (he : Graph E), 2 ≤ n →
      (∀ v, #{e ∈ E | v ∈ e} = 3) → ∀ k (L : Fin E.card ≃ ↥E) (c : List Bool),
      V (TM.pair (W (request E k L)) c) = [true] →
      let g := c.length / rows (CodeBit n)
      let J := base E + coverPrice E he
      c.length = g * rows (CodeBit n) ∧ J ≤ g ∧ g ≤ base E+k ∧
      ∃ C : Finset (Fin n), Cover E C ∧ C.card ≤ k ∧ base E + C.card ≤ g ∧
        J ≤ 1030 * coverPrice E he ∧ C.card - coverPrice E he ≤ g - J ∧
        (∀ M, F (graphWord E c M) = List.ofFn fun v : Fin n => decide (v ∈ C)) ∧
        ∀ ε : ℝ, 0 ≤ ε → (g : ℝ) ≤ (1+ε)*J →
          (C.card : ℝ) ≤ coverPrice E he + ε*J ∧
          (C.card : ℝ) ≤ (1+1030*ε)*coverPrice E he := by
  obtain ⟨W,time,write⟩ := instance_printer
  obtain ⟨V,F,tv,read,tf,extract⟩ := packed_extraction
  refine ⟨W,V,F,time,write,tv,read,tf,correct write read,?_⟩
  intro n E he hn cubic k L c ok g J
  have exactInput := (same_word write read hn he k L c).mp ok
  obtain ⟨len,le,C,cover,pay,factor,loss,bits,approx⟩ := extract E he hn cubic _ c exactInput
  have low : J ≤ g := (optimum hn he g).mp (actual write read hn he k L ok).2.2
  exact ⟨len,low,le,C,cover,Nat.le_of_add_le_add_left (pay.trans le),pay,factor,loss,bits,approx⟩

end Multi.CoverScan.Gap
