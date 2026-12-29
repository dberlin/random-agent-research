module

public import PhaseArithmetic
public import RosterArithmetic

@[expose] public section
namespace ThresholdCounting.ExecutionArithmetic
open ProductPanel

variable {X n L k S v c j p : ℕ}

/-- The two distinct charges of literal table input: building the
comparison data once and evaluating from the original entries per word. -/
private theorem literal (big : 2 ≤ X) (hn : n ≤ X) (hL : L ≤ X) (hk : k ≤ X)
    (hj : j ≤ X) (hv : v ≤ X^2) :
    evB k n L v ≤ X^16 ∧ k * (compB j n L v + 2) ≤ X^60 ∧ k * (cmpB n L v j + 1) ≤ X^21 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hL⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 j 1 0 := ⟨by simpa using hj⟩
  have : Pw X 1 v 2 0 := ⟨by simpa using hv⟩
  have hop : opB v ≤ X^10 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (opB v) 10 0 := ⟨by simpa using hop⟩
  have htab : tabB n L v ≤ X^30 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (tabB n L v) 30 0 := ⟨by simpa using htab⟩
  exact ⟨Pw.bound1 X _ big (by decide),Pw.bound1 X _ big (by decide),Pw.bound1 X _ big (by decide)⟩

theorem tables (big : 2 ≤ X) (hn : n ≤ X) (hL : L ≤ X) (hk : k ≤ X)
    (hj : j ≤ X) (hs : S ≤ X^2) (hv : v ≤ X^2) (hp : p ≤ X^9) :
    phaseEvalB k S (evB k n L v) (S+1) p + n * repB n L L ≤ X^133 ∧
    pinB n + (phaseR S (S+1) p + 3)^2 ≤ X^133 ∧
    k * (compB j n L v + 2) ≤ X^60 ∧ k * (cmpB n L v j + 1) ≤ X^21 := by
  obtain ⟨read,build,answer⟩ := literal big hn hL hk hj hv
  have hwidth : S+1 ≤ X^3 := by
    have : Fact (2 ≤ X) := ⟨big⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw X 1 S 2 0 := ⟨by simpa using hs⟩
    exact Pw.bound1 X _ big (by decide)
  obtain ⟨phase,pin⟩ := PhaseArithmetic.phase big hn hL hk hs hwidth read hp
  exact ⟨phase,pin,build,answer⟩

/-- Execution with supplied integer scores. The final charge expands the
per-answer `sumB` and zero comparison, so it needs no consumer import. -/
theorem scores (big : 2 ≤ X) (hn : n ≤ X) (hL : L ≤ X) (hk : k ≤ X)
    (hj : j ≤ X) (hs : S ≤ X^2) (hv : v ≤ X^2) (hc : c ≤ X^12) (hp : p ≤ X^9) :
    phaseEvalB k S c v p + n * repB n L L ≤ X^133 ∧
    pinB n + (phaseR S v p + 3)^2 ≤ X^133 ∧ k + 1 ≤ X^60 ∧
    2 + k * (sumB j (1+c) v + opB ((v+1)*j) + 2) ≤ X^30 := by
  have hw := hv.trans (Nat.pow_le_pow_right (by omega : 1 ≤ X) (by decide : 2 ≤ 3))
  have hr := hc.trans (Nat.pow_le_pow_right (by omega : 1 ≤ X) (by decide : 12 ≤ 16))
  obtain ⟨phase,pin⟩ := PhaseArithmetic.phase big hn hL hk hs hw hr hp
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 j 1 0 := ⟨by simpa using hj⟩
  have : Pw X 1 v 2 0 := ⟨by simpa using hv⟩
  have : Pw X 1 c 12 0 := ⟨by simpa using hc⟩
  exact ⟨phase,pin,Pw.bound1 X _ big (by decide),Pw.bound1 X _ big (by decide)⟩

end ThresholdCounting.ExecutionArithmetic
