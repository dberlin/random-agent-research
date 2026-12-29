module

public import ExecutionArithmetic
public import MonoClockCore

@[expose] public section
namespace ThresholdCounting.ExecutionArithmetic
open ProductPanel

/-- The score-entry charge for a succinct summand is independent of the
number of field assignments to its support. -/
theorem fractions {X n L k S v c j p : ℕ} (big : 2 ≤ X) (hn : n ≤ X) (hL : L ≤ X)
    (hk : k ≤ X) (hj : j ≤ X) (hs : S ≤ X^2) (hv : v ≤ X^2) (hc : c ≤ X^12) (hp : p ≤ X^9) :
    phaseEvalB k S (CFrac.mevB k v c) (S+1) p + n * repB n L L ≤ X^133 ∧
    pinB n + (phaseR S (S+1) p + 3)^2 ≤ X^133 ∧
    k * (CFrac.mcompB v c j + 1) ≤ X^60 ∧ k * (CFrac.mcmpB v c j + 1) ≤ X^30 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 j 1 0 := ⟨by simpa using hj⟩
  have : Pw X 1 S 2 0 := ⟨by simpa using hs⟩
  have : Pw X 1 v 2 0 := ⟨by simpa using hv⟩
  have : Pw X 1 c 12 0 := ⟨by simpa using hc⟩
  have hop : opB v ≤ X^10 := Pw.bound1 X _ big (by decide)
  have : Pw X 1 (opB v) 10 0 := ⟨by simpa using hop⟩
  have hwidth : S+1 ≤ X^3 := Pw.bound1 X _ big (by decide)
  have entry : CFrac.mevB k v c ≤ X^16 := Pw.bound1 X _ big (by decide)
  obtain ⟨phase,pin⟩ := PhaseArithmetic.phase big hn hL hk hs hwidth entry hp
  exact ⟨phase,pin,Pw.bound1 X _ big (by decide),Pw.bound1 X _ big (by decide)⟩

end ThresholdCounting.ExecutionArithmetic
