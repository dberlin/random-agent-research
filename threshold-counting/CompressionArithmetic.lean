module

public import ClockStep

@[expose] public section
namespace ThresholdCounting.ProductPanel.CompressionArithmetic
open Counted

variable {T n h m u len e R W α K : ℕ}

/-- Cost of the two length scans and the already bounded parameter calculation. -/
theorem setup (big : 2 ≤ T) (hn : n ≤ T) (hh : h ≤ T) {c : ℕ}
    (hc : c ≤ T * (T^2)^2) : lengthScan n + lengthScan h + c ≤ T^20 := by
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw T 1 h 1 0 := ⟨by simpa using hh⟩
  have : Pw T 1 c 5 0 := ⟨hc.trans_eq (by ring)⟩
  exact Pw.bound1 T _ big (by decide)

/-- Only the width of a fresh mean, not the size of the recursive
computation used to choose its sample, enters the selection scores. -/
private theorem width (big : 2 ≤ T) (hu : u ≤ T^4) (hl : len ≤ T) (hr : R ≤ T) :
    meanS u (2*len) R ≤ T^11 := by
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 u 4 0 := ⟨by simpa using hu⟩
  have : Pw T 1 len 1 0 := ⟨by simpa using hl⟩
  have : Pw T 1 R 1 0 := ⟨by simpa using hr⟩
  exact Pw.bound1 T _ big (by decide)

private theorem evaluation (big : 2 ≤ T) (hn : n ≤ T) (hl : len ≤ T) (he : e ≤ T)
    (hr : R ≤ T) : evalB (2*len) (childE n e R) R ≤ T^24 := by
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw T 1 len 1 0 := ⟨by simpa using hl⟩
  have : Pw T 1 e 1 0 := ⟨by simpa using he⟩
  have : Pw T 1 R 1 0 := ⟨by simpa using hr⟩
  exact Pw.bound1 T _ big (by decide)

private theorem mean_cost (big : 2 ≤ T) (hu : u ≤ T^4) {v w c : ℕ}
    (hv : v ≤ T^5) (hw : w ≤ T^11) (hc : c ≤ T^24) :
    SizedRun.storeReads u + (sumB u (1+c) v + (4*w+5)^2) ≤ T^36 := by
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 u 4 0 := ⟨by simpa using hu⟩
  have : Pw T 1 v 5 0 := ⟨by simpa using hv⟩
  have : Pw T 1 w 11 0 := ⟨by simpa using hw⟩
  have : Pw T 1 c 24 0 := ⟨by simpa using hc⟩
  exact Pw.bound1 T _ big (by decide)

theorem mean (big : 2 ≤ T) (hn : n ≤ T) (hu : u ≤ T^4) (hl : len ≤ T) (he : e ≤ T)
    (hr : R ≤ T) : meanB u (2*len) (childE n e R) R ≤ T^36 := by
  refine mean_cost big hu ?_ (width big hu hl hr) (evaluation big hn hl he hr)
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 len 1 0 := ⟨by simpa using hl⟩
  have : Pw T 1 R 1 0 := ⟨by simpa using hr⟩
  exact Pw.bound1 T _ big (by decide)

private theorem score (big : 2 ≤ T) {L c w k : ℕ} (hL : L ≤ T^3) (hm : m ≤ T^2)
    (hc : c ≤ T^13) (hw : w ≤ T^3) (hk : k ≤ T^14) :
    scoreB L m c w k ≤ T^53 ∧ scoreS L m w k ≤ T^22 := by
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 L 3 0 := ⟨by simpa using hL⟩
  have : Pw T 1 m 2 0 := ⟨by simpa using hm⟩
  have : Pw T 1 c 13 0 := ⟨by simpa using hc⟩
  have : Pw T 1 w 3 0 := ⟨by simpa using hw⟩
  have : Pw T 1 k 14 0 := ⟨by simpa using hk⟩
  have ts : termS m w k ≤ T^15 := Pw.bound1 T _ big (by decide)
  have : Pw T 1 (termS m w k) 15 0 := ⟨by simpa using ts⟩
  have tb : termB L m c w k ≤ T^39 := Pw.bound1 T _ big (by decide)
  have ss : scoreS L m w k ≤ T^22 := Pw.bound1 T _ big (by decide)
  have : Pw T 1 (termB L m c w k) 39 0 := ⟨by simpa using tb⟩
  have : Pw T 1 (scoreS L m w k) 22 0 := ⟨by simpa using ss⟩
  exact ⟨Pw.bound1 T _ big (by decide),ss⟩

private theorem draw_cost (big : 2 ≤ T) {L c w k : ℕ} (hL : L ≤ T^3) (hm : m ≤ T^2)
    (hc : c ≤ T^13) (hw : w ≤ T^3) (hk : k ≤ T^14) : drawB L m c w k ≤ T^60 := by
  obtain ⟨b,s⟩ := score big hL hm hc hw hk
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 L 3 0 := ⟨by simpa using hL⟩
  have : Pw T 1 m 2 0 := ⟨by simpa using hm⟩
  have : Pw T 1 (scoreB L m c w k) 53 0 := ⟨by simpa using b⟩
  have : Pw T 1 (scoreS L m w k) 22 0 := ⟨by simpa using s⟩
  exact Pw.bound1 T _ big (by decide)

private theorem draw (big : 2 ≤ T) (hn : n ≤ T) (ha : α ≤ T) (hh : h ≤ T)
    (hm : m ≤ T^2) (hw : W ≤ T) (hk : K ≤ T^11) :
    drawB (m*α) m (weightReads n α + (4*(W+m)+5)^2) (W+m) (measS h K) ≤ T^60 := by
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw T 1 α 1 0 := ⟨by simpa using ha⟩
  have : Pw T 1 h 1 0 := ⟨by simpa using hh⟩
  have : Pw T 1 m 2 0 := ⟨by simpa using hm⟩
  have : Pw T 1 W 1 0 := ⟨by simpa using hw⟩
  have : Pw T 1 K 11 0 := ⟨by simpa using hk⟩
  refine draw_cost big ?_ hm ?_ ?_ ?_
  all_goals exact Pw.bound1 T _ big (by decide)

/-- The recursive-call cost occurs linearly inside a single measurement.
In particular it is not substituted into the operand-width bound. -/
private theorem cell (big : 2 ≤ T) (hn : n ≤ T) (hh : h ≤ T) (hl : len ≤ T)
    (hm : m ≤ T^2) (hk : K ≤ T^11) (E : ℕ) : cellB m n len h K E ≤ T^38 * (E+1)^1 := by
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ E+1) := ⟨Nat.succ_pos _⟩
  have : Pw T (E+1) n 1 0 := ⟨by simpa using hn⟩
  have : Pw T (E+1) h 1 0 := ⟨by simpa using hh⟩
  have : Pw T (E+1) len 1 0 := ⟨by simpa using hl⟩
  have : Pw T (E+1) m 2 0 := ⟨by simpa using hm⟩
  have : Pw T (E+1) K 11 0 := ⟨by simpa using hk⟩
  have : Pw T (E+1) E 0 1 := ⟨by simp⟩
  have child : childB n len ≤ T^7 * (E+1)^0 :=
    Pw.bound T (E+1) _ big (Nat.succ_pos _) (by decide) (by decide)
  have : Pw T (E+1) (childB n len) 7 0 := ⟨child⟩
  exact Pw.bound T (E+1) _ big (Nat.succ_pos _) (by decide) (by decide)

private theorem step (big : 2 ≤ T) (hn : n ≤ T) (ha : α ≤ T) (hh : h ≤ T) (hl : len ≤ T)
    (hm : m ≤ T^2) (hw : W ≤ T) (hk : K ≤ T^11) (E : ℕ) :
    stepB n α h len m W K E ≤ T^64 * (E+1)^1 := by
  have pay := draw big hn ha hh hm hw hk
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ E+1) := ⟨Nat.succ_pos _⟩
  have : Pw T (E+1) α 1 0 := ⟨by simpa using ha⟩
  have : Pw T (E+1) m 2 0 := ⟨by simpa using hm⟩
  have : Pw T (E+1) (cellB m n len h K E) 38 1 := ⟨cell big hn hh hl hm hk E⟩
  have : Pw T (E+1) (drawB (m*α) m (weightReads n α + (4*(W+m)+5)^2)
      (W+m) (measS h K)) 60 0 := ⟨by simpa using pay⟩
  exact Pw.bound T (E+1) _ big (Nat.succ_pos _) (by decide) (by decide)

theorem loop (big : 2 ≤ T) (hn : n ≤ T) (ha : α ≤ T) (hh : h ≤ T) (hl : len ≤ T)
    (hm : m ≤ T^2) (hw : W ≤ T) (hu : u ≤ T^4) (hr : R ≤ T) (E : ℕ) :
    loopB n α h len m W (meanS u (2*len) R) E ≤ T^67 * (E+1)^1 := by
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ E+1) := ⟨Nat.succ_pos _⟩
  have : Pw T (E+1) n 1 0 := ⟨by simpa using hn⟩
  have : Pw T (E+1) m 2 0 := ⟨by simpa using hm⟩
  have : Pw T (E+1) (stepB n α h len m W (meanS u (2*len) R) E) 64 1 :=
    ⟨step big hn ha hh hl hm hw (width big hu hl hr) E⟩
  exact Pw.bound T (E+1) _ big (Nat.succ_pos _) (by decide) (by decide)

end ThresholdCounting.ProductPanel.CompressionArithmetic
