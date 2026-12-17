import TraceWindow
import LiftedMoment

namespace LocalAcceptance
open Finset Real
open Sparse

/-- The local trace hypothesis follows from the one-copy arithmetic estimate.
The constant in the window is independent of the program and the schedule. -/
theorem fourth_estimate {m d C : ℕ} (hm : 2 ≤ m) (hc : 4096 ≤ C) : FourthEstimate m d C := by
  intro s hw A B ha hb hab
  let t := (s.b+s.a-1)/s.a
  obtain ⟨pt,ht,hba,hta⟩ := tuple_bounds hw
  have hd : 21 ≤ d := by
    have := hw.2.2.2.2.1
    have pos := hw.1.trans_le hw.2.1
    have := (Nat.le_mul_of_pos_right C pos).trans this
    omega
  have fit : d ≤ GrowingBudget.binExp m t 1 := by
    rw [GrowingBudget.binExp,Nat.le_div_iff_mul_le (by unfold t; positivity),mul_one,mul_comm]
    exact hw.2.2.2.2.2.1
  have moment := GrowingBudget.lifted_moment (t := t) (h := 1) A B hab
    (by rw [ha,hb]; exact hw.2.1) (by rw [ha,hb]; exact hba) pt (by decide) hd fit
  simp only [ha,hb,pow_one,Nat.cast_one,one_mul,mul_one] at moment
  simp only [transport _ _ A B _ hab,← mul_sum]
  rw [Equiv.sum_comp (word m) (fun z => GrowingBudget.trace4
    (GrowingBudget.lifted A B z (GrowingBudget.bin d) t))]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left moment (by positivity))
    (by positivity)).trans (absorb_trace hm hc hw pt ht hta)

#print axioms fourth_estimate
end LocalAcceptance
