module
public import BarrierAlgebra
public import StripComparison
public import EndpointEnvelopes

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Real Finset Filter
open scoped Classical Topology
variable {α : Type} [Fintype α] (p : Walk α)

/-- Stop upon leaving `[0,l²]`. The continuation at the upper exit lies
between the same two endpoint tests, regardless of the time and overshoot.
The test may be discarded when its initial barrier is zero. -/
theorem shifted_barrier (m T : ℕ) {l K u h c r : ℝ} (hl : 1 ≤ l) (hK : 0 ≤ K)
    (hz : ∀ a, |p.z a| ≤ K) (hu : 0 ≤ u) (hh : 0 ≤ h) (hhl : h ≤ l)
    (hc : |c| ≤ 3*l) (hr : 0 ≤ r) (he : p.stripProb T (l^2) h ≤ r) (restrict : Bool) :
    let L := p.lowerTest m T (l^2) (4*l) u
    let U := p.upperTest m T (l^2) K (4*l) u
    let S := if restrict = true ∧ h ≤ 0 then 0 else
      p.run (m+T) (fun z => hit u (z+(c-h))) h
    |S - h*p.run (m+T) (hit u) (l^2) / l^2| ≤ (1/l)*(U-L) + K/l^2*U + r := by
  intro L U S
  have ha : 0 < l^2 := by have := zero_lt_one.trans_le hl; positivity
  have hL : 0 ≤ L := (p.lowerTest_bounds _ _ _ _ _).1
  have hU : 0 ≤ U := (p.upperTest_bounds _ _ _ _ _ _).1
  have hU' := le_add_of_nonneg_right (a := l^2) hK
  have hf := p.test_envelopes m T T le_rfl (l^2) K (4*l) u 0 (l^2)
    (by rw [abs_zero]; linarith) hu le_rfl hU'
  simp only [add_zero] at hf
  have hd := (abs_sub _ _).trans (show |c| + |h| ≤ 4*l by rw [abs_of_nonneg hh]; linarith)
  have hz' := p.strip_comparison (m+T) T (Nat.le_add_left _ _) (fun z => hit u (z+(c-h)))
    (by intro x; unfold hit; split <;> norm_num) ha hK hz hL hU (by
      intro j hj hj' x hx hx'
      rw [Nat.add_sub_cancel] at hj
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
      exact p.test_envelopes m T t (by omega) _ _ _ _ _ _ hd hu hx hx') h hh (by nlinarith)
  apply test_error hl hK hh hhl hL hf.1 hf.2
  · unfold S
    split_ifs with hs
    · simp [le_antisymm hs.2 hh, hr]
    exact (sub_le_sub le_rfl he).trans hz'.1
  · unfold S
    split_ifs
    · exact add_nonneg (mul_nonneg (by positivity) hU) hr
    exact hz'.2.trans (add_le_add le_rfl he)

end
end CriticalOverlap.Walk
