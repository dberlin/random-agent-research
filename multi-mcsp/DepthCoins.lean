module

public import DepthFraction

@[expose] public section
noncomputable section
namespace Multi.DepthLadder
open Classical Finset Filter Multi.ParityEdges Multi.TwistedLadder Multi.LadderConsequences

private theorem price {b C R d t k : ℕ} {L : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hi : (t:ℝ) ≤ ((C:ℝ)+2)*L) (more : b < 2*(R*t^d*(12*t))*k) :
    rate C R d * (b:ℝ) / L^(d+1) < k := by
  have pos : 0 < L := by linarith
  have paid : (b:ℝ) < 24*R*(t:ℝ)^(d+1)*k := by
    have q : b < 24*R*t^(d+1)*k := more.trans_eq (by rw [pow_succ]; ring)
    exact_mod_cast q
  rw [rate,div_lt_iff₀ (by positivity),one_div,inv_mul_eq_div,div_lt_iff₀ (by positivity)]
  refine paid.trans_le ?_
  calc
    _ ≤ 24*R*(((C:ℝ)+2)*L)^(d+1)*k := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The independent seed law may change at every length. All realized
    budgets, not only the budgets on correct outputs, satisfy the size cap.
    The rate agrees with the deterministic theorem on both parity classes. -/
theorem eventual_depth_advantage {ι : Type*} {l : Filter ι} {C R d : ℕ} {c : ℝ}
    (external : DepthDecay d R) (P : ι → Params) {u v w : ι → ℕ}
    (hn : Tendsto (fun i => (P i).n) l atTop) (hc : 0 < c) (hC : 2 ≤ C)
    (linear : ∀ᶠ i in l, c * ((P i).n:ℝ) ≤ (P i).b)
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C * Real.logb 2 (P i).n ∧
      (v i:ℝ) ≤ C * Real.logb 2 (P i).n ∧ w i ≤ (P i).n^C)
    {Ω : ι → Type*} (seeds : ∀ i, Finset (Ω i)) (weight : ∀ i, Ω i → ℝ)
    (nn : ∀ i, ∀ z ∈ seeds i, 0 ≤ weight i z) (norm : ∀ i, ∑ z ∈ seeds i, weight i z = 1)
    (out : ∀ i, Ω i → Cube (P i).b → Answer (u i) (v i)) (decode : ∀ i, (Fin (v i) → Bool) → ℕ)
    (bits : ∀ᶠ i in l, ∃ hu : 1 ≤ u i, ∀ z ∈ seeds i, ∀ j,
      Gate (edges (P i)) (w i) d (fun x => word hu (v i) (out i z x) j = true))
    (low : ∀ᶠ i in l, ∀ z ∈ seeds i, ∀ x, (decode i (out i z x).2:ℝ) ≤
      rate C R d * ((P i).b:ℝ) / (Real.logb 2 (P i).n)^(d+1)) :
    ∀ᶠ i in l, (∑ z ∈ seeds i, weight i z * switchSuccessProb (univ.filter fun x =>
      Fits {(out i z x).1} (decode i (out i z x).2))) ≤
      1/2 + (1 / (2:ℝ)^(rate C R d * ((P i).b:ℝ) / (Real.logb 2 (P i).n)^d)) / 2 := by
  filter_upwards [depth_schedule d P hn hc hC external.2.1 linear width,bits,low]
    with i band hw budget
  obtain ⟨ht,ut,vt,bt,cap,room,hL,lo,hi⟩ := band
  obtain ⟨hu,each⟩ := hw
  obtain ⟨one,lt,pay,more⟩ := cutoff_bounds external.2.1 ht room bt
  have upper := price external.2.1 hL hi more
  refine (depth_randomized external ht hu ut vt (le_max_right _ _) cap lt pay
    (seeds i) (weight i) (nn i) (norm i) (out i) (fun z hz j => (each z hz j).enlarge
      (le_max_left _ _)) (decode i) ?_).trans ?_
  · intro z hz x
    have h := Nat.cast_lt.mp ((budget z hz x).trans_lt upper)
    omega
  · rw [Nat.sub_add_cancel one]
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast (2:ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    have pos : 0 < Real.logb 2 (P i).n := by linarith
    rw [pow_succ,← div_div] at upper
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    have step := (div_lt_iff₀ pos).mp upper
    refine step.le.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (lo.trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4))) (by positivity)

end Multi.DepthLadder
