module

public import SearchBound

@[expose] public section

namespace AdaptiveSearch

open Finset

/-- Fraction of the `m` tests accepting `x`. -/
noncomputable def acceptingFraction {ι A : Type*} {m : ℕ}
    (test : Fin m → (ι → A) → Bool) (x : ι → A) : ℝ :=
  ((univ.filter fun i => test i x = true).card : ℝ) / m

/-- Read-`k` upper tail. We only need the read bound at stochastic coordinates.
When the product mean is zero the event is null (rather than using a logarithm at zero). -/
theorem readK_tail {ι A : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype A] [DecidableEq A] {P : ι → A → ℝ} (hP : ∀ j, IsLaw (P j))
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (sets : Fin m → Finset ι)
    (test : Fin m → (ι → A) → Bool)
    (htest : ∀ i x y, (∀ j ∈ sets i, y j = x j) → test i y = test i x)
    (hread : ∀ j, Stochastic P j → (univ.filter fun i => j ∈ sets i).card ≤ k)
    {s : ℝ} (hs : testMean (prodLaw P) (acceptingFraction test) < s) :
    let p := testMean (prodLaw P) (acceptingFraction test)
    let E := univ.filter fun x => s ≤ acceptingFraction test x
    (p = 0 → ∑ x ∈ E, prodLaw P x = 0) ∧
    ∑ x ∈ E, prodLaw P x ≤ Real.exp (-(m / (k : ℝ)) * binaryKL s p) := by
  intro p E
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hν := (isLaw_prodLaw hP).1
  have ht : ∀ x, 0 ≤ acceptingFraction test x := fun _ => by unfold acceptingFraction; positivity
  have hp0 : 0 ≤ p := sum_nonneg fun x _ => mul_nonneg (hν x) (ht x)
  have hE : ∀ x ∈ E, s ≤ acceptingFraction test x := fun _ hx => (mem_filter.mp hx).2
  rcases (show 0 ≤ ∑ x ∈ E, prodLaw P x from sum_nonneg fun x _ => hν x).eq_or_lt with h | h
  · exact ⟨fun _ => h.symm, h.symm.trans_le (Real.exp_pos _).le⟩
  have hp : 0 < p := testMean_pos_of_crossing hν hν (fun _ hx => hx) ht (hp0.trans_lt hs) hE h
  refine ⟨fun he => (hp.ne' he).elim, ?_⟩
  let ℬ : RandAlg (Fin m) ι A Unit 1 := {
    q := fun _ => 1 / m
    q_nonneg := fun _ => by positivity
    q_sum := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hm0.ne']
    tree := fun i => ⟨fun _ _ => sets i, fun _ => (), fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩ }
  have hcross := crossing_generic ℬ (by decide) hP E h (fun i x => test i x = true)
    (fun i x y ha => by
      rw [htest i x y (fun j hj => ha j (mem_biUnion.mpr ⟨0, mem_range.mpr (by decide), hj⟩))])
    (fun _ => 0) (by intros; omega) rfl (C := (k : ℝ) / m) (by positivity) (by
      intro x _ j hj r hr
      have hr0 : r = 0 := by omega
      rw [hr0]
      simp only [range_zero, sum_empty, Real.exp_zero, sum_const_zero, zero_add, one_mul]
      change (∑ i, if j ∈ (ℬ.tree i).firstAt 0 x then 1 / (m : ℝ) else 0) ≤ _
      have he : ∀ i, (ℬ.tree i).firstAt 0 x = sets i := fun i => by
        simp [ℬ, BatchAlg.firstAt, BatchAlg.askedBefore]
      simp only [he]
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hread j hj)) hm0.le)
  have heq : (fun x => ∑ i, if test i x = true then ℬ.q i else 0) = acceptingFraction test := by
    funext x
    change (∑ i, if test i x = true then 1 / (m : ℝ) else 0) = _
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    rfl
  rw [heq] at hcross
  have hlow : s ≤ eventAcceptance (prodLaw P) (acceptingFraction test) E := by
    rw [eventAcceptance, le_div_iff₀ h, mul_comm, Finset.sum_mul]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hE x hx) (hν x)
  have hhigh : eventAcceptance (prodLaw P) (acceptingFraction test) E ≤ 1 := by
    rw [eventAcceptance, div_le_iff₀ h, one_mul]
    refine sum_le_sum fun x _ => mul_le_of_le_one_right (hν x) ?_
    rw [acceptingFraction, div_le_one hm0]
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (by simp))
  have hkl := (binaryKL_mono hp le_rfl hs hlow hhigh).trans hcross
  rw [one_div, Real.log_inv, div_mul_eq_mul_div, le_div_iff₀ hm0] at hkl
  rw [← Real.log_le_log_iff h (Real.exp_pos _), Real.log_exp, ← neg_div, div_mul_eq_mul_div,
    le_div_iff₀ hk0]
  linarith only [hkl]

end AdaptiveSearch
