module

public import FirstBit

/-! The uniform-address specialization of the first-bit theorem. Zero bits
allow only a decoder sign, whereas one forward bit attains the square norm
of the character transform up to an absolute constant. -/

@[expose] public section
namespace SelectiveLookup.FirstBit
open Finset Matrix
noncomputable section

section General
variable {E ι : Type} [Fintype E] [Fintype ι] [DecidableEq ι]

private theorem phi_output (μ : E → ℝ) (odd : E → Vec ι) (u : Vec ι → ZMod 2) :
    phi odd (.leaf u) μ univ = ∑ g, sgn (u g) * dsum odd μ g := by
  simp only [phi, Proto.run, dsum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem zero_forward (μ : E → ℝ) (hμ : ∀ e, 0 ≤ μ e) (h1 : ∑ e, μ e = 1)
    (odd : E → Vec ι) :
    optCorr μ odd 0 0 = (∑ g, |dsum odd μ g|) / (Fintype.card (Vec ι) : ℝ) := by
  let u : Vec ι → ZMod 2 := fun g => if 0 ≤ dsum odd μ g then 0 else 1
  have hu (g : Vec ι) : sgn (u g) * dsum odd μ g = |dsum odd μ g| := by
    by_cases h : 0 ≤ dsum odd μ g
    · simp [u, h, sgn_zero, abs_of_nonneg h]
    · simp [u, h, sgn_one, abs_of_neg (lt_of_not_ge h)]
  have hc : corr μ odd (.leaf u) = (∑ g, |dsum odd μ g|) / (Fintype.card (Vec ι) : ℝ) := by
    rw [corr_eq, phi_output]
    simp only [hu, abs_of_nonneg (sum_nonneg fun g _ => abs_nonneg (dsum odd μ g))]
  refine le_antisymm ?_ (le_csSup_of_le (optCorr_bddAbove μ hμ h1 odd 0 0)
    ⟨.leaf u, le_rfl, le_rfl, rfl⟩ hc.ge)
  refine csSup_le ⟨_, .leaf u, le_rfl, le_rfl, rfl⟩ ?_
  rintro _ ⟨P,hf,hb,rfl⟩
  cases P with
  | enc => simp [Proto.fwd] at hf
  | dec => simp [Proto.fb] at hb
  | leaf out =>
    rw [corr_eq, phi_output]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [abs_mul, abs_sgn, one_mul] using
      (abs_sum_le_sum_abs (fun g => sgn (out g) * dsum odd μ g) univ)

/-- No order statistics remain in the one-bit bounds. -/
theorem one_forward (μ : E → ℝ) (hμ : ∀ e, 0 ≤ μ e) (h1 : ∑ e, μ e = 1)
    (odd : E → Vec ι) :
    √(qd odd μ) / (4 * √3) ≤ optCorr μ odd 1 0 ∧ optCorr μ odd 1 0 ≤ √(2 * qd odd μ) := by
  obtain ⟨A,hA⟩ := exists_isTop_oddMass μ odd 1
  have h := theorem11 μ hμ h1 odd 1 0 le_rfl A hA
  constructor
  · apply le_trans _ h.1
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [qd_eq, ← sum_add_sum_compl A]
    have hp := oddMass_nonneg μ hμ odd
    have hhead : ∑ s ∈ A, oddMass μ odd s ^ 2 ≤ (∑ s ∈ A, oddMass μ odd s) ^ 2 := by
      rw [sq, sum_mul]
      exact sum_le_sum fun s hs => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (single_le_sum (fun t _ => hp t) hs) (hp s)
    have htail : 0 ≤ ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h0 : 0 ≤ ∑ s ∈ A, oddMass μ odd s := sum_nonneg fun t _ => hp t
    rw [pow_one]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 * ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2 by positivity),
      mul_nonneg h0 (Real.sqrt_nonneg (2 * ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2))]
  · refine csSup_le ⟨_, .leaf (fun _ => 0), by simp [Proto.fwd], le_rfl, rfl⟩ ?_
    rintro _ ⟨P,hf,hb,rfl⟩
    have hu := (corr_le μ hμ h1 odd ∅ 1 0 P hf hb).trans (min_le_right _ _)
    simpa [qd_eq] using hu

end General

section Uniform
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def uniformLaw (ι : Type) [Fintype ι] (B : ℕ) (_ : Fin B → ι) : ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) ^ B

def signMean (g : Vec ι) : ℝ := (∑ i, sgn (g i)) / Fintype.card ι

def signMoment (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ) : ℝ :=
  (∑ g : Vec ι, |signMean g| ^ B) / Fintype.card (Vec ι)

omit [DecidableEq ι] in
theorem uniform_sum [Nonempty ι] (B : ℕ) : ∑ x, uniformLaw ι B x = 1 := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [uniformLaw, h]

private theorem sign_sum {α : Type} (s : Finset α) (v : α → ZMod 2) :
    sgn (∑ i ∈ s, v i) = ∏ i ∈ s, sgn (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, sgn_add, ih]

theorem uniform_transform (B : ℕ) (g : Vec ι) :
    dsum oddVec (uniformLaw ι B) g = signMean g ^ B := by
  have h : signMean g ^ B = ∏ _ : Fin B, ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ * sgn (g i) := by
    simp [← mul_sum, signMean, div_eq_mul_inv, mul_comm]
  rw [h, prod_univ_sum (fun _ => (univ : Finset ι)), Fintype.piFinset_univ]
  refine sum_congr rfl fun x _ => ?_
  rw [chi, ← sum_lookup_eq, sign_sum, prod_mul_distrib]
  simp [uniformLaw]

theorem uniform_energy (B : ℕ) : qd oddVec (uniformLaw ι B) = signMoment ι (2 * B) := by
  have hn : (Fintype.card (Vec ι) : ℝ) ≠ 0 := by positivity
  rw [signMoment, eq_div_iff hn, mul_comm, ← sum_dsum_sq]
  refine sum_congr rfl fun g _ => ?_
  rw [uniform_transform, Nat.mul_comm, pow_mul, ← abs_pow, sq_abs]

theorem uniform_protocols [Nonempty ι] (B : ℕ) :
    optCorr (uniformLaw ι B) oddVec 0 0 = signMoment ι B ∧
    √(signMoment ι (2 * B)) / (4 * √3) ≤ optCorr (uniformLaw ι B) oddVec 1 0 ∧
    optCorr (uniformLaw ι B) oddVec 1 0 ≤ √(2 * signMoment ι (2 * B)) := by
  have hp : ∀ e, 0 ≤ uniformLaw ι B e := fun _ => by unfold uniformLaw; positivity
  constructor
  · rw [zero_forward _ hp (uniform_sum B)]
    simp only [signMoment, uniform_transform, abs_pow]
  · rw [← uniform_energy]
    exact one_forward _ hp (uniform_sum B) _

end Uniform
end
end SelectiveLookup.FirstBit
