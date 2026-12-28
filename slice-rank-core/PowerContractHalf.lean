module

public import PowerContractUnion

/-! The factor one half for a single coloured comparison and for an
arbitrary assignment of members to trials with smaller test maxima. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags

variable {I F R P Q K : Type*} [Fintype I] [Nonempty I] [Field F] [Fintype K]
  {X W : I → Type*} {Y Z : K → I → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (W i)] [∀ k i, Fintype (Z k i)] [∀ k i, Fintype (Y k i)]
  {s ε A : ℝ} {T : R → (∀ i, X i) → F}
  {D : ∀ k, Q → (∀ i, Z k i) → F} {d : ∀ k i, Basis (Z k i) F (Z k i → F)}
  {z : ∀ k i, Z k i → ℝ}

def threshold (s : ℝ) (k : ℕ) := allowance s/k

theorem unit_contraction (hs : 1 < s) (hs' : s ≤ 2)
    (upper : energy s (fun _ => 1) T ≤ A)
    (ref : ∀ k, Simultaneous (d k) (D k) (z k))
    (reference : ∀ k, pathEnergy s (fun _ => 1) (z k) ≤ A)
    (c : I → K) (f : K → Q → R) (L : ∀ k i, (X i → F) →ₗ[F] (Y k i → F))
    (N : ∀ k i, (Z k i → F) →ₗ[F] (Y k i → F))
    (common : ∀ k q, act (L k) (T (f k q)) = act (N k) (D k q))
    (lower : ∀ k, (1-ε)*A ≤ energy s (fun _ => 1) (fun q => act (L k) (T (f k q))))
    (fixed : ∀ i, Function.Bijective (L (c i) i))
    (M : ∀ i, (X i → F) →ₗ[F] (W i → F)) (g : P → R)
    (kill : ∀ i, ((levelSpan F (d (c i) i) (z (c i) i) (threshold s (Fintype.card I))).map
      (N (c i) i)).comap (L (c i) i) ≤ LinearMap.ker (M i)) :
    energy s (fun _ => 1) (fun p => act M (T (g p))) ≤ payment s * Fintype.card K * ε * A := by
  obtain ⟨_,_,opt,_⟩ := exists_optimum hs (fun _ => zero_le_one) T
  rw [opt.energy_eq] at upper
  have hp : 0 < (Fintype.card I : ℝ) := by positivity
  have hh : 0 < threshold s (Fintype.card I) := div_pos (allowance_pos hs) hp
  have cap : Fintype.card I*threshold s (Fintype.card I) ≤ allowance s :=
    (mul_div_cancel₀ _ hp.ne').le
  exact (family_contraction hs hs' (fun _ => zero_lt_one) opt.cover ref upper reference c f L N
    common lower fixed M g hh cap kill).trans_eq (by ring)

theorem half_cost {χ : ℝ} (hs : 1 < s) (hc : 0 < χ) (A : ℝ) :
    payment s * χ * colourTolerance s χ * A = A/2 := by
  have sp : 0 < s-1 := by linarith
  unfold payment colourTolerance
  field_simp; ring

/-- Classes may use independent enlarged covers and trial maxima. No
compatibility between their high spaces or their basis choices is needed. -/
theorem trial_contraction {G : Type*} [Fintype G] [Nonempty G] {χ : ℝ} (hs : 1 < s) (hc : 0 < χ)
    (T : R → (∀ i, X i) → F) (trial : R → G) (a : G → ℝ) (le : ∀ j, a j ≤ A)
    (cost : ∀ j, energy s (fun _ => 1) (part T trial j) ≤
      payment s * χ * colourTolerance s (χ*Fintype.card G) * a j) :
    energy s (fun _ => 1) T ≤ A/2 := by
  have gp : 0 < (Fintype.card G : ℝ) := by positivity
  have p : 0 < colourTolerance s (χ*Fintype.card G) := by
    have : 0 < s-1 := by linarith
    unfold colourTolerance; positivity
  refine (energy_union hs (fun _ => zero_lt_one) T trial).trans ?_
  refine (sum_le_sum (s:=univ) fun j _ => (cost j).trans
    (mul_le_mul_of_nonneg_left (le j) (mul_nonneg (mul_nonneg (payment_pos hs).le hc.le) p.le))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← half_cost hs (mul_pos hc gp) A]
  ring

#check unit_contraction
#print axioms unit_contraction
#check half_cost
#print axioms half_cost
#check trial_contraction
#print axioms trial_contraction
end SliceCore.TensorTransport.Power
