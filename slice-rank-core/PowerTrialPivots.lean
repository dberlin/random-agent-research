module

public import PowerListGapPatch
public import PowerTrialGeometry

/-! Choose reference flags before any residual test. The active-axis
marginal of the weighted optimum has multiplier one. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset Module PivotSchedule ListPack TwoFlags

variable {I J K L F : Type} [Fintype I] [Field F] {X : I → Type} {Y : J → Type}
  {H : SimpleGraph I} {G : SimpleGraph J} {C : I → J → Prop}
  {a : ∀ i, X i → L} {b : ∀ j, Y j → L}
  {D S B : ∀ i, Finset (X i)} {Q : Finset (∀ j, Y j)}
  {T : (∀ j, Y j) → (∀ i, X i) → F} {s h α A : ℝ}

/-- The pivot indices live on the restricted reference alphabets.
`flatten piv` is their actual footprint on the original active axes. -/
structure Interpolation (H : SimpleGraph I) (a : ∀ i, X i → L)
    (B : ∀ i, Finset (X i)) (V : ∀ i, Submodule F (↥(B i) → F)) where
  piv : ∀ i, Finset (B i)
  coeff : ∀ i, B i → piv i → F
  safe : Admissible H.Adj a (flatten piv)
  size : (∑ i, (piv i).card) ≤ ∑ i, finrank F (V i)
  interpolate : ∀ i, ∀ x : B i, Available H.Adj a univ (flatten piv) i x.val →
    ∀ f ∈ V i, f x = ∑ w, coeff i x w * f w

theorem interpolation_exists (H : SimpleGraph I) (a : ∀ i, X i → L)
    (B : ∀ i, Finset (X i)) (V : ∀ i, Submodule F (↥(B i) → F)) :
    Nonempty (Interpolation H a B V) := by
  obtain ⟨P,c,safe,cost,interp⟩ := simultaneous H.Adj (fun h => h.symm)
    (fun _ h => h.ne rfl) (fun i (x : B i) => a i x.val) V
  refine ⟨⟨P,c,flatten_admissible P safe,cost,?_⟩⟩
  intro i x ok
  exact interp i x (fun j hj edge y hy => ok j hj edge y.val (mem_image_of_mem _ hy))

/-- Use the actual reference for axis i, not one optimizer assumed common
across all colours. Neither the list multiplier nor the number of colours
enters the resulting bound on the total number of pivots. -/
theorem interpolation_price (hs : 1 < s) (hh : 0 < h) (c : I → K)
    (d : ∀ k j, Basis (refAxes c S B Q k j) F (refAxes c S B Q k j → F))
    (z : ∀ k j, refAxes c S B Q k j → ℝ)
    (opt : ∀ k, Optimum s (multiplier α)
      (fun _ : Unit => pack (subfamily T (patch c S B k) Q)) (d k) (z k))
    (price : ∀ k, weighted s α (subfamily T (patch c S B k) Q) ≤ A)
    (p : Interpolation H a B (ownSpace c S B
      (fun k i => levelSpan F (d k (some i)) (z k (some i)) h))) :
    ((∑ i, (flatten p.piv i).card : ℕ) : ℝ) ≤ Fintype.card I * (A / h^(s-1)) := by
  simp only [flatten_size]
  refine (Nat.cast_le.mpr p.size).trans ?_
  rw [Nat.cast_sum]
  have total : (∑ _i : I, A / h^(s-1)) = Fintype.card I * (A / h^(s-1)) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
  refine (sum_le_sum fun i _ => ?_).trans_eq total
  have marg := (opt (c i)).axis_sum hs (some i)
  simp [multiplier] at marg
  exact high_dimension (d (c i) (some i)) (z (c i) (some i))
    (LinearMap.funLeft F F (own c S B i)) hs ((opt (c i)).cover.1 (some i)) hh
    (marg.trans_le ((opt (c i)).energy_eq.symm.trans_le (price (c i))))

variable [Fintype J] [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]

theorem Test.select (ok : Test H G C a b D S Q) (hs : 1 < s) (ha : 0 < α) (hh : 0 < h)
    (c : I → K) (proper : ∀ i j, H.Adj i j → c i ≠ c j)
    (T : (∀ j, Y j) → (∀ i, X i) → F) :
    let B := reference H C a b D S Q
    let A := trialMaximum H G C a b T s α D
    ∃ (d : ∀ k j, Basis (refAxes c S B Q k j) F (refAxes c S B Q k j → F))
      (z : ∀ k j, refAxes c S B Q k j → ℝ)
      (p : Interpolation H a B (ownSpace c S B
        (fun k i => levelSpan F (d k (some i)) (z k (some i)) h))),
      (∀ k, Optimum s (multiplier α)
        (fun _ : Unit => pack (subfamily T (patch c S B k) Q)) (d k) (z k)) ∧
      ((∑ i, (flatten p.piv i).card : ℕ) : ℝ) ≤ Fintype.card I * (A / h^(s-1)) := by
  let B := reference H C a b D S Q
  choose d z opt _ using fun k => exists_optimum hs (fun j => (multiplier_pos ha j).le)
    (fun _ : Unit => pack (subfamily T (patch c S B k) Q))
  obtain ⟨p⟩ := interpolation_exists H a B (ownSpace c S B
    (fun k i => levelSpan F (d k (some i)) (z k (some i)) h))
  exact ⟨d,z,p,opt,interpolation_price hs hh c d z opt
    (fun k => (ok.reference_patch c proper k).upper T) p⟩

#print axioms interpolation_exists
#print axioms interpolation_price
#print axioms Test.select
end SliceCore.TensorTransport.Power.Passive
