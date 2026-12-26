module

public import PrimeLookup

@[expose] public section

namespace PrimeLookup

open Filter
open scoped BigOperators

/-- Once the additive description cost is small compared with the table,
undo the square root and the moment power in the finite bound. -/
private theorem invertWireBound {r B t : ℕ} {A C z M W : ℝ}
    (hr : 1 ≤ r) (hB : 2 * t ≤ B) (hA : 0 ≤ A) (hC : 0 < C)
    (hz : 0 < z) (hM : 0 < M) (hW : 0 ≤ W) (hlarge : 4 * A / z ^ 2 ≤ M)
    (h : z ≤ Real.sqrt (2 * (A + C * ((r : ℝ) * W / (↑(B - t + 1) : ℝ)) ^ r) / M)) :
    (z ^ 2 / (4 * C)) ^ (1 / (r : ℝ)) / (2 * r) * B * M ^ (1 / (r : ℝ)) ≤ W := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  let D : ℝ := ↑(B - t + 1)
  have hD : 0 < D := by unfold D; positivity
  have hhalf : (B : ℝ) ≤ 2 * D := by
    unfold D
    exact_mod_cast (show B ≤ 2 * (B - t + 1) by omega)
  let x := (r : ℝ) * W / D
  have hx : 0 ≤ x := by unfold x; positivity
  have hs : z ^ 2 * M ≤ 2 * (A + C * x ^ r) :=
    (le_div_iff₀ hM).mp ((Real.le_sqrt hz.le (by positivity : 0 ≤ 2 * (A + C * x ^ r) / M)).mp h)
  have hpow : z ^ 2 / (4 * C) * M ≤ x ^ r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hs, (div_le_iff₀ (by positivity : 0 < z ^ 2)).mp hlarge]
  have hroot := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1 / (r : ℝ))
  rw [Real.mul_rpow (by positivity) hM.le, one_div, Real.pow_rpow_inv_natCast hx (by omega)] at hroot
  have hmul := (le_div_iff₀ hD).mp hroot
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_div]
  linarith only [hmul, mul_le_mul_of_nonneg_left hhalf
    (by positivity : 0 ≤ (z ^ 2 / (4 * C)) ^ (r : ℝ)⁻¹ * M ^ (r : ℝ)⁻¹)]

/-- Fixed uniform advantage above half the absolute residue bias forces
Ω(B M^(1/r)) outgoing bottom wires. All constants precede the choice of
address length, number of addresses, and physical circuit. -/
theorem physicalWireLowerBound {p e q r : ℕ} {es : List ℕ+} [NeZero p]
    (hp : p.Prime) (hq : 4 ≤ q) (hr : 1 ≤ r) (hd : lookupDegree p es (e - 1) ≤ r)
    (target : ZMod p → ℝ) (htarget : ∀ z, |target z| = 1) {δ : ℝ}
    (hδ : |𝔼 x, target x| / 2 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ b₀ t : ℕ, 1 ≤ t ∧ ∀ (b : ℕ), b₀ ≤ b →
      ∀ {I G ι : Type} {J : G → Type} [Fintype I] [DecidableEq I] [Fintype G]
        [∀ g, Fintype (J g)], 2 * t ≤ Fintype.card I →
      ∀ (W : (Σ g, J g) → BottomWire I b) (F : ∀ g, (J g → Bool) → Bool),
        (∀ g, LowerSignal q (F g)) → ∀ (test : ZMod (p ^ e) → ℝ), (∀ z, |test z| = 1) →
      ∀ (wt : ι → ℤ) (S : Finset ι) (offset : ℤ) (f : ι → (G → Bool) → Bool),
        (∀ j ∈ S, UpperSignal p G es (f j)) →
        (𝔼 w : ((Fin b → Bool) → Bool) × (I → Fin b → Bool),
          if target (∑ i, if w.1 (w.2 i) then (1 : ZMod p) else 0) =
            physicalOutput W F test wt S offset f w.1 w.2 then (0 : ℝ) else 1) ≤ 1/2 - δ →
        c * Fintype.card I * ((2 : ℝ) ^ b) ^ (1 / (r : ℝ)) ≤ Fintype.card (Σ g, J g) := by
  let gap := δ - |𝔼 x, target x| / 2
  have hgap : 0 < gap := sub_pos.mpr hδ
  obtain ⟨t, ht, hdecay⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((lookupDecay_tendsto p).eventually (gt_mem_nhds (half_pos hgap)))).exists
  have hcap : 0 < lookupGradientCap p := by
    have := hp.pos
    unfold lookupGradientCap
    positivity
  let z := gap / lookupGradientCap p
  have hz : 0 < z := div_pos hgap hcap
  let A := Real.log 2 + e * Real.log p
  let C := Real.log (↑(2 * q) : ℝ) + e * Real.log p
  have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) e) (Real.log_natCast_nonneg p)
  have hA : 0 ≤ A := add_nonneg (Real.log_pos (by norm_num)).le he
  have hC : 0 < C := add_pos_of_pos_of_nonneg (Real.log_pos (by
    exact_mod_cast (show 1 < 2 * q by omega))) he
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop (4 * A / z ^ 2)))
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨(z ^ 2 / (4 * C)) ^ (1 / (r : ℝ)) / (2 * r), by positivity, b₀, t, ht, ?_⟩
  intro b hb I G ι J _ _ _ _ hB W F hF test htest wt S offset f hf herr
  have h := physicalWireBound hp hq hr hd (show t ≤ Fintype.card I by omega)
    W F hF test htest wt S offset f hf target htarget herr
  apply invertWireBound hr hB hA hC hz (by positivity) (Nat.cast_nonneg _) (hb₀ b hb)
  rw [show z = gap / lookupGradientCap p from rfl, div_le_iff₀ hcap, mul_comm _ (lookupGradientCap p)]
  rw [← add_assoc (Real.log 2) (e * Real.log p)] at h
  change lookupDecay p t < gap / 2 at hdecay
  unfold A C gap at *
  linarith only [h, hdecay]

end PrimeLookup
