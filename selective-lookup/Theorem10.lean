module

public import Thm10_Bridge
public import Thm10_One
public import Thm10_Probes
public import Thm10_Scaling

/-! Exact prices and their quantitative consequences in the same interactive
model as Theorem 9. The general affine-cover formula only requires two distinct
characters. The single-forward-bit criterion uses the stated four-word regime. -/

@[expose] public section
namespace SelectiveLookup.ReadPrice
open Feedback Real
noncomputable section

/-- All three no-probe conclusions and the private-probe comparison. -/
theorem theorem10 (b B : ℕ) (hb : 0 < b) (hB : 0 < B) :
    let S := Set.range (oddVec : Tuple b B → Vec (Word b))
    exactFwd b B 0 0 = Nat.clog 2 S.ncard ∧
    (∀ q, 1 ≤ q → exactFwd b B 0 q = 1 + Nat.clog 2 (affineCover S q)) ∧
    exactFwd b B 0 1 = exactFwd b B 0 0 ∧
    (4 ≤ 2 ^ b → ∀ q, exactFwd b B 0 q = 1 ↔ 2 ^ b - 1 ≤ q) ∧
    exactFwd b B (B * b - (B + 1) / 2) 0 ≤ 1 := by
  let _ : NeZero B := ⟨hB.ne'⟩
  have hm : Fintype.card (Word b) = 2 ^ b := by simp [Word]
  let _ : Nontrivial (Word b) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [hm]
    exact one_lt_pow₀ (by decide : (1 : ℕ) < 2) hb.ne')
  obtain ⟨a,c,hac⟩ := exists_pair_ne (Word b)
  obtain ⟨x,y,hxy⟩ := oddVec_ne (I := Fin B) hac
  dsimp only
  refine ⟨?_,?_,?_,?_,LastBit.one_bit b B hb⟩
  · rw [exactFwd_zero_probes, exactForward_zero]
  · intro q hq
    rw [exactFwd_zero_probes]
    exact exactForward_eq oddVec hxy hq
  · rw [exactFwd_zero_probes, exactFwd_zero_probes]
    unfold exactForward
    congr 1
    ext r
    exact feasible_one_iff_zero oddVec hxy r
  · intro h q
    rw [exactFwd_zero_probes, ← hm]
    exact theorem10_single_forward (Fin B) (by rwa [hm]) q

/-- The counting error in the lower scaling regime, with its dependence on
`c` made explicit, for every legal positive feedback budget. -/
theorem theorem10_counting {b B q : ℕ} (hb : 0 < b) (hB : 0 < B)
    (hq : 1 ≤ q) (hqM : q < 2 ^ b) (hsize : 2 * B ≤ 2 ^ b)
    {c : ℝ} (hc : 0 < c) (hs : c * 2 ^ b / b ≤ (B : ℝ)) :
    let L := logb 2 (countRatio (2 ^ b) (q + 1) B)
    let R := (exactFwd b B 0 q : ℝ) - 1
    L ≤ R ∧ R ≤ L + 1 + logb 2 (2 + 2 / c) + 4 * logb 2 (B + 1 : ℝ) := by
  let _ : NeZero B := ⟨hB.ne'⟩
  have hm : Fintype.card (Word b) = 2 ^ b := by simp [Word]
  dsimp only
  rw [exactFwd_zero_probes]
  simpa only [hm, Fintype.card_fin] using counting_scaled (Word b) (Fin B) hb hm hq
    (by rwa [hm]) (by rwa [hm, Fintype.card_fin]) hc (by rwa [Fintype.card_fin])

/-- The counting logarithm stays bounded while the exact price grows like
`log B`, even when the feedback budget is required to be strictly below `M`. -/
theorem theorem10_gap {b B : ℕ} (hb : 0 < b) (hB : 0 < B)
    {C : ℝ} (hwidth : 4 * C ≤ b) (hs : (B : ℝ) ≤ C * 2 ^ b / b) :
    let q := 2 ^ b - 1 - Nat.log 2 B
    1 ≤ q ∧ q < 2 ^ b ∧ exactFwd b B 0 q = 1 + Nat.log 2 B ∧
      logb 2 (countRatio (2 ^ b) (q + 1) B) ≤ 2 * C / log 2 := by
  let _ : NeZero B := ⟨hB.ne'⟩
  have hm : Fintype.card (Word b) = 2 ^ b := by simp [Word]
  dsimp only
  rw [exactFwd_zero_probes]
  simpa only [hm, Fintype.card_fin] using gap_scaled (Word b) (Fin B) hb hm hwidth
    (by rwa [Fintype.card_fin])

end
end SelectiveLookup.ReadPrice

#print axioms SelectiveLookup.ReadPrice.theorem10
#print axioms SelectiveLookup.ReadPrice.theorem10_counting
#print axioms SelectiveLookup.ReadPrice.theorem10_gap
