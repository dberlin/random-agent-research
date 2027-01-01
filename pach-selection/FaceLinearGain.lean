module

public import FaceLinearPayment

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights.Clipped
open Finset Real GramLift GramLift.Rounding
variable {n q : ℕ} {F : FacetWeights n} {C : Clipped F q}
local notation "ι" => Fin (n+2)

theorem rounded_gain (hq : 4 ≤ q) (hqn : q ≤ n) (hδ : fraction n q ≤ 0.0004)
    (hn : ∀ i j, 0 ≤ F.signedEntry i j) (hX : F.LightMass q)
    (hw : ∃ i, 0.001 < (q:ℝ)*F.w i) {L : Finset ι} (hl : L ⊆ C.light) (hc : L.card = C.count)
    (hm : ∀ z, C.binary z → C.score z ≤ C.score (bits L))
    (hs : ∀ i ∈ C.heavy ∪ L, F.sizeOn (C.heavy ∪ L) i ≤ 1) :
    let I := C.heavy ∪ L
    let B := F.high I L
    let g := C.saving (bits L)-(q:ℝ)*(q-1)*s n
    0 < g ∧ F.penalty I < g+0.0000002*F.highMass I B := by
  let I := C.heavy ∪ L
  let B := F.high I L
  have hv := C.max_variation (b := 0.0000000001) (by omega) hqn (by norm_num)
    (fun K hk _ => hX K hk) (C.binary_bits hl hc) hm
  have hb := C.base_gain hqn (hδ.trans (by norm_num))
  have hp := C.cost_floor hδ hw
  have hm₀ := F.high_mass_nn hn I B
  have hm₁ := F.charge_high (by omega : 2 ≤ q) hX hn I B
  have hm₂ := charge_omitted (by omega : 2 ≤ q) hX hn hl hδ
  have hm₃ := charge_heavy (C := C) (I := I) subset_union_left hs
  have hk := low_squares hq hqn hn hX hl hc hm
  have hr : C.retained L ⊆ I := ((C.retained_sub L).trans sdiff_subset).trans subset_union_right
  have hh := F.strip_penalty hr
  have hpart := C.charge_partition hl
  dsimp only at hpart hm₂ ⊢
  rw [C.saving_identity]
  have hcost : (C.heavy.card:ℝ)+C.spread = C.cost := rfl
  have hpos : 0 < C.base+C.variation (bits L)-(q:ℝ)*(q-1)*s n := by
    linarith only [hp,hb,hv]
  refine ⟨hpos,?_⟩
  unfold B I at *
  rcases le_total 0 (C.variation (bits L)) with h|h
  · rw [max_eq_left h] at hk
    linarith only [h,hcost,C.spread_nonneg,Nat.cast_nonneg (α := ℝ) C.heavy.card,
      hp,hb,hm₀,hm₁,hm₂,hm₃,hk,hh,hpart]
  rw [max_eq_right h] at hk
  linarith only [hv,hcost,C.spread_nonneg,Nat.cast_nonneg (α := ℝ) C.heavy.card,
    hp,hb,hm₀,hm₁,hm₂,hm₃,hk,hh,hpart]

end PachSelection.FacetWeights.Clipped
