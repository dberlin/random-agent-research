module

public import FormulaComposition.EntropyPigeon
public import FormulaComposition.EntropyGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real Filter FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω β : Type}

/-- A per-table bit entropy cap for the uniform law on `s`.
`H` uses natural logs and is weighted by `s.card`. -/
def bit_cap (u : ℕ) (s : Finset Ω) (F : Ω → β) (ζ : ℝ) :=
  H s F ≤ (1+ζ) * (s.card * info u)

theorem bit_cap.small {u : ℕ} {s : Finset Ω} {F : Ω → β} {ζ : ℝ} (h : bit_cap u s F ζ)
    (hz : ζ ≤ 4/10^10) : Small s (Bits u) F := by
  unfold bit_cap at h
  rw [bits_volume] at h
  have hv := volume_nn s (Bits u)
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  unfold Small
  linarith [mul_le_mul_of_nonneg_right hz (mul_nonneg hv ht.le),mul_le_mul_of_nonneg_right log_two_lt_d9.le hv]

/-- This oriented refinement of the Case B bucket depends only on the
individual sample and the selected covers, not on its probability.
`color_branch` charges exactly the loss for selecting such a bucket. -/
def BucketB {u : ℕ} (s : Finset Ω) (X Y : Ω → Row (Bits u)) (C : Ω → Mask (Bits u))
    (A B : Ω → Data (Bits u)) :=
  ∃ U W, Band s X Y C A B U W ∧
    Band s Y X (fun t => flip (C t)) (fun t => flip (A t)) (fun t => flip (B t)) W U

/-- Lemma 9.2 with a specified Case B partition. The constants include
both manuscript regimes; neither balance of the inputs nor zero error is
needed. Either fixed output sign is allowed. `K*(u+1)` is the additive
logarithmic pigeonhole loss in bits. -/
theorem lemma92 {c₀ ζ : ℝ} (h0 : c₀ ≤ 1/10^12) (hz : ζ ≤ 4/10^10) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ u : ℕ in atTop, ∀ (s : Finset (Tables 2 (Bits u))) (v : Bool)
      (C : Tables 2 (Bits u) → Mask (Bits u)) (A B : Tables 2 (Bits u) → Data (Bits u)),
      (2:ℝ)^((2-c₀)*(2:ℝ)^u-K*(u+1:ℝ)) ≤ (s.card:ℝ) →
      BucketB s (fun R => parityRow v (R 0)) (fun R => R 1) C A B →
      bit_cap u s C ζ → bit_cap u s A ζ → bit_cap u s B ζ → False := by
  filter_upwards [large_eventually,linear_info (2*K*log 2) (by norm_num : (0:ℝ) < 1/10^12),
    eventually_cast 1] with u hl hm h1
  intro s v C A B h ⟨U,W,hb,hb'⟩ hc ha hd
  rw [rpow_def_of_pos (by norm_num)] at h
  have hs := (exp_pos _).trans_le h
  rw [← le_log_iff_exp_le hs] at h
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have he := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK hp.le)
  have hn := mul_le_mul_of_nonneg_right h0 (info_pos u).le
  have hi := info_pos u
  refine balanced_triple hb hb' hl (rich_of_count (card_pos.mp (Nat.cast_pos.mp hs)) (rows_inj v) ?_)
    (hc.small hz) (ha.small hz) (hd.small hz)
  unfold info at *; linarith

end
end FormulaComposition.Entropy

#check FormulaComposition.Entropy.lemma92
#print axioms FormulaComposition.Entropy.lemma92
