module

public import PromisePriceDensity

@[expose] public section
noncomputable section
namespace PartialComposition.PriceDensity
open Finset BinExtraction Weighted ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {f : Promise (Cube I)} {D : ℕ}

/-- The union of all expensive bins is a *single* stage, so there is no
condition on the largest inner price, including for partial outer domains. -/
lemma stage_number (D : ℕ) (w : I → ℕ) : (stages D w).card ≤ topBin D := by
  have sub : stages D w ⊆ Icc 1 (topBin D) := fun _ hi => mem_Icc.mpr ⟨stage_pos hi,stage_limit hi⟩
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card sub

lemma reverse_log (both : ∀ i, Unbounded.Nonconstant (g i)) {p : Blocks J → ℝ}
    (a : Approx (blocks J) (composition f g) D p (1/3)) :
    price (actual g) f ≤ 3*charge * (Nat.log 2 D+2) * D := by
  refine (extracted both a).trans ?_
  calc
    _ ≤ 3*(topBin D+1)*(D*charge) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (stage_number D (actual g))))
    _ = _ := by unfold topBin; ring

def reverseEnvelope (w : I → ℕ) (D : ℕ) :=
  min ((multiplier * (occupied w).card * D)^3)
    (min ((3*charge * (Nat.log 2 D+2) * D)^3) (densityConstant * D^2 * ∑ i, w i))

lemma envelope_mono (w : I → ℕ) : Monotone (reverseEnvelope w) := by
  intro a b le
  have log := Nat.log_mono_right (b:=2) le
  unfold reverseEnvelope
  gcongr

/-- Simultaneous comparison, cubed to use exact natural-number inequalities.
No nontriviality assumption on the outer function or degree. -/
theorem reverse_all (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (both : ∀ i, Unbounded.Nonconstant (g i)) :
    (price (actual g) f)^3 ≤ reverseEnvelope (actual g) (degree (blocks J) (composition f g)) := by
  obtain ⟨p,h⟩ := optimal (blocks J) (composition f g)
  exact le_min (Nat.pow_le_pow_left (reverse_weighted f g both) _)
    (le_min (Nat.pow_le_pow_left (reverse_log both h) _) (reverse_density f g both))

theorem reverse_all_wildcard (f : Promise (Cube I)) (g : ∀ i, Promise (Cube (J i)))
    (both : ∀ i, Unbounded.Nonconstant (g i)) :
    (price (actual g) f)^3 ≤ reverseEnvelope (actual g) (degree (blocks J) (wildcard f g)) :=
  (reverse_all f g both).trans (envelope_mono _ (degree_mono _ (composition_le_wildcard f g)))

end PartialComposition.PriceDensity
