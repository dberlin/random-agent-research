module

public import SaturationUpper
public import SaturationTail

@[expose] public section
noncomputable section
namespace Multi.OrderedFamily.Saturation
open Finset Classical Filter Lookup OrderReversal

def extract {D H : Type} {m : ℕ} (tag : Fin m ↪ Finset H)
    (t : Table (D ⊕ H)) (i : Fin m) : Table D :=
  fun b R => t b (R.image Sum.inl ∪ (tag i).image Sum.inr)

def sections (B : ℕ) (t : Table (ScalarBits B)) (i : Fin (columns B)) : Table (CodeBit (vertices B)) :=
  extract (binaryTag (columns B)) t i

theorem sections_selector (B : ℕ) (v : Naming B) (x : Instance B) :
    sections B (selector B v x) = orderedColumns v x := by
  funext i b R
  exact propext (section_at (binaryTag (columns B)) (orderedColumns v x) i b R)

/-- Both bounds concern the *same* shortest-address encoding. The upper
    price holds at every instance; only the lower bound admits exceptions. -/
theorem sharp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ B in atTop,
    (price (columns B) (vertices B):ℝ) ≤ (2+ε)*columns B ∧
    ∀ v : Naming B,
      (∀ x : Instance B, sections B (selector B v x) = orderedColumns v x ∧
        Fits {selector B v x} (price (columns B) (vertices B))) ∧
      #{x : Instance B | Fits {selector B v x} (threshold B)} * 2^(columns B) ≤
        Fintype.card (Instance B) := by
  filter_upwards [shortest_selector hε,lossless_tail] with B upper lower
  refine ⟨upper.2.1,fun v => ⟨fun x => ⟨sections_selector B v x,((upper.2.2.2 v).2 x).1⟩,?_⟩⟩
  exact lower v (address (binaryTag (columns B))) (sections B) upper.1 (sections_selector B v)

end Multi.OrderedFamily.Saturation
