module

public import LogSample
public import PachExactSelection

@[expose] public section
noncomputable section
namespace PachSelection.LogLift
open Finset
variable {k : ℕ}

lemma finite_upper (hk : 0 < k) {b : ℝ} (hb : Guarantees k b) : b ≤ regularSolidAngle k := by
  by_contra! lt
  let ε := (b-regularSolidAngle k)/2
  have he : 0 < ε := half_pos (sub_pos.mpr lt)
  obtain ⟨X,hX,_,hs⟩ := sample hk he
  obtain ⟨Y,p,hY,hp⟩ := hb X.card (card_pos.mpr hX) (fun _ => X) (fun _ => rfl)
  obtain ⟨i,hi⟩ := hs Y p (fun j => (hY j).1) hp
  have pos : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hX)
  have h := (mul_le_mul_iff_left₀ pos).mp ((hY i).2.trans hi)
  unfold ε at h
  linarith only [lt,h]

/-- Theorem 1, explicit two-sided headline. Both the mixed-discriminant
    estimate and the displaced-corner comparison are internal. -/
theorem theorem1_bounds (hk : 0 < k) :
    max (alphaStar k) (alphaPlus k) ≤ selectionConstant k ∧ selectionConstant k ≤ regularSolidAngle k :=
  ⟨(ExactFloor.lower hk).2.2.2,selectionConstant_le (regularSolidAngle_pos hk).le
    (fun _ _ h => finite_upper hk h)⟩

end PachSelection.LogLift
