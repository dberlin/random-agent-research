module

public import AngularFamilyShort

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short
open Divided Finset

/-- A rectangular support bound with both upper indices exclusive. -/
def Support (n m : ℕ) (p : Tensor) : Prop := ∀ l a j, n ≤ a ∨ m ≤ j → p l a j = 0

variable {p : Tensor} {n m : ℕ}

lemma Support.shifted (h : Support n m p) (d : ℕ) : Support (n+d) m (lag d p) := by
  intro l a j ha
  unfold lag
  split
  · exact h _ _ _ (by omega)
  rfl

lemma Support.plus (h : Support n m p) : Support (n+1) m (Short.plus p) := by
  intro l a j ha
  rw [Short.plus,h l a j (by omega),h.shifted 1 l a j ha,mul_zero,mul_zero,add_zero]

lemma Support.block (h : Support n m p) : Support (n+2) m (Short.block p) := by
  intro l a j ha
  rw [Short.block,h l a j (by omega),h.shifted 2 l a j ha,mul_zero,mul_zero,sub_zero]

lemma Support.up (h : Support n m p) : Support n m (Short.up p) := by
  intro l a j ha
  exact h _ _ _ (by omega : n ≤ a ∨ m ≤ j+1)

lemma tick_support (t : Mid.Powers) : Support 77 101 (ticks t) := by
  intro l a j ha
  unfold ticks padded
  exact ite_eq_right (by omega)

private lemma short_atom (f g : ℕ → ℝ) {d : ℕ} (hd : d ≤ 31) {l a i : ℕ}
    (hi : 32 ≤ a ∨ 177 ≤ i) :
    atom f d (cut g) l a i = 0 ∧ atom f d (Radial.shift 1 (cut g)) l a i = 0 := by
  by_cases ha : a = d
  · simp [atom,Radial.shift,cut,show ¬i < 176 by omega,show ¬i-1 < 176 by omega]
  simp [atom,ha]

theorem supportD : Support 32 177 shortRawD := by
  intro l a i hi
  unfold shortRawD
  rw [(short_atom _ _ (by decide : 0 ≤ 31) hi).1,(short_atom _ _ (by decide : 0 ≤ 31) hi).1,
    sub_zero,zero_add]
  refine sum_eq_zero fun k hk => sum_eq_zero fun j _ => ?_
  have hk' := mem_range.mp hk
  have h₀ := short_atom (d := k-j) (l := l) (hd := by omega) (hi := hi)
  have h₁ := short_atom (d := k-j+1) (l := l) (hd := by omega) (hi := hi)
  simp only [shortCorrection,(h₀ _ _).1,(h₁ _ _).1,(h₀ _ _).2,sub_zero]

theorem supportE : Support 32 177 shortRawE := by
  intro l a i hi
  unfold shortRawE
  refine sum_eq_zero fun k hk => sum_eq_zero fun j _ => ?_
  have hk' := mem_range.mp hk
  have h₀ := short_atom (d := k-j) (l := l) (hd := by omega) (hi := hi)
  have h₁ := short_atom (d := k-j+1) (l := l) (hd := by omega) (hi := hi)
  simp only [shortCorrection,(h₀ _ _).1,(h₁ _ _).1,(h₀ _ _).2,sub_zero,mul_zero,add_zero]

/-- The furthest retained D tick occurs at 76+4, the E tick at 76+2.
After the raw terms end the only surviving rows are shifted ticks. -/
def width (a : ℕ) : ℕ := if a < 34 then 177 else 101

def Inside (p : Tensor) : Prop := ∀ l a j, 81 ≤ a ∨ width a ≤ j → p l a j = 0

theorem insideD (t : Mid.Powers) : Inside (residualD t) := by
  intro l a j h
  unfold width at h
  split at h <;> rw [residualD,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,
    supportD.up.up.plus.plus l a j (by omega),(tick_support t).block.block l a j (by omega),sub_zero]

theorem insideE (t : Mid.Powers) : Inside (residualE t) := by
  intro l a j h
  unfold width at h
  split at h <;> rw [residualE,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,
    supportE.up.plus l a j (by omega),(tick_support t).block l a j (by omega),sub_zero]

/-- The machine comparison walks spatial columns, accumulating the
absolute value over all 54 parameter powers after signed cancellation. -/
theorem mass_eq (h : Inside p) : mass p =
    ∑ a ∈ range 81, ∑ j ∈ range (width a), ∑ l ∈ range 54, |p l a j| := by
  unfold mass
  rw [sum_comm,← sum_subset (range_mono (by decide : 81 ≤ 208)) (by
    intro a _ ha
    exact sum_eq_zero fun l _ => sum_eq_zero fun j _ => by
      rw [h l a j (.inl (le_of_not_gt (mt mem_range.mpr ha))),abs_zero])]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact (sum_subset (range_mono (by unfold width; split <;> decide : width a ≤ 177)) (by
    intro j _ hj
    exact sum_eq_zero fun l _ => by rw [h l a j (.inr (le_of_not_gt (mt mem_range.mpr hj))),abs_zero])).symm

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short
