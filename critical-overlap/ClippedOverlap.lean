module
public import Clipping
public import TwoStage

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Real Finset
open scoped Classical

variable (s : CriticalSource) {n : ℕ} (k : Time n)

/-- The height is chosen using the probabilities on the fresh suffix, not the
conditional probability of the full event. It depends on no prefix mask bit. -/
def freshChance (A : ℝ) := s.suffixChance k (A + k.val * |log (1-s.a)|)

def height (A d l : ℝ) (m : Mask n) := clippedHeight (s.freshChance k A m) d l

def peakChance (n : ℕ) (A : ℝ) (m : Mask n) :=
  prob (s.law n) (fun x => peak (s.law n) m x ≤ A)

private lemma prob_nn (E : Bits n → Prop) : 0 ≤ prob (s.law n) E :=
  sum_nonneg fun x _ => by split <;> [exact (mass_pos _ _).le; exact le_rfl]

lemma freshChance_mean (A : ℝ) :
    survivalMass (s.mask n) (s.freshChance k A) =
      s.walk.survive (n-k.val) (A + k.val * |log (1-s.a)|) := by
  obtain ⟨a,ha⟩ := k
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ ha)
  subst n
  dsimp only
  rw [Nat.add_sub_cancel_left]
  exact s.average_suffixChance a b _

/-- Both heights recover the conditional information of the original mask
up to a finite error expressed solely in ordinary survival probabilities. -/
theorem height_error (ha : 1/2 ≤ s.a) {A : ℝ} (hp : 0 < s.walk.survive n A) (d l : ℝ) :
    (∑ m, tiltedMask (s.mask n) (s.peakChance n A) m *
      |-log (s.peakChance n A m) - s.height k A d l m|) ≤
      log (s.walk.survive (n-k.val) (A + k.val * |log (1-s.a)|) / s.walk.survive n A) +
        |d| + exp (-l) / s.walk.survive n A := by
  have hq : survivalMass (s.mask n) (s.peakChance n A) = s.walk.survive n A :=
    s.peak_survival n A
  have hv : ∀ m, s.peakChance n A m ≤ s.freshChance k A m :=
    fun m => s.peak_prob_le_suffixChance k ha m A
  rw [← hq, ← s.freshChance_mean k A]
  exact clippedHeight_mean_abs (s.mask_nonneg n) (s.mask_sum n) (fun _ => s.prob_nn _)
    (fun _ => prob_le_one _ _) hv (hq.symm ▸ hp) d l

/-- Concrete barriers for the two optima. The cost of the lower construction
and the tail of the upper bound are independent of the realized mask. -/
theorem clipped_overlap (ha : 1/2 ≤ s.a) {A d l : ℝ} (hl : 0 ≤ l) (hc : -3*l ≤ A) :
    average (s.mask n) (fun m => prob (s.law n) (fun x =>
      0 < s.height k A (-d) l m ∧ s.twoStage k m (s.height k A (-d) l m) (-3*l) x)) *
        (1 - (k.val * exp (-d) + (n+1:ℝ) * exp (-3*l))) ≤ bestOverlap (s.law n) (s.mask n) ∧
    bestOverlap (s.law n) (s.mask n) ≤
      average (s.mask n) (fun m => prob (s.law n) (s.twoStage k m (s.height k A d l m) l)) +
        (exp (-d) * s.walk.survive (n-k.val) (A + k.val * |log (1-s.a)|) + exp (-l)) := by
  have hv : ∀ m, 0 ≤ s.freshChance k A m := fun _ => s.prob_nn _
  constructor
  · exact s.twoStage_lower k ha hc (s.height k A (-d) l) (fun m => clippedHeight_load (hv m))
  · apply (s.twoStage_upper k l (s.height k A d l) (fun _ => (clippedHeight_mem _ _ hl).2)).trans
    rw [← s.freshChance_mean k A]
    simp only [average, mul_add, sum_add_distrib]
    exact add_le_add le_rfl (clippedHeight_exp_mean (s.mask_nonneg n) (s.mask_sum n) hv d l)

end
end CriticalOverlap.CriticalSource
