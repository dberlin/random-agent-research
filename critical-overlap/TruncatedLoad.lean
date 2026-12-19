module
public import Average

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real
open scoped Classical
variable {n : ℕ} (p : Source n) (m : Mask n)

def lowLoad (x : Bits n) (t : Time n) :=
  factor m t * ∑ y, if stamp t y = stamp t x ∧ peak p m y ≤ peak p m x then mass p y else 0

def belowProb (t : Time n) (h : ℝ) :=
  prob p (fun y => ∀ j ≥ t, score p m y j - score p m y t ≤ h)

lemma belowProb_le_one (t : Time n) (h : ℝ) : belowProb p m t h ≤ 1 :=
  prob_le_one p _

lemma lowLoad_pos (x : Bits n) (t : Time n) : 0 < lowLoad p m x t := by
  unfold lowLoad
  refine mul_pos (by unfold factor; positivity) (sum_pos' ?_ ⟨x, mem_univ x, ?_⟩)
  · intro y _
    split <;> [exact (mass_pos p y).le; exact le_rfl]
  · simpa using mass_pos p x

/-- The score increment only uses coordinates in the interval `[t,j)`. -/
lemma score_increment_agrees {t j : Time n} (htj : t ≤ j) {x y : Bits n}
    (h : ∀ i : Fin n, ¬i.val < t.val → x i = y i) :
    score p m x j - score p m x t = score p m y j - score p m y t := by
  have hs (z : Bits n) (s : Time n) :
      log (prefixMass p z s) =
      ∑ i : Fin n, if i.val < s.val then log (p.w i (z i)) else 0 := by
    rw [prefixMass, log_prod (fun i _ => (p.pos i (z i)).ne'), sum_filter]
  simp only [score, hs, add_sub_add_comm, ← sum_sub_distrib]
  refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
  by_cases hi : i.val < t.val
  · have hij : i.val < j.val := lt_of_lt_of_le hi htj
    simp only [hi, hij, ite_true, sub_self]
  · rw [h i hi]

theorem lowLoad_le (x : Bits n) (t : Time n) :
    lowLoad p m x t ≤ exp (score p m x t) * belowProb p m t (peak p m x - score p m x t) := by
  rw [lowLoad, ← load_exp, load, mul_assoc, cell_eq_prob, belowProb]
  apply mul_le_mul_of_nonneg_left _ (by unfold factor; positivity)
  rw [← prefix_suffix_independent p t]
  · unfold prob
    refine sum_le_sum fun y _ => ?_
    by_cases hy : stamp t y = stamp t x ∧ peak p m y ≤ peak p m x
    · have hp : prefixMass p y t = prefixMass p x t := by
        refine prod_congr rfl fun i hi => ?_
        rw [(stamp_eq t y x).mp hy.1 i (mem_filter.mp hi).2]
      have he : score p m y t = score p m x t := by rw [score, score, hp]
      have hb : ∀ j ≥ t, score p m y j - score p m y t ≤ peak p m x - score p m x t :=
        fun j _ => sub_le_sub ((score_le_peak p m y j).trans hy.2) he.ge
      rw [ite_eq_left hy, ite_eq_left ⟨hy.1, hb⟩]
    · rw [ite_eq_right hy]
      split <;> [exact (mass_pos p y).le; exact le_rfl]
  · intro y z hyz
    rw [(stamp_eq t y z).mpr hyz]
  · intro y z hyz
    exact forall_congr' fun j => forall_congr' fun hj => by
      rw [score_increment_agrees p m hj hyz]

end
end CriticalOverlap
