module

public import AngularRootCheckpoint
public import AngularRootRowChain
public import AngularLatticeProof

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.RowChain
open MiddleTicks ChartGaussian.Moments.Mass.Taylor

/-- The two integer budgets are in trillionths. Only the decoded endpoint,
not the full computed trajectory, is passed to the next independent proof. -/
def checkRange (start count : ℕ) (s t : State) (u v : ℕ) : Bool :=
  let r := run d e start s count
  t.1.contains r.1.1 && t.2.1.contains r.1.2.1 && t.2.2.contains r.1.2.2 &&
    decide (r.2.1 * 10^12 ≤ u * JetBall.scale ∧ r.2.2 * 10^12 ≤ v * JetBall.scale)

structure Budget (n : ℕ) (s : State) (u v : ℕ) : Prop where
  valid : Correct n s
  first : costU d n ≤ (u:ℝ)/10^12
  second : costV e n ≤ (v:ℝ)/10^12

theorem begin_chain : Budget 0 initial 0 0 :=
  ⟨initial_correct,by simp [costU,cost],by simp [costV,cost]⟩

private theorem cost_le {a b : ℕ} (h : a * 10^12 ≤ b * JetBall.scale) :
    (a:ℝ)/JetBall.scale ≤ (b:ℝ)/10^12 := by
  rw [div_le_div_iff₀ JetBall.pos (by norm_num)]
  exact_mod_cast h

variable {start count i u v j : ℕ} {s t : State}

theorem Budget.extend (h : Budget start s i j) (hc : 0 < count)
    (ht : checkRange start count s t u v = true) : Budget (start+count) t (i+u) (j+v) := by
  simp only [checkRange,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,hu,hv⟩ := ht
  obtain ⟨hr,hd,he⟩ := run_correct h.valid d e count
  constructor
  · cases count with
    | zero => omega
    | succ k =>
      rw [Nat.add_succ] at hr ⊢
      rw [correct_succ] at hr ⊢
      exact ⟨Stream.contains_has h₁ hr.1,Stream.contains_has h₂ hr.2.1,
        Stream.contains_has h₃ hr.2.2⟩
  · rw [Nat.cast_add,add_div]
    exact hd.trans (add_le_add h.first (cost_le hu))
  · rw [Nat.cast_add,add_div]
    exact he.trans (add_le_add h.second (cost_le hv))

def lastSmall (s : State) := s.1.small && s.2.1.small && s.2.2.small

theorem Budget.finish (h : Budget 145 s u v) (hu : u ≤ 800000) (hv : v ≤ 800000)
    (hs : lastSmall s = true) : tables.Fits := by
  have hr := h.valid
  rw [correct_succ] at hr
  simp only [lastSmall,Bool.and_eq_true] at hs
  have cap {w : ℕ} (hw : w ≤ 800000) : (w:ℝ)/10^12 ≤ 8e-7 := by
    have h' : (w:ℝ) ≤ 800000 := by exact_mod_cast hw
    linarith
  exact fits (h.first.trans (cap hu)) (h.second.trans (cap hv))
    (Stream.small_le hr.1 hs.1.1) (Stream.small_le hr.2.1 hs.1.2) (Stream.small_le hr.2.2 hs.2)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.RowChain
