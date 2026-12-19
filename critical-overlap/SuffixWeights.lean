module
public import SourceStage
public import StripScale

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Real Finset
open scoped Classical
variable (s : CriticalSource)

theorem suffix_weight (n : ℕ) (h : ℝ) (g : ℝ → ℝ) :
    let l := logLength n
    let k := (windowTime n).val
    let b := restTime n
    let B := l^2 + k * |log (1-s.a)|
    (∑ m, s.mask n m * s.peakChance n h m * g (s.height (windowTime n) (l^2) (windowShift n) l m)) =
      s.walk.avg b (fun y => g (s.stageHeight b B (windowShift n) l y) *
        s.walk.run k (Walk.hit (s.walk.wall b y)) h) := by
  have he := s.stage_integral (windowTime n) (logLength n ^ 2) (windowShift n) (logLength n)
    h (fun _ => h) g
  simp only [sub_self, add_zero] at he
  dsimp only [restTime]
  rw [← he, average]
  refine sum_congr rfl fun m _ => ?_
  have ht : s.twoStage (windowTime n) m h h = fun x => peak (s.law n) m x ≤ h := by
    funext x; apply propext
    constructor
    · intro hx
      unfold peak
      rcases le_total (tau (s.law n) m x) (windowTime n) with ht|ht
      · exact hx.1 _ ht
      · exact hx.2 _ ht
    · intro hx
      exact ⟨fun t _ => (score_le_peak _ _ _ t).trans hx,
        fun t _ => (score_le_peak _ _ _ t).trans hx⟩
  rw [ht, peakChance, mul_assoc, mul_comm (prob _ _)]

theorem suffix_total (n : ℕ) (h : ℝ) :
    s.walk.survive n h = s.walk.avg (restTime n) (fun y =>
      s.walk.run (windowTime n).val (Walk.hit (s.walk.wall _ y)) h) := by
  rw [← s.peak_survival n h]
  simpa only [average, peakChance, mul_one, one_mul] using s.suffix_weight n h (fun _ => 1)

end
end CriticalOverlap.CriticalSource
