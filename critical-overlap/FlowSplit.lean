module
public import RadialWindow

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

private lemma runningMax_bound {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {z : Ω}
    (hc : Continuous (X · z)) (u : ℝ≥0) (h : ℝ) :
    processRunningMax X u z ≤ h ↔ ∀ t : ℝ≥0, t ≤ u → X t z ≤ h := by
  rw [processRunningMax_le_iff hc]
  exact ⟨fun H t ht => H t ⟨bot_le, ht⟩, fun H t ht => H t ht.2⟩

private lemma pathEvent_add (a b : ℝ) (u v : ℝ≥0) (h : ℝ) (z : WienerSample × WienerSample) :
    z ∈ pathEvent a b (u + v) h ↔ z ∈ pathEvent a b u h ∧
      ∀ t : ℝ≥0, t ≤ v → blend a b (u + t) z ≤ h := by
  simp only [pathEvent, Set.mem_ofPred_eq, runningMax_bound (continuous_blend a b z)]
  constructor
  · exact fun H => ⟨fun t ht => H t (ht.trans le_self_add),
      fun t ht => H _ (add_le_add_right ht u)⟩
  · rintro ⟨H, K⟩ t ht
    rcases le_total t u with he | he
    · exact H t he
    · simpa only [add_tsub_cancel_of_le he] using K (t - u) (tsub_le_iff_left.mpr ht)

private lemma rescale_time (P : ℝ≥0 → Prop) {s : ℝ≥0} (hs : 0 < s) (d : ℝ≥0) :
    (∀ t : ℝ≥0, t ≤ s * d → P t) ↔ ∀ t : ℝ≥0, t ≤ d → P (s * t) := by
  refine ⟨fun H t ht => H _ (mul_le_mul_of_nonneg_left ht hs.le), fun H t ht => ?_⟩
  have ht' : t / s ≤ d := (div_le_iff₀ hs).mpr (by rwa [mul_comm d s])
  simpa only [mul_div_cancel₀ _ hs.ne'] using H (t / s) ht'

theorem early_event (a b : ℝ) (s : ℝ≥0) (hs : 0 < s) (h : ℝ) (z : WienerSample × WienerSample) :
    z ∈ pathEvent a b s h ↔ (∀ t : ℝ≥0, t ≤ 1 → blend a b (s*t) z / √(s:ℝ) ≤ h / √(s:ℝ)) := by
  have hp : 0 < √(s:ℝ) := Real.sqrt_pos.mpr hs
  rw [pathEvent, Set.mem_ofPred_eq, runningMax_bound (continuous_blend a b z)]
  simpa only [mul_one, div_le_div_iff_of_pos_right hp] using
    rescale_time (fun t => blend a b t z ≤ h) hs 1

theorem split_event (a b : ℝ) (s d R : ℝ≥0) (hs : 0 < s) (h : ℝ) (z : WienerSample × WienerSample) :
    let x := (h - blend a b s z) / √(s:ℝ)
    let y := Prod.map (draw s d) (draw s d) z
    let r := s + s*d
    let late := fun t => blend a b (r+t) z - blend a b r z
    z ∈ pathEvent a b (r+R) h ↔ z ∈ pathEvent a b s h ∧ (x,y) ∈ clear a b d ∧
      (∀ t : ℝ≥0, t ≤ R → late t ≤ √(s:ℝ) * gap a b d (x,y)) := by
  intro x y r late
  have hp : 0 < √(s:ℝ) := Real.sqrt_pos.mpr hs
  have hdraw (t : ℝ≥0) (ht : t ≤ d) : combine a b y t =
      (blend a b (s + s*t) z - blend a b s z) / √(s:ℝ) := by
    change a * ((W (s + s * min d t) z.1 - W s z.1) / √(s:ℝ)) +
      b * ((W (s + s * min d t) z.2 - W s z.2) / √(s:ℝ)) = _
    rw [min_eq_right ht]
    unfold blend
    ring
  have hc : (x,y) ∈ clear a b d ↔ ∀ t : ℝ≥0, t ≤ s*d → blend a b (s+t) z ≤ h := by
    change ceiling d (combine a b y) ≤ x ↔ _
    rw [ceiling, runningMax_bound (X := fun t (w : Trace) => w t) (combine a b y).continuous,
      rescale_time (fun t => blend a b (s+t) z ≤ h) hs d]
    refine forall_congr' fun t => forall_congr' fun ht => ?_
    unfold x
    rw [hdraw t ht, div_le_div_iff_of_pos_right hp, sub_le_sub_iff_right]
  have hg : √(s:ℝ) * gap a b d (x,y) = h - blend a b r z := by
    change √(s:ℝ) * ((h - blend a b s z) / √(s:ℝ) - combine a b y d) = _
    rw [hdraw d le_rfl, ← sub_div, sub_sub_sub_cancel_right, mul_div_cancel₀ _ hp.ne']
  rw [pathEvent_add, pathEvent_add a b s (s*d), and_assoc, hc, hg]
  simp only [late, sub_le_sub_iff_right]

end
end CriticalOverlap
