module
public import Channel

@[expose] public section

/-! A common strict expansion factor for all sign and maximum-tie patterns. -/
namespace CountErasure
noncomputable section

def a (d : ℝ) := (1+d)/2
def b (d : ℝ) := (1-d)/2
def h (d : ℝ) := 3*(1-d)/(3+2*d)

def loss (d : ℝ) := 3*a d*b d*(1-h d)
def equalGain (d : ℝ) := 3*d^2
def highGain (d : ℝ) := (1-d^2)*(a d*h d^2+b d/(h d)^2)-1
def lowGain (d : ℝ) := (1-d^2)*(a d/h d+b d*h d)-1

theorem h_bounds {d : ℝ} (hd : 0 < d) (hu : d < 1) : 0 < h d ∧ h d < 1 := by
  unfold h
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

private lemma drift_pos {d p : ℝ} (hd : 0 < d) (hu : d < 1)
    (hp' : p*(2+d) ≤ 3*d) :
    0 < (1-p)*equalGain d - p*(loss d*(1+a d*h d)) ∧
    0 < (1-p)*highGain d ∧ 0 < (1-p)*lowGain d - p*loss d := by
  have hd' : 0 < 1-d := by linarith
  have hq : 0 < 1-p := by nlinarith
  have ha : 0 < a d := by unfold a; positivity
  have hb : 0 < b d := by unfold b; positivity
  obtain ⟨hh, hh'⟩ := h_bounds hd hu
  have hl : 0 < loss d := by unfold loss; positivity
  let T := 3*d/(2*(1-d))
  have ht : p ≤ (1-p)*T := by
    dsimp [T]; rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; nlinarith
  have reduce : ∀ L G : ℝ, 0 < L → 0 < G - T*L → 0 < (1-p)*G - p*L := by
    intro L G hL hG
    have h1 := mul_pos hq hG
    have h2 := mul_le_mul_of_nonneg_right ht hL.le
    linarith
  refine ⟨reduce _ _ (by positivity) ?_, mul_pos hq ?_, reduce _ _ hl ?_⟩
  · have e : equalGain d - T*(loss d*(1+a d*h d)) =
        d^2*(27-9*d+147*d^2+135*d^3)/(16*(3+2*d)^2) := by
      dsimp [T, equalGain, loss, a, b, h]; field_simp; ring
    rw [e]; have : 0 < 27-9*d := by linarith
    positivity
  · have e : highGain d = d^2*(198+474*d+193*d^2-65*d^3)/(18*(3+2*d)^2) := by
      unfold highGain a b h; field_simp; ring
    have H : 0 < 198+474*d+193*d^2-65*d^3 := by
      nlinarith [mul_pos hd' (sq_pos_of_pos hd)]
    rw [e]; positivity
  · have e : lowGain d - T*loss d = d^2*(13+17*d-20*d^2)/(24*(3+2*d)) := by
      dsimp [T, lowGain, loss, a, b, h]; field_simp; ring
    have H : 0 < 13+17*d-20*d^2 := by nlinarith
    rw [e]; positivity

/-- One uniform factor, independent of the clock and of the counter rule. -/
theorem common_factor {d p : ℝ} (hd : 0 < d) (hu : d < 1)
    (hp' : p*(2+d) ≤ 3*d) :
    ∃ g : ℝ, 1 < g ∧ g ≤ 1+(1-p)*equalGain d - p*(loss d*(1+a d*h d)) ∧
      g ≤ 1+(1-p)*highGain d ∧ g ≤ 1+(1-p)*lowGain d - p*loss d := by
  obtain ⟨h₁,h₂,h₃⟩ := drift_pos hd hu hp'
  exact ⟨min _ (min _ _), lt_min (by linarith) (lt_min (by linarith) (by linarith)),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

end
end CountErasure
