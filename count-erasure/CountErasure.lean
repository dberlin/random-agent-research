module
public import Counter
public import History
public import Substitution

@[expose] public section

namespace CountErasure

/-- A single uniform exponential lower bound against all count rules, but a
    constant upper bound for a deterministic history tree at each length. -/
theorem separation {p d : ℝ} (hd : 0 < d) (hu : d < 1)
    (lo : 4*d^2 < p*(1+3*d^2)) (hi : p*(2+d) ≤ 3*d) :
    ∃ g C : ℝ, 1 < g ∧ ∀ n : ℕ,
      (∀ f : Rule, g^n ≤ cubic p (a d) (b d) n (counter f 0 0 n)) ∧
      (∃ T, Depth n T ∧ cubic p (a d) (b d) n T ≤ C) := by
  have hp : 0 < p := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg d)]
  have hp' : p < 1 := by nlinarith
  have ha : 0 < a d := by unfold a; positivity
  have hb : 0 < b d := by unfold b; positivity
  have hab : a d + b d = 1 := by unfold a b; ring
  have h₂ : (2-p)*(a d^2+b d^2)<1 := by
    unfold a b
    nlinarith [mul_pos hp (show 0 < 1-d^2 by nlinarith)]
  have h₃ : (4-3*p)*(a d^3+b d^3)<1 := by
    unfold a b; linarith
  obtain ⟨g,hg,lower⟩ := counter_lower hd hu hp hi
  obtain ⟨C,upper⟩ := history_upper ha hb hab hp hp' h₂ h₃
  exact ⟨g,C,hg,fun n => ⟨lower n,upper n⟩⟩

theorem interval {d : ℝ} (hd : 0 < d) (hu : d < 1) :
    4*d^2/(1+3*d^2) < 3*d/(2+d) ↔ d < 3/5 := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : 0 < d*(1-d) := by positivity
  constructor
  · intro H
    by_contra! he
    linarith [mul_nonneg h.le (show 0 ≤ 5*d-3 by linarith)]
  · intro H
    linarith [mul_pos h (show 0 < 3-5*d by linarith)]

#print axioms interval
#print axioms separation
end CountErasure
