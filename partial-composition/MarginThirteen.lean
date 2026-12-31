module

public import MarginWalk

@[expose] public section
noncomputable section
namespace PartialComposition.MarginWalk

/-- Numerator after clearing a common denominator of 16 per vote. -/
private def numerator : ℕ → ℤ → ℤ
  | 0, z => if 0 < z then 1 else if z < 0 then -1 else 0
  | n+1, z => 9*numerator n (z+1) + 7*numerator n (z-1)

private lemma eighth (n : ℕ) (z : ℤ) : walk n z (1/8) = (numerator n z : ℝ) / 16^n := by
  induction n generalizing z with
  | zero => simp [walk,numerator,verdict]
  | succ n ih =>
    rw [walk,ih,ih,numerator,pow_succ]
    push_cast
    ring

lemma eleven : majority 11 (1/8) = 725084700673 / 2^41 := by
  have h : numerator 11 0 = 8 * 725084700673 := by decide
  norm_num [majority,eighth,h]

lemma thirteen : majority 13 (1/8) = 200064612382567 / 2^49 := by
  have h : numerator 13 0 = 8 * 200064612382567 := by decide
  norm_num [majority,eighth,h]

lemma minimal {n : ℕ} (hn : Odd n) (h : 1/3 ≤ majority n (1/8)) : 13 ≤ n := by
  by_contra! lt
  obtain ⟨m,hm⟩ := hn
  have e : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 := by omega
  rw [majority,eighth,le_div_iff₀ (by positivity)] at h
  have l : numerator n 0 * 3 < 16^n := by
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have t : (numerator n 0 : ℝ) * 3 < 16^n := by exact_mod_cast l
  linarith

lemma boost {t : ℝ} (lo : 1/8 ≤ t) (hi : t ≤ 1) : 1/3 ≤ majority 13 t := by
  have h : 1/3 ≤ majority 13 (1/8) := by rw [thirteen]; norm_num
  exact h.trans (monotone (by norm_num) hi lo 13 (le_refl 0))

/-- Lifting application: cost 13 rather than a variance-based constant.
    The unit bound holds also at every illegal point. -/
theorem amplify {I Ω : Type} [Fintype Ω] [Fintype I] {B : Bits I Ω}
    {f : Promise Ω} {d : ℕ} {p : Ω → ℝ} (h : Approx B f d p (1/8)) :
    PartialComposition.degree B f ≤ 13*d := by
  refine minimum (p:=fun x => majority 13 (p x)) ⟨degree h.1 13 0,
    fun x => bounded _ _ (h.2.1 x),fun x w hw => ?_⟩
  have a := h.2.2 x w hw
  have b := abs_le.mp (h.2.1 x)
  cases w <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul] at a ⊢
  · have y := boost a (by linarith)
    have he := odd 13 0 (p x)
    rw [neg_zero] at he
    exact y.trans_eq he
  · exact boost a b.2

end PartialComposition.MarginWalk
