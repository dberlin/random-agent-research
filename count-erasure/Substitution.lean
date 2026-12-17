module
public import Channel

@[expose] public section
/-! Substitution noise and erasure noise give the same cubic moment. -/
namespace CountErasure
noncomputable section

/-- Erasing one bit averages the two possible reveals, even with the rest fixed. -/
def Midpoint (F : Word → ℝ) : Prop := ∀ u v : Word,
  F (u ++ none :: v) = (F (u ++ some false :: v) + F (u ++ some true :: v))/2

lemma likelihood_mid (a b : ℝ) (T : Tree) : Midpoint (likelihood a b T) := by
  intro u v
  induction u generalizing T with
  | nil => cases T with
    | leaf => norm_num [likelihood]
    | node s l r => cases s <;> simp [likelihood] <;> ring
  | cons x u ih =>
    cases T with
    | leaf => norm_num [likelihood]
    | node s l r =>
      rcases x with _|y
      · simp only [List.cons_append, likelihood, ih l, ih r]; ring
      · simp only [List.cons_append, likelihood, ih l, ih r]; split <;> ring

/-- At each observed bit take the posterior mixture of the two clean likelihoods.
    The reference output is fair; the terminal likelihood is cubed only once. -/
def flipCubic (e : ℝ) : ℕ → (Word → ℝ) → ℝ
  | 0, F => F [] ^ 3
  | n+1, F =>
    (flipCubic e n (fun w => (1-e)*F (some false :: w) + e*F (some true :: w)) +
     flipCubic e n (fun w => e*F (some false :: w) + (1-e)*F (some true :: w)))/2

private theorem mix_mid {F : Word → ℝ} (hF : Midpoint F) (c d : ℝ) :
    Midpoint (fun w => c*F (some false :: w) + d*F (some true :: w)) := by
  intro u v
  have h₀ := hF (some false :: u) v
  have h₁ := hF (some true :: u) v
  simp only [List.cons_append] at h₀ h₁
  simp only [h₀,h₁]; ring

theorem transfer (e : ℝ) (n : ℕ) (F : Word → ℝ) (hF : Midpoint F) :
    flipCubic e n F = avg (4*e*(1-e)) n (fun w => F w ^ 3) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [flipCubic, ih _ (mix_mid hF (1-e) e), ih _ (mix_mid hF e (1-e)), avg,
      ← avg_add, div_eq_inv_mul, ← avg_mul]
    congr 1; funext w
    have h := hF [] w
    simp only [List.nil_append] at h
    rw [h]; ring

theorem flip_eq (e a b : ℝ) (n : ℕ) (T : Tree) :
    flipCubic e n (likelihood a b T) = cubic (4*e*(1-e)) a b n T :=
  transfer e n _ (likelihood_mid a b T)

#print axioms flip_eq
end
end CountErasure
