module
public import WeightedCone

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

variable {I Ω : Type} [Fintype I] {w : I → ℕ} {x : I → Ω → ℝ} {D : ℕ} {p : Ω → ℝ}

private theorem forall_append {m n : ℕ} {a : Fin m → Ω → ℝ} {b : Fin n → Ω → ℝ}
    {P : (Ω → ℝ) → Prop} (ha : ∀ k, P (a k)) (hb : ∀ k, P (b k)) :
    ∀ k, P (Fin.append a b k) := by
  intro k
  cases k using Fin.addCases with
  | left j => rw [Fin.append_left]; exact ha j
  | right j => rw [Fin.append_right]; exact hb j

/-- Group the squares by generator, padding every family to a common length with zeros. -/
theorem Cone.split (hp : Cone w x D p) :
    ∃ (n : ℕ) (a : Fin n → Ω → ℝ) (b : I → Fin n → Ω → ℝ),
      (∀ k, Budget w x D (a k)) ∧ (∀ i k, Budget w x (D - w i) (b i k)) ∧
      (∀ i, D < w i → ∀ k, b i k = 0) ∧
      ∀ z, p z = (∑ k, a k z ^ 2) + ∑ i, (1 - x i z ^ 2) * ∑ k, b i k z ^ 2 := by
  classical
  induction hp with
  | zero =>
    refine ⟨0, 0, 0, fun _ => Budget.constant 0, fun _ _ => Budget.constant 0,
      fun _ _ _ => rfl, ?_⟩
    simp
  | add _ _ ih jh =>
    obtain ⟨m, a, b, ha, hb, hz, he⟩ := ih
    obtain ⟨n, c, d, hc, hd, hw, hf⟩ := jh
    refine ⟨m + n, Fin.append a c, fun i => Fin.append (b i) (d i), forall_append ha hc,
      fun i => forall_append (hb i) (hd i),
      fun i hi => forall_append (P := fun f => f = 0) (hz i hi) (hw i hi), ?_⟩
    intro z
    simp only [he z, hf z, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      mul_add, sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  | @square q hq =>
    refine ⟨1, fun _ => q, 0, fun _ => hq, fun _ _ => Budget.constant 0,
      fun _ _ _ => rfl, ?_⟩
    simp
  | @generator i q hi hq =>
    refine ⟨1, 0, fun j _ => if j = i then q else 0, fun _ => Budget.constant 0, ?_, ?_, ?_⟩
    · intro j _
      by_cases h : j = i
      · subst j; simpa using hq
      · simp only [ite_eq_right h]; exact Budget.constant 0
    · intro j hj _
      exact ite_eq_right (show j ≠ i by rintro rfl; exact hj.not_ge hi)
    · intro z
      rw [sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp

#check Cone.split
#print axioms Cone.split

end PartialComposition.Weighted
end
