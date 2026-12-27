module

public import Theorem5Statement

/-! # Theorem 5: attainment of the three operational optima

Even with table-dependent partitions, every strategy induces a Boolean answer
for each pair of table and tuple. Thus the attainable scores form a subset of
a finite range, without any need to bound or enumerate list descriptions.
-/

@[expose] public section

namespace SelectiveLookup

open Real Finset
open scoped Classical BigOperators

variable {I A : Type*} [Fintype I] [Fintype A] (p : I → A → ℝ) {D : ℝ}

private theorem greatest_score (φ : ℝ → ℝ) (s : Set ℝ) (hne : s.Nonempty)
    (hscore : ∀ c ∈ s, ∃ f : (A → Bool) → (I → A) → Bool,
      c = 𝔼 g, φ (tupleCorr p (f g) g)) : IsGreatest s (sSup s) := by
  have hf : s.Finite := (Set.finite_range (fun f : (A → Bool) → (I → A) → Bool =>
    𝔼 g, φ (tupleCorr p (f g) g))).subset (by
      intro c hc
      obtain ⟨f, he⟩ := hscore c hc
      exact ⟨f, he.symm⟩)
  obtain ⟨x, hx, hmax⟩ := hf.isCompact.exists_isMaxOn hne continuousOn_id
  have hgreat : IsGreatest s x := ⟨hx, fun _ hy => hmax hy⟩
  rw [hgreat.csSup_eq]
  exact hgreat

omit [Fintype I] [Fintype A] in
private theorem singleton_selection (h : ℕ) :
    IsSelection (I := I) (A := A) (fun _ : Fin 1 => Set.univ)
      (fun _ => {0}) (fun _ _ => 0) h where
  mem := by simp
  part := by simp
  card := by simpa using (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := h))

/-- The maximum of the mean absolute conditional correlation, not the absolute
value of a signed mean. -/
theorem isGreatest_optAbs (hD : 0 ≤ D) (h : ℕ) :
    IsGreatest (absValues p D h) (optAbs p D h) := by
  apply greatest_score p (fun x => |x|)
  · exact ⟨_, 1, fun _ => Set.univ, fun _ _ => false, fun _ => {0}, fun _ _ => 0,
      by simpa using Real.one_le_exp hD, singleton_selection h, rfl⟩
  · rintro c ⟨_, _, predict, _, owner, _, _, he⟩
    exact ⟨fun g x => predict (owner g x) x, he⟩

/-- Signed correlation with table-dependent partitions attains its supremum. -/
theorem isGreatest_optSigned (hD : 0 ≤ D) (h : ℕ) :
    IsGreatest (signedValues p D h) (optSigned p D h) := by
  apply greatest_score p id
  · exact ⟨_, 1, fun _ => Set.univ, fun _ _ => false, fun _ => {0}, fun _ _ => 0,
      by simpa using Real.one_le_exp hD, singleton_selection h, rfl⟩
  · rintro c ⟨_, _, predict, _, owner, _, _, he⟩
    exact ⟨fun g x => predict (owner g x) x, he⟩

/-- A list with a table-dependent choice of one message achieves `optSingle`. -/
theorem isGreatest_optSingle (hD : 0 ≤ D) :
    IsGreatest (singleValues p D) (optSingle p D) := by
  apply greatest_score p id
  · exact ⟨_, 1, fun _ _ => false, fun _ => 0, by simpa using Real.one_le_exp hD, rfl⟩
  · rintro c ⟨_, predict, pick, _, he⟩
    exact ⟨fun g => predict (pick g), he⟩

#print axioms isGreatest_optAbs
#print axioms isGreatest_optSigned
#print axioms isGreatest_optSingle

end SelectiveLookup
