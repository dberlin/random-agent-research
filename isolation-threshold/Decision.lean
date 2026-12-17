import Threshold

namespace Half
open Finset
noncomputable section

variable {U W Ω : Type} {d : ℕ}

/-- Integer threshold gate inputs: a bit for each frozen context. -/
def votes (pr : Pruner d U W Ω) (l : List (Test d U W Ω)) (u : U) : ℕ :=
  l.countP (fun t => pr (Function.update t.pool t.pos u) t.seed t.x ==
    pr (Function.update t.pool t.pos u) t.seed t.y)

theorem vote_count (pr : Pruner d U W Ω) (l : List (Test d U W Ω)) (u : U) :
    (votes pr l u : ℝ) = tally pr l u := by
  unfold votes tally
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [vote, cut] at ih
    simp only [List.countP_cons, List.map_cons, List.sum_cons, vote, cut]
    split <;> rename_i h
    · simp [beq_iff_eq.mp h, ih, add_comm]
    · simp [show pr (Function.update t.pool t.pos u) t.seed t.x ≠
          pr (Function.update t.pool t.pos u) t.seed t.y from fun e => h (beq_iff_eq.mpr e), ih]

/-- At a fixed length the YES and NO classes can be empty. The same integer
    gate works on the entire promise, with no condition on off-promise values. -/
theorem promise_decision [Fintype U] [Fintype Ω]
    (R : U → W → Prop) (z : W) (ρ : Law Ω) (pr : Pruner d U W Ω)
    {ε γ : ℝ} {m steps : ℕ}
    (he : ε ≤ 1 / 2) (hm : 2 < (2 : ℝ) ^ d * ε)
    (hg : 16 * (d : ℝ)^2 * γ ≤ ε) (hg0 : 0 < γ) (hg1 : γ ≤ 1)
    (hb : Fintype.card U ≤ 2 ^ m) (ht : 16 ≤ (steps : ℝ) * γ^2)
    (success : Successful R z ρ pr (1/2 + ε)) :
    ∃ (l : List (Test d U W Ω)) (k : ℕ), l.length ≤ steps * (m + m + 1) ∧
      k ≤ l.length + 1 ∧ (∀ u, (∃! v, R u v) → k ≤ votes pr l u) ∧
      (∀ u, (∀ v, ¬ R u v) → votes pr l u < k) := by
  classical
  let Y := {u : U // ∃! v, R u v}
  let N := {u : U // ∀ v, ¬ R u v}
  by_cases hy : Nonempty Y
  swap
  · exact ⟨[], 1, Nat.zero_le _, le_rfl, fun u h => (hy ⟨⟨u,h⟩⟩).elim,
      fun _ _ => by simp [votes]⟩
  by_cases hn : Nonempty N
  swap
  · exact ⟨[], 0, Nat.zero_le _, Nat.zero_le _, fun _ _ => Nat.zero_le _,
      fun u h => (hn ⟨⟨u,h⟩⟩).elim⟩
  let w (y : Y) := Classical.choose y.property
  have hw (y : Y) (v : W) : R y.val v ↔ v = w y := by
    obtain ⟨h,hu⟩ := Classical.choose_spec y.property
    exact ⟨hu v, fun e => e.symm ▸ h⟩
  have hc : (Fintype.card (Y × N) : ℝ) ≤ 2 ^ (m + m) := by
    have h : Fintype.card (Y × N) ≤ 2 ^ (m + m) := by
      rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hb)
        ((Fintype.card_subtype_le _).trans hb)
    exact_mod_cast h
  obtain ⟨l, hl, sep⟩ := half_threshold R z ρ pr (fun y : Y => y.val) (fun n : N => n.val)
    w hw (fun n => n.property) he hm hg hg0 hg1 hc ht success
  obtain ⟨n,_,hmax⟩ := univ.exists_max_image (fun n : N => votes pr l n.val) univ_nonempty
  refine ⟨l, votes pr l n.val + 1, hl, Nat.succ_le_succ (List.countP_le_length), ?_, ?_⟩
  · intro u h
    have lt := sep ⟨u,h⟩ n
    rw [← vote_count, ← vote_count] at lt
    exact Nat.succ_le_of_lt (Nat.cast_lt.mp lt)
  · intro u h
    exact Nat.lt_succ_of_le (hmax ⟨u,h⟩ (mem_univ _))

end
end Half
