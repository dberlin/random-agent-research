module
public import QueryLower
public import QueryUpper

@[expose] public section
namespace PartialComposition.Quantum
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {f g : Promise (Cube I)}

theorem exists_protocol (f : Promise (Cube I)) : ∃ t, Computes f t :=
  ⟨_, query_upper f⟩

/-- Minimum number of bit queries at worst-case error at most one third. -/
def queries (f : Promise (Cube I)) := Nat.find (exists_protocol f)

theorem query_bounds (f : Promise (Cube I)) :
    bdeg f ≤ 2 * queries f ∧ queries f ≤ Fintype.card I :=
  ⟨query_lower (Nat.find_spec (exists_protocol f)), Nat.find_min' (exists_protocol f) (query_upper f)⟩

/-- Extending a color indicator cannot save queries. Relabel the final
    measurement; this incurs no loss even when the chosen color is false. -/
theorem indicator_extension (b : Bool)
    (agree : ∀ x s, f x = some s → g x = some (s == b)) : queries f ≤ queries g := by
  apply Nat.find_min' (exists_protocol f)
  obtain ⟨B,inst,ψ,color,reach,success⟩ := Nat.find_spec (exists_protocol g)
  refine ⟨B,inst,ψ,fun j => color j == b,reach,?_⟩
  intro x s legal
  have eq : probability (fun j => color j == b) (ψ x) s = probability color (ψ x) (s == b) := by
    unfold probability
    apply Finset.sum_congr rfl
    intro j _
    have flip (u v w : Bool) : (u == w) = v ↔ u = (v == w) := by
      cases u <;> cases v <;> cases w <;> decide
    exact if_congr (flip (color j) s b) rfl rfl
  rw [eq]
  exact success x _ (agree x s legal)

/-- The bounds apply simultaneously to the promise and every (even partial)
    extension of either output indicator. -/
theorem linear_queries {N : ℕ} {F : Promise (Cube (Fin N))} (hard : N < 2^68 * bdeg F) :
    (N < 2^69 * queries F ∧ queries F ≤ N) ∧
    ∀ (b : Bool) (G : Promise (Cube (Fin N))),
      (∀ x s, F x = some s → G x = some (s == b)) →
      N < 2^69 * queries G ∧ queries G ≤ N := by
  have low : N < 2^69 * queries F := by
    calc
      N < 2^68 * bdeg F := hard
      _ ≤ 2^68 * (2 * queries F) := Nat.mul_le_mul_left _ (query_bounds F).1
      _ = 2^69 * queries F := by rw [← Nat.mul_assoc, ← pow_succ]
  refine ⟨⟨low, by simpa using (query_bounds F).2⟩, ?_⟩
  intro b G agree
  exact ⟨low.trans_le (Nat.mul_le_mul_left _ (indicator_extension b agree)),
    by simpa using (query_bounds G).2⟩

#check query_bounds
#print axioms query_bounds
#check indicator_extension
#print axioms indicator_extension
#check linear_queries
#print axioms linear_queries
end
end PartialComposition.Quantum
