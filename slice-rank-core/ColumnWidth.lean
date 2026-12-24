module

public import AxisSystem
public import ProbeBasis

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module

variable {I V F : Type} [Field F]

private theorem column_range {J : Type} [Fintype J] (v : J → V → F) :
    ∃ W : Submodule F (V → F), finrank F W ≤ Fintype.card J ∧
      ∀ c : J → F, (fun z => ∑ i, c i * v i z) ∈ W := by
  let L : (J → F) →ₗ[F] (V → F) :=
    { toFun := fun c z => ∑ i, c i * v i z
      map_add' := by intros; funext z; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; funext z; simp [mul_assoc, Finset.mul_sum] }
  exact ⟨L.range, by simpa using LinearMap.finrank_range_le L, fun c => ⟨c, rfl⟩⟩

/-- A shared multiplier contributes at most the rank budget of the two-axis test
   to the space of columns, and at most one if it uses neither or both axes. -/
theorem column_width [Fintype I] [Fintype V] [Nonempty V] {p q : I} (hne : p ≠ q)
    (e : V → V → I → V) (hp : ∀ x y, e x y p = x) (hq : ∀ x y, e x y q = y)
    {r : ℕ} (hr : 0 < r) (f : Dual F (V → V → F)) (a b : Fin r → V → F)
    (rep : ∀ M : V → V → F, f M = ∑ i, ∑ x, ∑ y, a i x * b i y * M x y)
    (D : Finset I) (sub : D ⊆ {p,q}) (C : V → Table I V F)
    (hc : ∀ z, On ({p,q} \ D) (C z)) :
    ∃ W : Submodule F (V → F), finrank F W ≤ r ∧ ∀ U : Table I V F, On D U →
      (fun z => f (fun x y => C z (e x y) * U (e x y))) ∈ W := by
  let o : V := Classical.arbitrary V
  have casesD : D = ∅ ∨ D = {p,q} ∨ D = {p} ∨ D = {q} := by
    have mem (i : I) : i ∈ D ↔ (i = p ∧ p ∈ D) ∨ (i = q ∧ q ∈ D) := by
      constructor
      · intro hi
        have h := sub hi
        simp at h
        rcases h with rfl | rfl
        · exact .inl ⟨rfl, hi⟩
        · exact .inr ⟨rfl, hi⟩
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
    by_cases h₁ : p ∈ D <;> by_cases h₂ : q ∈ D
    · right; left; ext i; simp [mem i, h₁, h₂]
    · right; right; left; ext i; simp [mem i, h₁, h₂]
    · right; right; right; ext i; simp [mem i, h₁, h₂]
    · left; ext i; simp [mem i, h₁, h₂]
  rcases casesD with rfl | rfl | rfl | rfl
  · obtain ⟨W, dim, mem⟩ := column_range (fun (_ : Unit) z => f (fun x y => C z (e x y)))
    refine ⟨W, dim.trans (by simpa using Nat.succ_le_of_lt hr), fun U hu => ?_⟩
    have eq (x y : V) : U (e x y) = U (e o o) := hu _ _ (by simp)
    have scale (z : V) : (fun x y => C z (e x y) * U (e x y)) =
        U (e o o) • (fun x y => C z (e x y)) := by
      funext x y; rw [eq]; exact mul_comm _ _
    simp only [scale, map_smul, smul_eq_mul]
    simpa using mem (fun _ => U (e o o))
  · obtain ⟨W, dim, mem⟩ := column_range (fun (_ : Unit) z => C z (e o o))
    refine ⟨W, dim.trans (by simpa using Nat.succ_le_of_lt hr), fun U _ => ?_⟩
    have scale (z : V) : (fun x y => C z (e x y) * U (e x y)) =
        C z (e o o) • (fun x y => U (e x y)) := by
      funext x y; rw [hc z (e x y) (e o o) (by simp)]; rfl
    simp only [scale, map_smul, smul_eq_mul]
    simpa [mul_comm] using mem (fun _ => f (fun x y => U (e x y)))
  · obtain ⟨W, dim, mem⟩ := column_range (fun i z => ∑ y, b i y * C z (e o y))
    refine ⟨W, by simpa using dim, fun U hu => ?_⟩
    convert mem (fun i => ∑ x, a i x * U (e x o)) using 1
    funext z
    rw [rep]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
    rw [hu (e x y) (e x o) (by simp [hp]), hc z (e x y) (e o y) (by simp [hne.symm, hq])]
    ac_rfl
  · obtain ⟨W, dim, mem⟩ := column_range (fun i z => ∑ x, a i x * C z (e x o))
    refine ⟨W, by simpa using dim, fun U hu => ?_⟩
    convert mem (fun i => ∑ y, b i y * U (e o y)) using 1
    funext z
    rw [rep]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y _
    rw [hu (e x y) (e o y) (by simp [hq]), hc z (e x y) (e x o) (by simp [hne, hp])]
    ac_rfl

#check column_width
#print axioms column_width
end SliceCore.Block
