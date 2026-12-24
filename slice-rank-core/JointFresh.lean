module

public import JointOne
public import JointVariables

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F X Y : Type} [Field F] [Fintype Y] {h : ℕ}
    (W : Submodule F (X → Y → F)) (y : Fin h → Y → F)

/-- The subspace left after the tests with indices strictly below `n`. -/
def before (n : ℕ) : Submodule F (X → Y → F) :=
  W ⊓ ⨅ t : Fin h, ⨅ _ : t.val < n,
    LinearMap.ker (columnEvaluation (X := X) (fun _ : Unit => y t))

private theorem mem_before {M : X → Y → F} {n : ℕ} :
    M ∈ before W y n ↔ M ∈ W ∧ ∀ t : Fin h, t.val < n →
      columnEvaluation (fun _ : Unit => y t) M = 0 := by
  simp only [before, mem_inf, mem_iInf, LinearMap.mem_ker]

theorem before_zero : before W y 0 = W := by
  ext M
  simp [mem_before]

theorem before_end : before W y h = columnKernel W y := by
  ext M
  rw [mem_before, columnKernel, mem_inf, LinearMap.mem_ker]
  apply and_congr_right
  intro _
  constructor
  · intro hm
    exact funext fun t => congrFun (hm t t.isLt) ()
  · intro hm t _
    exact funext fun _ => congrFun hm t

theorem before_succ (i : Fin h) :
    before W y (i.val + 1) = columnKernel (before W y i.val) (fun _ : Unit => y i) := by
  ext M
  rw [mem_before, columnKernel, mem_inf, mem_before, LinearMap.mem_ker]
  constructor
  · rintro ⟨hw, hm⟩
    exact ⟨⟨hw, fun t ht => hm t (Nat.lt_succ_of_lt ht)⟩, hm i (Nat.lt_succ_self _)⟩
  · rintro ⟨⟨hw, hm⟩, hi⟩
    refine ⟨hw, fun t ht => ?_⟩
    rcases (Nat.le_of_lt_succ ht).lt_or_eq with ht' | ht'
    · exact hm t ht'
    · exact (Fin.ext ht' : t = i) ▸ hi

/-- A derivative in the fresh column fixes each earlier test, so differentiating
its vanishing equations keeps the matrix in the previous kernel. -/
theorem before_partials (i : Fin h)
    (der : ∀ j : Y, ∃ D : Derivation ℤ F F,
      (∀ t k, D (y t k) = if (i,j) = (t,k) then 1 else 0) ∧
      ∀ M ∈ W, derivative D M ∈ W) :
    Partials (before W y i.val) (before W y (i.val + 1))
      (Function.uncurry (fun _ : Unit => y i)) (fun _ : Empty => 0) := by
  rintro ⟨_, j⟩
  obtain ⟨D, d, stable⟩ := der j
  refine ⟨D, ?_, fun _ => map_zero D, ?_⟩
  · rintro ⟨_, k⟩
    simp [d]
  · intro M
    obtain ⟨hw, hm⟩ := (mem_before W y).mp M.property
    refine (mem_before W y).mpr ⟨stable M.val hw, fun t ht => ?_⟩
    have ne : i ≠ t := (show t < i from ht).ne'
    funext u x
    have eq : ∑ k, y t k * M.val x k = 0 :=
      congrFun (congrFun (hm t (Nat.lt_succ_of_lt ht)) u) x
    change ∑ k, y t k * D (M.val x k) = 0
    simpa [map_sum, D.leibniz, d, ne] using congrArg D eq

#check before_zero
#print axioms before_zero
#check before_end
#print axioms before_end
#check before_succ
#print axioms before_succ
#check before_partials
#print axioms before_partials

end SliceCore.Block.JointKernel
