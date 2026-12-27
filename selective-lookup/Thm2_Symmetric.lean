module

public import Thm2_SymmetricCircuit

/-! # Why the symmetric output proviso is necessary (Paper, line 132)

The same construction works at every depth `t + 2`, including no intermediate
forwarding layers. Only the exponential final bundle is uncharged. -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.SymmetricTop
open Finset
noncomputable section

variable {b B : ℕ} (t : ℕ) (f : LookupInput b B → Bool)

theorem outWires (l : ℕ) (hl : l < t) : (circuit t f).outWires l = size b B := by
  unfold Circuit.outWires
  rw [sum_eq_single_of_mem (l + 1) (by simp; omega)]
  · simp [circuit, show l ≠ t by omega, forward]
  · intro j hj hne
    simp only [mem_filter, mem_range] at hj
    apply sum_eq_zero
    intro i _
    by_cases he : j = t + 1
    · subst j
      simp [circuit, top]
      intro p hp
      obtain ⟨a, _, rfl⟩ := pins_mem hp
      simp [ne_of_gt hl]
    · simp [circuit, he, forward, show j - 1 ≠ l by omega]

theorem wires : (circuit t f).wires = t * size b B := by
  unfold Circuit.wires
  simp only [Nat.add_sub_cancel]
  rw [sum_congr rfl (fun l hl => outWires t f l (mem_range.mp hl))]
  simp

theorem fanIn : (circuit t f).outputFanIn + 1 = 2 ^ size b B := by
  simp [Circuit.outputFanIn, circuit, top]
  refine Eq.trans ?_ (pins_length t (size b B))
  apply congrArg (fun L : List Pin => L.length + 1)
  apply List.filter_eq_self.mpr
  intro p hp
  obtain ⟨a, _, rfl⟩ := pins_mem hp
  rfl

theorem outputCost : (circuit t f).outputCost = size b B * Real.log 2 := by
  have hc : (1 : ℝ) + (circuit t f).outputFanIn = 2 ^ size b B := by
    rw [add_comm]
    exact_mod_cast fanIn t f
  have hu : (circuit t f).upper (t + 2 - 1) 0 = top t (size b B) (truth f) := by
    simp [circuit]
  have hr : ((circuit t f).upper (t + 2 - 1) 0).rule = .symmetric (truth f) := by
    rw [hu]
    rfl
  unfold Circuit.outputCost
  rw [hr]
  simp only [hc, Real.log_pow]

/-- Includes the actual symmetric rule, its exact fan-in, and the full circuit
legality conditions, without restricting the target function. -/
def Realizes (d w : ℕ) (g : LookupInput b B → Bool) : Prop :=
  ∃ C : Circuit b B d, C.WF ∧ (∀ q, C.GroupOrderLe q) ∧ C.eval = g ∧
    C.wires = w ∧ C.upper (d - 1) 0 = top (d - 2) (size b B) (truth g) ∧
    C.outputFanIn = 2 ^ size b B - 1 ∧ C.outputCost = size b B * Real.log 2

theorem universal : Realizes (t + 2) (t * size b B) f := by
  refine ⟨circuit t f, wf t f, groupOrderLe t f, computes t f, wires t f, ?_, ?_, outputCost t f⟩
  · simp [circuit]
  · have := fanIn t f
    omega

theorem depth4 : Realizes 4 (2 * (2 ^ b + B * b)) f := universal 2 f

theorem depth5 : Realizes 5 (3 * (2 ^ b + B * b)) f := universal 3 f

#print axioms outWires
#print axioms universal
#print axioms depth4
#print axioms depth5
end
end SelectiveLookup.SymmetricTop
