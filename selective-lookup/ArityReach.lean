module

public import ArityBounds
public import Theorem2

/-! Only wires leaving layer zero can multiply. Counting the slots carrying
upper pins exactly preserves both reach parameters, even with parallel wires. -/

@[expose] public section
namespace SelectiveLookup.Arity
open Finset Filter
noncomputable section
variable {b B d f : ℕ}

private def fromGate (l g : ℕ) : Pin → Bool
  | .wire j i _ => j == l && i == g
  | .const _ => false

namespace Mixed
variable (C : Mixed b B d f)

private theorem upper_slot {l : ℕ} (hl : 1 ≤ l) (g : ℕ) (p : Pin) (t : Fin (width f)) :
    fromGate l g (expandPin C.bottom t p) = if t = zeroSlot f then fromGate l g p else false := by
  cases p with
  | const => simp only [expandPin]; split <;> rfl
  | wire j i sign =>
    cases j with
    | succ => simp only [expandPin]; split <;> rfl
    | zero =>
      have hzero : (0 == l) = false := by
        cases l with
        | zero => omega
        | succ => rfl
      simp only [expandPin]
      split <;> split <;> simp only [fromGate, hzero, Bool.false_and, ite_self]

private theorem keep {l : ℕ} (hl : 1 ≤ l) (g : ℕ) (a : UpperGate) :
    ((C.pins a).filter (fromGate l g)).length = (a.pins.filter (fromGate l g)).length := by
  rw [Wires4.length_filter_eq_sum, Wires4.length_filter_eq_sum, ← Wires4.sum_fin_get,
    ← Wires4.sum_fin_get, ← (C.slots a).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [C.get_pin, Equiv.apply_symm_apply, C.upper_slot hl]
  rw [sum_eq_single (zeroSlot f)]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem reach_eq {l : ℕ} (hl : 1 ≤ l) : reach C.compile l = reach C.shape l := by
  unfold reach
  rw [show C.compile.width l = C.shape.width l by simp [compile,show l ≠ 0 by omega]]
  refine sum_congr rfl fun g _ => ?_
  unfold degTo
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_Ico.mp hj).1
  rw [show C.compile.width j = C.shape.width j by simp [compile,show j ≠ 0 by omega]]
  exact sum_congr rfl fun i _ => C.keep hl g (C.shape.upper j i)

private theorem first : (C.compile.outWires 0 : ℝ) ≤ (2 : ℝ)^f * C.shape.outWires 0 := by
  have h := C.outWires 0
  rw [width_eq] at h
  exact_mod_cast h

end Mixed

private theorem allowance (f : ℕ) : ∃ n : ℕ, ∀ b ≥ n, ∀ {B d : ℕ} (C : Mixed b B d f),
    C.shape.outputCost ≤ 1 / 32 * 2^b → C.compile.outputCost ≤ 1 / 16 * 2^b := by
  have ht : Tendsto (fun i : ℕ => (2 : ℝ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (32 * Real.log (width f))))
  exact ⟨n,fun b hb B d C h => C.outputCost.trans (by linarith [hn b hb])⟩

theorem reach4 (f : ℕ) (a c c₀ C₀ : ℝ) (ha : 0 < a) (hac : a < c) (hc : c < 1)
    (h₀ : 0 < c₀) (h₁ : 0 < C₀) (q : ℕ) (hq : 2 ≤ q) :
    ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Mixed b B 4 f, C.shape.WF → C.shape.GroupOrderLe q →
        C.shape.outputCost ≤ 1 / 32 * 2 ^ b → Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        κ * 2 ^ b * b ≤ (C.shape.outWires 0 : ℝ) *
          (b * ((2 : ℝ) ^ b) ^ (c - 1) + Real.log (1 + (reach C.shape 1 : ℝ) / 2 ^ b)) := by
  obtain ⟨k,hk,n,hn⟩ := theorem2_depth4_at a c c₀ C₀ ha hac hc h₀ h₁ q hq
  obtain ⟨m,hm⟩ := allowance f
  refine ⟨k / 2^f,by positivity,max n m,?_⟩
  intro b hb B hB hB' C hw ho hL hρ
  have he := hn b (le_of_max_le_left hb) B hB hB' C.compile (C.wf hw) (C.order ho)
    (hm b (le_of_max_le_right hb) C hL) ((C.corr_eq hw).symm ▸ hρ)
  rw [C.reach_eq le_rfl] at he
  have hp : 0 ≤ Real.log (1 + (reach C.shape 1 : ℝ) / 2^b) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact he.trans ((mul_le_mul_of_nonneg_right C.first (by positivity)).trans_eq (by ring))

theorem reach5 (f : ℕ) (a c₀ C₀ : ℝ) (ha : 0 < a) (ha' : a < 1)
    (h₀ : 0 < c₀) (h₁ : 0 < C₀) (q : ℕ) (hq : 2 ≤ q) :
    ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Mixed b B 5 f, C.shape.WF → C.shape.GroupOrderLe q →
        C.shape.outputCost ≤ 1 / 32 * 2 ^ b → Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        κ * 2 ^ b * (1 + Real.logb 2 (1 + (b : ℝ) /
          (Real.logb 2 b + Real.logb 2 (1 + (reach C.shape 1 : ℝ) / 2 ^ b)))) ≤
          (C.shape.outWires 0 : ℝ) + (reach C.shape 2 : ℝ) := by
  obtain ⟨k,hk,n,hn⟩ := theorem2_depth5_at a c₀ C₀ ha ha' h₀ h₁ q hq
  obtain ⟨m,hm⟩ := allowance f
  refine ⟨k / 2^f,by positivity,max n m,?_⟩
  intro b hb B hB hB' C hw ho hL hρ
  have he := hn b (le_of_max_le_left hb) B hB hB' C.compile (C.wf hw) (C.order ho)
    (hm b (le_of_max_le_right hb) C hL) ((C.corr_eq hw).symm ▸ hρ)
  rw [C.reach_eq le_rfl, C.reach_eq (l := 2) (by decide)] at he
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply he.trans
  rw [add_mul,mul_comm (C.shape.outWires 0 : ℝ)]
  exact add_le_add C.first (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))

theorem linear (f : ℕ) (a c₀ C₀ : ℝ) (ha : 0 < a) (ha' : a < 1)
    (h₀ : 0 < c₀) (h₁ : 0 < C₀) (q : ℕ) (hq : 2 ≤ q) :
    ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ d : ℕ, d = 4 ∨ d = 5 → ∀ C : Mixed b B d f, C.shape.WF → C.shape.GroupOrderLe q →
        C.shape.outputCost ≤ 1 / 32 * 2 ^ b → Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        κ * 2 ^ b ≤ (C.shape.outWires 0 : ℝ) := by
  obtain ⟨k,hk,n,hn⟩ := theorem2_linear_at a c₀ C₀ ha ha' h₀ h₁ q hq
  obtain ⟨m,hm⟩ := allowance f
  refine ⟨k / 2^f,by positivity,max n m,?_⟩
  intro b hb B hB hB' d hd C hw ho hL hρ
  have he := hn b (le_of_max_le_left hb) B hB hB' d hd C.compile (C.wf hw) (C.order ho)
    (hm b (le_of_max_le_right hb) C hL) ((C.corr_eq hw).symm ▸ hρ)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (C.shape.outWires 0 : ℝ)]
  exact he.trans C.first

#print axioms reach4
#print axioms reach5
#print axioms linear
end
end SelectiveLookup.Arity
