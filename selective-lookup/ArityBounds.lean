module

public import ArityCircuit
public import Depth4
public import Depth5

/-! Fixed-arity truth tables in the bottom layer of Theorem 1. The loss in
wire price depends only on the fixed arity. The output allowance is changed
only in the application of the original theorem, not in the conclusion. -/

@[expose] public section
namespace SelectiveLookup.Arity
open Filter
noncomputable section

/-- The extra output cost is eventually smaller than half the slack. -/
theorem output_slack (f : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, ∀ b ≥ n, ∀ {B d : ℕ} (C : Mixed b B d f),
      C.shape.outputCost ≤ (1 - η) * 2 ^ b * Real.log 2 →
      C.compile.outputCost ≤ (1 - η / 2) * 2 ^ b * Real.log 2 := by
  have hp : 0 < η / 2 * Real.log 2 := by positivity
  have ht : Tendsto (fun b : ℕ => (2 : ℝ) ^ b) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ht.eventually
    (eventually_ge_atTop (Real.log (width f) / (η / 2 * Real.log 2))))
  refine ⟨n, fun b hb B d C h => C.outputCost.trans ?_⟩
  have hlog := (div_le_iff₀ hp).mp (hn b hb)
  linarith

theorem price {b B d f : ℕ} (C : Mixed b B d f) {z : ℝ}
    (h : (C.shape.wires : ℝ) ≤ z / 2 ^ f) : (C.compile.wires : ℝ) ≤ z := by
  have hw : (C.compile.wires : ℝ) ≤ (2 : ℝ) ^ f * C.shape.wires := by exact_mod_cast C.wires
  exact hw.trans (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp h)

theorem depth4 (f : ℕ) (ε η c₀ C₀ : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hη : 0 < η) (hη' : η < 1) (hc : 0 < c₀) (hC : 0 < C₀) (q : ℕ) (hq : 2 ≤ q) :
    ∃ ζ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Mixed b B 4 f, C.shape.WF → C.shape.GroupOrderLe q →
        C.shape.outputCost ≤ (1 - η) * 2 ^ b * Real.log 2 →
        (C.shape.wires : ℝ) ≤ ζ * 2 ^ b * b / Real.logb 2 b →
        C.corr ≤ Real.exp (-κ * ((2 : ℝ) ^ b) ^ (1 - ε)) := by
  obtain ⟨z,hz,k,hk,m,hm⟩ := theorem1_depth4 ε (η / 2) c₀ C₀ hε hε'
    (by positivity) (by linarith) hc hC q hq
  obtain ⟨n,hn⟩ := output_slack f hη
  refine ⟨z / 2 ^ f, by positivity, k, hk, max m n, ?_⟩
  intro b hb B hB hB' C hw ho hL hW
  rw [← C.corr_eq hw]
  refine hm b (le_of_max_le_left hb) B hB hB' C.compile (C.wf hw) (C.order ho)
    (hn b (le_of_max_le_right hb) C hL) (price C ?_)
  convert hW using 1; ring

theorem depth5 (f : ℕ) (ε η c₀ C₀ : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hη : 0 < η) (hη' : η < 1) (hc : 0 < c₀) (hC : 0 < C₀) (q : ℕ) (hq : 2 ≤ q) :
    ∃ ζ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Mixed b B 5 f, C.shape.WF → C.shape.GroupOrderLe q →
        C.shape.outputCost ≤ (1 - η) * 2 ^ b * Real.log 2 →
        (C.shape.wires : ℝ) ≤ ζ * 2 ^ b * Real.logb 2 b →
        C.corr ≤ Real.exp (-κ * 2 ^ b / (2 : ℝ) ^ ((b : ℝ) ^ ε)) := by
  obtain ⟨z,hz,k,hk,m,hm⟩ := theorem1_depth5 ε (η / 2) c₀ C₀ hε hε'
    (by positivity) (by linarith) hc hC q hq
  obtain ⟨n,hn⟩ := output_slack f hη
  refine ⟨z / 2 ^ f, by positivity, k, hk, max m n, ?_⟩
  intro b hb B hB hB' C hw ho hL hW
  rw [← C.corr_eq hw]
  refine hm b (le_of_max_le_left hb) B hB hB' C.compile (C.wf hw) (C.order ho)
    (hn b (le_of_max_le_right hb) C hL) (price C ?_)
  convert hW using 1; ring

end
end SelectiveLookup.Arity
