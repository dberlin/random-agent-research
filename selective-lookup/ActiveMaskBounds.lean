module

public import ActiveMaskAverage
public import ActiveMaskScales
public import ArityBounds

/-! # Theorem 1 with independent fair masks -/
set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.ActiveMask
open Filter
noncomputable section

lemma balance {c₀ C₀ : ℝ} {b B : ℕ} (h : c₀ * 2 ^ b / b ≤ B)
    (h' : (B : ℝ) ≤ C₀ * 2 ^ b / b) {A : Fin B → Bool} (ha : (B : ℝ)/4 ≤ (active A).card) :
    c₀/4 * 2 ^ b / b ≤ (active A).card ∧ ((active A).card : ℝ) ≤ C₀ * 2 ^ b / b := by
  have hm : (active A).card ≤ B := by simpa using (Finset.card_le_univ (active A))
  refine ⟨?_,(Nat.cast_le.mpr hm).trans h'⟩
  rw [show c₀/4 * 2 ^ b / b = c₀ * 2 ^ b / b / 4 by ring]; linarith

theorem depth4 (f : ℕ) (ε η c₀ C₀ : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hη : 0 < η) (hη' : η < 1) (hc : 0 < c₀) (hC : 0 < C₀) (q : ℕ) (hq : 2 ≤ q) :
    ∃ ζ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Masked b B 4 f, C.shape.WF → C.shape.GroupOrderLe q →
        C.shape.outputCost ≤ (1 - η) * 2 ^ b * Real.log 2 →
        (C.shape.wires : ℝ) ≤ ζ * 2 ^ b * b / Real.logb 2 b →
        C.corr ≤ Real.exp (-κ * ((2 : ℝ) ^ b) ^ (1 - ε)) := by
  obtain ⟨z,hz,k,hk,m,hm⟩ := Arity.depth4 f ε η (c₀/4) C₀ hε hε' hη hη' (by positivity) hC q hq
  obtain ⟨n,hn⟩ := eventually_atTop.mp (absorb (scale4_negligible (p := 1-ε)
    (by linarith) (by linarith)) hk hc)
  refine ⟨z,hz,k/2,by positivity,max m n,?_⟩
  intro b hb B hB hB' C hw ho hL hW
  refine le_trans (C.corr_le (Real.exp_pos _).le ?_) (hn b (le_of_max_le_right hb) B hB)
  intro A hA X
  obtain ⟨hl,hu⟩ := balance hB hB' hA
  exact hm b (le_of_max_le_left hb) _ hl hu (C.restrict A X) (C.restrict_wf A X hw)
    (C.restrict_order A X ho) ((C.restrict_charges A X).2.1.trans_le hL) hW

theorem depth5 (f : ℕ) (ε η c₀ C₀ : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hη : 0 < η) (hη' : η < 1) (hc : 0 < c₀) (hC : 0 < C₀) (q : ℕ) (hq : 2 ≤ q) :
    ∃ ζ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Masked b B 5 f, C.shape.WF → C.shape.GroupOrderLe q →
        C.shape.outputCost ≤ (1 - η) * 2 ^ b * Real.log 2 →
        (C.shape.wires : ℝ) ≤ ζ * 2 ^ b * Real.logb 2 b →
        C.corr ≤ Real.exp (-κ * 2 ^ b / (2 : ℝ) ^ ((b : ℝ) ^ ε)) := by
  obtain ⟨z,hz,k,hk,m,hm⟩ := Arity.depth5 f ε η (c₀/4) C₀ hε hε' hη hη' (by positivity) hC q hq
  obtain ⟨n,hn⟩ := eventually_atTop.mp (absorb (scale5_negligible hε hε') hk hc)
  refine ⟨z,hz,k/2,by positivity,max m n,?_⟩
  intro b hb B hB hB' C hw ho hL hW
  rw [mul_div_assoc]
  refine le_trans (C.corr_le (Real.exp_pos _).le ?_) (hn b (le_of_max_le_right hb) B hB)
  intro A hA X
  obtain ⟨hl,hu⟩ := balance hB hB' hA
  unfold scale5; rw [← mul_div_assoc]
  exact hm b (le_of_max_le_left hb) _ hl hu (C.restrict A X) (C.restrict_wf A X hw)
    (C.restrict_order A X ho) ((C.restrict_charges A X).2.1.trans_le hL) hW

#print axioms depth4
#print axioms depth5
end
end SelectiveLookup.ActiveMask
