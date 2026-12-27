module

public import Thm7_InterpolationGain
public import Thm7_InterpolationFrac

/-! # Theorem 7: intermediate output budgets and bounded reach -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Thm7 Thm7.Interpolation

universe uG

/-- A bounded number of distinct U-to-V neighbors suffices for the full fractional saving. -/
theorem theorem7Depth5ReachFrac (Cw η c₀ C₀ : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (q : ℕ) (_hq : 2 ≤ q) (d₁ : ℕ) :
    ∃ c > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ (G : Type uG) [AddCommGroup G] (u : Addr b B → G) (v : (Word b → Bool) → G)
        (Cf : G → Circuit b B 5) (w : G),
        (Cf w).WF → (Cf w).GroupOrderLe q → BoundedReach (Cf w) d₁ →
        ((Cf w).wires : ℝ) ≤ Cw * 2 ^ b →
        (Cf w).outputCost ≤ (1 - η) * 2 ^ b * Real.log 2 →
        term u v (Cf w) w ≤ min (prob u v w) (Real.exp (-c * B)) := by
  obtain ⟨c,hc,b₀,h⟩ := reach_fractional.{uG} Cw η c₀ C₀ hη hη1 hc₀ hC₀ q d₁
  exact ⟨c,hc,b₀,fun b hb B h1 h2 G _ u v Cf w => h b hb B h1 h2 G u v (Cf w) w⟩

/-- Both depths, with one constant uniform over all valid output prices L,
including L = 0. The same bound holds if L is only an upper bound on the price. -/
theorem theorem7Interpolation (Cw η c₀ C₀ : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (q : ℕ) (hq : 2 ≤ q) (d₁ : ℕ) :
    ∃ c > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ (G : Type uG) [AddCommGroup G] (u : Addr b B → G) (v : (Word b → Bool) → G)
        (d : ℕ) (Cf : G → Circuit b B d) (w : G),
        (Cf w).WF → (Cf w).GroupOrderLe q →
        (d = 4 ∨ d = 5 ∧ BoundedReach (Cf w) d₁) → ((Cf w).wires : ℝ) ≤ Cw * 2 ^ b →
        ∀ L : ℝ, (Cf w).outputCost ≤ L → L ≤ (1 - η) * 2 ^ b * Real.log 2 →
          term u v (Cf w) w ≤ min (prob u v w)
            (Real.exp (-c * B * (1 + Real.log (1 + 2 ^ b / (L + B))))) := by
  obtain ⟨f₄,hf₄,b₄,h₄⟩ := theorem7Depth4Frac.{uG} Cw η c₀ C₀ hη hη1 hc₀ hC₀ q hq
  obtain ⟨f₅,hf₅,b₅,h₅⟩ := theorem7Depth5ReachFrac.{uG} Cw η c₀ C₀ hη hη1 hc₀ hC₀ q hq d₁
  obtain ⟨g₄,hg₄,t₄,ht₄,m₄,k₄⟩ := high_gain.{uG} 4 d₁ Cw c₀ C₀ hc₀ hC₀ q
  obtain ⟨g₅,hg₅,t₅,ht₅,m₅,k₅⟩ := high_gain.{uG} 5 d₁ Cw c₀ C₀ hc₀ hC₀ q
  let c := min (min (f₄/t₄) (f₅/t₅)) (min g₄ g₅)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,max (max b₄ b₅) (max m₄ m₅),?_⟩
  intro b hb B h1 h2 G _ u v d Cf w hw hg hs hW L hL hηL
  have hL0 : 0 ≤ L := by
    refine le_trans ?_ hL
    unfold Circuit.outputCost
    split <;> first | exact le_rfl | exact Real.log_nonneg (by simp)
  let z := gain b B L
  have hz : 0 ≤ z := by
    unfold z gain
    exact add_nonneg zero_le_one (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have glue {a g t x p : ℝ} (ht : 0 < t) (hca : c ≤ a/t) (hcg : c ≤ g)
      (hf : x ≤ min p (Real.exp (-a * B)))
      (hk : t ≤ z → x ≤ min p (Real.exp (-g * B * z))) :
      x ≤ min p (Real.exp (-c * B * z)) := by
    rcases le_total t z with h | h
    · refine (hk h).trans (min_le_min_left _ (Real.exp_le_exp.mpr ?_))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hcg) (by positivity)) hz
    · have hcz := (mul_le_mul_of_nonneg_left h hc.le).trans ((le_div_iff₀ ht).mp hca)
      refine hf.trans (min_le_min_left _ (Real.exp_le_exp.mpr ?_))
      linarith only [mul_le_mul_of_nonneg_right hcz (Nat.cast_nonneg (α := ℝ) B)]
  rcases hs with rfl | ⟨rfl,hr⟩
  · exact glue ht₄ ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _))
      (h₄ b (by omega) B h1 h2 G u v Cf w hw hg hW (hL.trans hηL))
      (k₄ b (by omega) B h1 h2 G u v (Cf w) w hw hg (Or.inl rfl) hW L hL0 hL)
  · exact glue ht₅ ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
      (h₅ b (by omega) B h1 h2 G u v Cf w hw hg hr hW (hL.trans hηL))
      (k₅ b (by omega) B h1 h2 G u v (Cf w) w hw hg (Or.inr ⟨rfl,hr⟩) hW L hL0 hL)

end SelectiveLookup

#print axioms SelectiveLookup.theorem7Depth5ReachFrac
#print axioms SelectiveLookup.theorem7Interpolation
