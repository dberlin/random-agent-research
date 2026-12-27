module

public import ActiveMaskBounds
public import ArityReach

/-! # Theorem 2 with independent fair masks

Choose `a < p < c` (or `a < p < 1`). A correlation of `exp (-M^a)`
forces some balanced slice to have correlation at least `exp (-M^p)`.
Neither the graph nor any price changes when passing to that slice. -/
set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.ActiveMask
open Filter
noncomputable section

theorem balanced_slice {a p c₀ C₀ : ℝ} (ha : 0 < a) (hap : a < p) (hp : p < 1)
    (hc : 0 < c₀) : ∀ᶠ b : ℕ in atTop, ∀ B : ℕ, c₀ * 2 ^ b / b ≤ B →
      (B : ℝ) ≤ C₀ * 2 ^ b / b → ∀ {d f : ℕ} (C : Masked b B d f),
      Real.exp (-scale4 a b) ≤ C.corr → ∃ A : Fin B → Bool, ∃ X : Addr b B,
        c₀/4 * 2 ^ b / b ≤ (active A).card ∧ ((active A).card : ℝ) ≤ C₀ * 2 ^ b / b ∧
        Real.exp (-scale4 p b) ≤ (C.restrict A X).corr := by
  filter_upwards [split_power ha hap hp hc] with b hb
  intro B hB hB' d f C hρ
  by_contra! h
  apply (not_lt_of_ge hρ)
  refine lt_of_le_of_lt (C.corr_le (Real.exp_pos _).le ?_) (hb B hB)
  intro A hA X
  obtain ⟨hl,hu⟩ := balance hB hB' hA
  exact (h A X hl hu).le

theorem reach4 (f : ℕ) (a c c₀ C₀ : ℝ) (ha : 0 < a) (hac : a < c) (hc : c < 1)
    (h₀ : 0 < c₀) (h₁ : 0 < C₀) (q : ℕ) (hq : 2 ≤ q) :
    ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Masked b B 4 f, C.shape.WF → C.shape.GroupOrderLe q →
        C.shape.outputCost ≤ 1 / 32 * 2 ^ b → Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        κ * 2 ^ b * b ≤ (C.shape.outWires 0 : ℝ) *
          (b * ((2 : ℝ) ^ b) ^ (c - 1) + Real.log (1 + (reach C.shape 1 : ℝ) / 2 ^ b)) := by
  obtain ⟨p,hap,hpc⟩ := exists_between hac
  obtain ⟨k,hk,m,hm⟩ := Arity.reach4 f p c (c₀/4) C₀ (ha.trans hap) hpc hc (by positivity) h₁ q hq
  obtain ⟨n,hn⟩ := eventually_atTop.mp (balanced_slice (C₀ := C₀) ha hap (hpc.trans hc) h₀)
  refine ⟨k,hk,max m n,?_⟩
  intro b hb B hB hB' C hw ho hL hρ
  obtain ⟨A,X,hl,hu,h⟩ := hn b (le_of_max_le_right hb) B hB hB' C hρ
  exact hm b (le_of_max_le_left hb) _ hl hu (C.restrict A X) (C.restrict_wf A X hw)
    (C.restrict_order A X ho) ((C.restrict_charges A X).2.1.trans_le hL) h

theorem reach5 (f : ℕ) (a c₀ C₀ : ℝ) (ha : 0 < a) (ha' : a < 1)
    (h₀ : 0 < c₀) (h₁ : 0 < C₀) (q : ℕ) (hq : 2 ≤ q) :
    ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Masked b B 5 f, C.shape.WF → C.shape.GroupOrderLe q →
        C.shape.outputCost ≤ 1 / 32 * 2 ^ b → Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        κ * 2 ^ b * (1 + Real.logb 2 (1 + (b : ℝ) /
          (Real.logb 2 b + Real.logb 2 (1 + (reach C.shape 1 : ℝ) / 2 ^ b)))) ≤
          (C.shape.outWires 0 : ℝ) + (reach C.shape 2 : ℝ) := by
  obtain ⟨p,hap,hp⟩ := exists_between ha'
  obtain ⟨k,hk,m,hm⟩ := Arity.reach5 f p (c₀/4) C₀ (ha.trans hap) hp (by positivity) h₁ q hq
  obtain ⟨n,hn⟩ := eventually_atTop.mp (balanced_slice (C₀ := C₀) ha hap hp h₀)
  refine ⟨k,hk,max m n,?_⟩
  intro b hb B hB hB' C hw ho hL hρ
  obtain ⟨A,X,hl,hu,h⟩ := hn b (le_of_max_le_right hb) B hB hB' C hρ
  exact hm b (le_of_max_le_left hb) _ hl hu (C.restrict A X) (C.restrict_wf A X hw)
    (C.restrict_order A X ho) ((C.restrict_charges A X).2.1.trans_le hL) h

theorem linear (f : ℕ) (a c₀ C₀ : ℝ) (ha : 0 < a) (ha' : a < 1)
    (h₀ : 0 < c₀) (h₁ : 0 < C₀) (q : ℕ) (hq : 2 ≤ q) :
    ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ d : ℕ, d = 4 ∨ d = 5 → ∀ C : Masked b B d f, C.shape.WF → C.shape.GroupOrderLe q →
        C.shape.outputCost ≤ 1 / 32 * 2 ^ b → Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        κ * 2 ^ b ≤ (C.shape.outWires 0 : ℝ) := by
  obtain ⟨p,hap,hp⟩ := exists_between ha'
  obtain ⟨k,hk,m,hm⟩ := Arity.linear f p (c₀/4) C₀ (ha.trans hap) hp (by positivity) h₁ q hq
  obtain ⟨n,hn⟩ := eventually_atTop.mp (balanced_slice (C₀ := C₀) ha hap hp h₀)
  refine ⟨k,hk,max m n,?_⟩
  intro b hb B hB hB' d hd C hw ho hL hρ
  obtain ⟨A,X,hl,hu,h⟩ := hn b (le_of_max_le_right hb) B hB hB' C hρ
  exact hm b (le_of_max_le_left hb) _ hl hu d hd (C.restrict A X) (C.restrict_wf A X hw)
    (C.restrict_order A X ho) ((C.restrict_charges A X).2.1.trans_le hL) h

#print axioms Masked.restrict_eval
#print axioms Masked.restrict_charges
#print axioms average
#print axioms positive_predictor
#print axioms positive_spec
#print axioms tail_exact
#print axioms tail
#print axioms reach4
#print axioms reach5
#print axioms linear
end
end SelectiveLookup.ActiveMask
