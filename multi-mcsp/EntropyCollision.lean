module

public import EntropyTail

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Series
open Finset Classical Filter

attribute [local instance] decision

private lemma collision_of_tail {X U : Type} [Fintype U] {A : Finset X} {s : ℕ}
    {α ε δ : ℝ} (ha : 0 < α) (he : 0 < ε) (hd : 0 < δ)
    (large : -Real.log α / (ε/2) < (s : ℝ)) (ne : A.Nonempty)
    (tail : Tail A s s δ 0 (1-Real.log 2-ε) (ε/2)) (enc : X → Table U)
    (width : ((Fintype.card U+1:ℕ):ℝ) ≤ δ*s)
    (half : α*(A.card:ℝ) ≤ (#{x ∈ A | Fits {enc x} s}:ℝ)) :
    ∃ g, Real.exp ((1-Real.log 2-ε)*s) ≤ (#{x ∈ A | enc x = g}:ℝ) := by
  by_contra! h
  have bound := tail U enc width fun g =>
    (h g).le.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  have pos : (0:ℝ) < A.card := Nat.cast_pos.mpr ne.card_pos
  have contra := ((le_div_iff₀ pos).mpr half).trans bound
  rw [← Real.log_le_iff_le_exp ha] at contra
  linarith only [contra,(div_lt_iff₀ (half_pos he)).mp large]

/-- A fixed positive fraction affordable at s requires exponential
    collisions on this same family, for every choice of α and ε. -/
theorem collision {F : ℕ → Family} (opt : Optimal F) {α ε : ℝ} (ha : 0 < α) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in atTop, ∀ (U : Type) [Fintype U]
      (enc : Finset (Table (Fin ((F s).d+1))) → Table U),
      ((Fintype.card U+1:ℕ):ℝ) ≤ δ*s →
      α*((F s).sets.card:ℝ) ≤ (#{T ∈ (F s).sets | Fits {enc T} s}:ℝ) →
      ∃ g, Real.exp ((1-Real.log 2-ε)*s) ≤ (#{T ∈ (F s).sets | enc T = g}:ℝ) := by
  obtain ⟨δ,hd,tail⟩ := presentation_tail opt 0 (half_pos he)
  have lim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨δ,hd,?_⟩
  filter_upwards [opt 1 zero_lt_one,tail,lim.eventually_gt_atTop (-Real.log α / (ε/2))]
    with s ok price large
  intro U inst enc width half
  have cost := price (F s).sets rfl (1-Real.log 2-ε)
  rw [show budget 0 s = s by simp [budget]] at cost
  exact collision_of_tail ha he hd large ok.1 cost enc width half

end Multi.UnorderedGap.Series
