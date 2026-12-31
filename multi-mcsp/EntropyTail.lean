module

public import EntropyBounds

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Series
open Finset Classical Filter

local instance decision {D : Type} : DecidableEq (Table D) := inferInstance

/-- The test is meaningful on any presentation of the same cardinality,
    in particular after the injective operation of appending a graph. -/
def Tail {α : Type} (A : Finset α) (s t : ℕ) (δ c ρ ε : ℝ) :=
  ∀ (U : Type) [Fintype U] (enc : α → Table U),
    ((Fintype.card U + 1:ℕ):ℝ) ≤ δ*s →
    (∀ g, (#{x ∈ A | enc x = g}:ℝ) ≤ Real.exp (ρ*s+δ*s)) →
    (#{x ∈ A | Fits {enc x} t}:ℝ) / A.card ≤ Real.exp (-(1-Real.log 2-c-ρ)*s + ε*s)

/-- The size and arity cutoffs are uniform also in the fibre exponent ρ.
    The source F is fixed *before* c, ε, the choice of presentation and ρ. -/
theorem presentation_tail {F : ℕ → Family} (opt : Optimal F) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s : ℕ in atTop, ∀ {α : Type} (A : Finset α),
      A.card = (F s).sets.card → ∀ ρ, Tail A s (budget c s) δ c ρ ε := by
  have hp : 0 < ε/3 := by positivity
  obtain ⟨u,hu,count⟩ := scalar_upper c hp
  let δ := min u (ε/3)
  refine ⟨δ,lt_min hu hp,?_⟩
  filter_upwards [opt _ hp,count] with s source cap
  intro α A same ρ U inst enc width fibres
  have pos : (0:ℝ) < A.card := by rw [same]; exact Nat.cast_pos.mpr source.1.card_pos
  have sn := Nat.cast_nonneg (α := ℝ) s
  have scalar := cap U (width.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) sn))
  let cheap := univ.filter fun g : Table U => Fits {g} (budget c s)
  have ne : cheap.Nonempty :=
    ⟨guard U,mem_filter.mpr ⟨mem_univ _,[],.nil,Nat.zero_le _,
      fun g hg => by rw [mem_singleton.mp hg]; exact .inl (.inl rfl)⟩⟩
  have cost := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr ne.card_pos)).mp scalar
  have low : entropy s - ε/3*s ≤ Real.log (A.card:ℝ) := by rw [same]; exact source.2.2.2
  have log4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  rw [div_le_iff₀ pos]
  refine (cheap_unordered_le A enc (budget c s) _ fibres).trans ?_
  refine (mul_le_mul_of_nonneg_right cost (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_log pos,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have small := mul_le_mul_of_nonneg_right (show δ ≤ ε/3 from min_le_right _ _) sn
  unfold entropy at low
  rw [log4]
  linarith only [small,low]

/-- Theorem 10 with a single sequence of monotone all-gates families,
    independent of every lower-order error, arity restriction and encoding. -/
theorem fixed_sequence : ∃ F : ℕ → Family,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, Attains s ε (F s) ∧ scale s ≤ (((F s).d+2:ℕ):ℝ) ∧
      Real.log ((F s).sets.card:ℝ) ≤ entropy s + ε*s) ∧
    (∀ c ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in atTop,
      ∀ ρ, Tail (F s).sets s (budget c s) δ c ρ ε) := by
  obtain ⟨F,opt⟩ := one_family
  refine ⟨F,fun _ e => entropy_window opt e,fun c _ e => ?_⟩
  obtain ⟨δ,hd,tail⟩ := presentation_tail opt c e
  exact ⟨δ,hd,tail.mono fun s h => h (F s).sets rfl⟩

end Multi.UnorderedGap.Series
