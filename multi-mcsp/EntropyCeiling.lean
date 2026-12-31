module

public import EntropyTail

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Series
open Finset Classical Filter

attribute [local instance] decision

/-- The upper half of Theorem 10 for all arities d=o(s), with no
    dependence on the selected family. Empty domains of sets are allowed. -/
theorem all_arities {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s : ℕ in atTop, ∀ (D : Type) [Fintype D],
      ((Fintype.card D+1:ℕ):ℝ) ≤ δ*s →
      (#{T : Finset (Table D) | AllGatesSet T s}:ℝ) ≤ Real.exp (entropy s + ε*s) := by
  let η := min (ε/10) (1/2)
  have pos : 0 < η := by unfold η; positivity
  have small : η ≤ 1 := (min_le_right _ _).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have fee : 10*η ≤ ε := by linarith [show η ≤ ε/10 from min_le_left _ _]
  have lim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨η^2,by positivity,?_⟩
  filter_upwards [lim.eventually_ge_atTop (1/η/η),eventually_ge_atTop 1] with s room hs
  intro D inst arity
  let A := univ.filter fun T : Finset (Table D) => AllGatesSet T s
  change (A.card:ℝ) ≤ _
  by_cases ne : A.Nonempty
  · have d : (1:ℝ) ≤ ((Fintype.card D+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
    have sp : (1:ℝ) ≤ s := Nat.one_le_cast.mpr hs
    have room' : 1/η ≤ η*s := ((div_le_iff₀ pos).mp room).trans_eq (mul_comm _ _)
    have main := (remainder pos small room' sp (by linarith) d arity).1
    have log := Real.log_le_sub_one_of_pos (show 0 < η*(s:ℝ) by positivity)
    rw [Real.log_mul pos.ne' (show (s:ℝ) ≠ 0 by linarith)] at log
    have inv := Real.log_le_sub_one_of_pos (one_div_pos.mpr pos)
    rw [one_div,Real.log_inv] at inv
    rw [one_div] at room'
    rw [← Real.log_le_iff_le_exp (Nat.cast_pos.mpr ne.card_pos)]
    refine (allGates_count_log hs ne).trans ?_
    dsimp only [entropy]
    linarith only [main,log,inv,room',mul_pos pos (show (0:ℝ) < s by linarith),
      mul_le_mul_of_nonneg_right fee (Nat.cast_nonneg (α := ℝ) s)]
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le

/-- Specialization to injective presentations, valid both before and
    after appending a fixed graph. -/
theorem Tail.lossless {α : Type} {A : Finset α} {s t : ℕ} {δ c ε : ℝ} (hd : 0 < δ)
    (h : Tail A s t δ c 0 ε) {U : Type} [Fintype U] {enc : α → Table U}
    (width : ((Fintype.card U+1:ℕ):ℝ) ≤ δ*s) (inj : Set.InjOn enc A) :
    (#{x ∈ A | Fits {enc x} t}:ℝ) / A.card ≤ Real.exp (-(1-Real.log 2-c-ε)*s) := by
  have cost (g : Table U) : (#{x ∈ A | enc x = g}:ℝ) ≤ Real.exp (0*s+δ*s) := by
    have one : #{x ∈ A | enc x = g} ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨ax,ex⟩ := mem_filter.mp hx
      obtain ⟨ay,ey⟩ := mem_filter.mp hy
      exact inj ax ay (ex.trans ey.symm)
    exact (Nat.cast_le_one.mpr one).trans (Real.one_le_exp_iff.mpr (by positivity))
  exact (h U enc width cost).trans_eq (congrArg Real.exp (by ring))

end Multi.UnorderedGap.Series
