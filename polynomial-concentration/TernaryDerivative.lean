module

public import JumpModal
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace JumpCharge
open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Product restriction law. The independent full sign vector supplies the pins;
for a restriction statistic its values on `H` are ignored. -/
def ternaryMean (f : Finset I → Cube I → ℝ) (a : ℝ) : ℝ :=
  ∑ H : Finset I, a ^ H.card * (1 - a) ^ (Fintype.card I - H.card) * (𝔼 z, f H z)

/-- Count the edges of the subset lattice from either endpoint. -/
private theorem sum_live_edges (g : Finset I → I → ℝ) :
    (∑ H : Finset I, ∑ i ∈ H, g H i) = ∑ K : Finset I, ∑ i ∈ Kᶜ, g (insert i K) i := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1, p.2⟩)
    (by simp) (by simp) ?_ ?_ ?_
  · rintro ⟨H,i⟩ h
    simp only [mem_sigma, mem_univ, true_and] at h
    simp [insert_erase h]
  · rintro ⟨K,i⟩ h
    simp only [mem_sigma, mem_univ, true_and, mem_compl] at h
    simp [erase_insert h]
  · rintro ⟨H,i⟩ h
    simp only [mem_sigma, mem_univ, true_and] at h
    simp [insert_erase h]

private theorem mask_deriv (a c : ℝ) (m n : ℕ) :
    HasDerivAt (fun t : ℝ => t ^ m * (1 - t) ^ n * c)
      ((m * a ^ (m - 1) * (1 - a) ^ n - n * a ^ m * (1 - a) ^ (n - 1)) * c) a := by
  have h := hasDerivAt_id' a
  convert ((h.pow m).mul ((h.const_sub 1).pow n)).mul_const c using 1
  simp only [Pi.pow_apply]
  ring

theorem differentiable_ternaryMean (f : Finset I → Cube I → ℝ) :
    Differentiable ℝ (ternaryMean f) := by
  intro a
  exact (HasDerivAt.fun_sum (u := univ) fun H _ =>
    mask_deriv a (𝔼 z, f H z) H.card (Fintype.card I - H.card)).differentiableAt

/-- No division by a rate: the polynomial identity includes both endpoints. -/
theorem mul_deriv_ternaryMean (f : Finset I → Cube I → ℝ) (a : ℝ) :
    a * deriv (ternaryMean f) a =
      ternaryMean (fun H z => ∑ i ∈ H, (f H z - f (H.erase i) z)) a := by
  have hd := HasDerivAt.fun_sum (u := (univ : Finset (Finset I))) fun H _ =>
    mask_deriv a (𝔼 z, f H z) H.card (Fintype.card I - H.card)
  unfold ternaryMean
  rw [hd.deriv, mul_sum]
  simp only [expect_sum_comm, expect_sub_distrib, sum_sub_distrib, mul_sub, sub_mul, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro H _
    rw [sum_const, nsmul_eq_mul]
    cases H.card with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, pow_succ a]; ring
  · rw [sum_live_edges (fun H i => a ^ H.card * (1 - a) ^ (Fintype.card I - H.card) *
        (𝔼 z, f (H.erase i) z))]
    apply sum_congr rfl
    intro K _
    have he : (∑ i ∈ Kᶜ, a ^ (insert i K).card * (1 - a) ^
        (Fintype.card I - (insert i K).card) * (𝔼 z, f ((insert i K).erase i) z)) =
        ∑ _i ∈ Kᶜ, a ^ (K.card + 1) * (1 - a) ^ (Fintype.card I - K.card - 1) *
          (𝔼 z, f K z) := by
      apply sum_congr rfl
      intro i hi
      rw [card_insert_of_notMem (mem_compl.mp hi), erase_insert (mem_compl.mp hi), Nat.sub_sub]
    rw [he, sum_const, nsmul_eq_mul, card_compl, pow_succ]
    ring

private theorem expect_fair_pin (g : Cube I → ℝ) (i : I) :
    (𝔼 z, g z) = 𝔼 z, (g (Function.update z i true) + g (Function.update z i false)) / 2 := by
  let flip : Cube I → Cube I := fun z => Function.update z i (!z i)
  have hinv : Function.Involutive flip := by
    intro z
    simp [flip]
  have he : (𝔼 z, g (flip z)) = 𝔼 z, g z := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
    exact congrArg (fun s : ℝ => s / (univ : Finset (Cube I)).card) (Equiv.sum_comp hinv.toPerm g)
  have hp (z : Cube I) : g (Function.update z i true) + g (Function.update z i false) =
      g z + g (flip z) := by
    unfold flip
    cases h : z i <;> simp [← h, add_comm] <;> rw [h] <;> rfl
  simp only [hp, ← expect_div, expect_add_distrib, he]
  ring

/-- Fair two-pin form. Even for tests reading the unused live signs, averaging
also over those signs suffices, so no invariance hypothesis is needed. -/
theorem mul_deriv_ternaryMean_fair (f : Finset I → Cube I → ℝ) (a : ℝ) :
    a * deriv (ternaryMean f) a = ternaryMean (fun H z => ∑ i ∈ H,
      (f H z - (f (H.erase i) (Function.update z i true) +
        f (H.erase i) (Function.update z i false)) / 2)) a := by
  rw [mul_deriv_ternaryMean]
  unfold ternaryMean
  apply sum_congr rfl
  intro H _
  congr 1
  rw [expect_sum_comm, expect_sum_comm]
  apply sum_congr rfl
  intro i _
  rw [expect_sub_distrib, expect_sub_distrib, expect_fair_pin (f (H.erase i)) i]

end JumpCharge
