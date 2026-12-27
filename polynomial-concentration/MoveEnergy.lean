module

public import RationalIntegration

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge SpectralThinning TransportPin
open scoped BigOperators RealInnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem fresh (B : Finset I) (f : Cube I → ℝ) :
    (𝔼 z, 𝔼 w, f (overwrite z B w)) = 𝔼 z, f z := by
  let swap : Cube I × Cube I → Cube I × Cube I := fun p =>
    (overwrite p.1 B p.2, overwrite p.2 B p.1)
  have hs : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ B <;> simp [swap, overwrite, hi]
  have he := Equiv.sum_comp hs.toPerm (fun p => f p.1)
  change (∑ p : Cube I × Cube I, f (overwrite p.1 B p.2)) = (∑ p : Cube I × Cube I, f p.1) at he
  simp only [Fintype.sum_prod_type] at he
  calc
    _ = 𝔼 z, 𝔼 _w : Cube I, f z := by simp only [expect_eq_sum_div_card, ← sum_div, he]
    _ = _ := by simp only [expect_const univ_nonempty]

omit [Fintype I] in
theorem toggle_live {H : Finset I} {i : I} (hi : i ∈ H) (x z : Cube I) :
    toggle i (overwrite x H z) = overwrite x H (toggle i z) := by
  funext j
  by_cases h : j = i <;> simp [toggle, overwrite, h, hi]

variable {E : Type*} [NormedAddCommGroup E]

def edges (P : Cube I → E) (H : Finset I) (z : Cube I) : ℝ :=
  ∑ i ∈ H, ‖P z - P (toggle i z)‖ ^ 2

def localSum (P : Cube I → E) (H : Finset I) (z : Cube I) : ℝ := ∑ i ∈ H, detector P i z

omit [Fintype I] in
theorem local_nonneg (P : Cube I → E) (H : Finset I) (z : Cube I) : 0 ≤ localSum P H z :=
  sum_nonneg fun _ _ => D_nonneg _ _

omit [Fintype I] in
theorem local_pay (P : Cube I → E) (H : Finset I) (z : Cube I) :
    ‖P z‖ ^ 2 * min 1 (localSum P H z) ≤ edges P H z := by
  refine (mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg _)).trans ?_
  rw [localSum, mul_sum]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
    (D_nonneg _ _)).trans_eq (D_cancel _ _)

variable [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ}

theorem synth_energy (c : Finset I → E) :
    (𝔼 x, ‖∑ S, walsh S x • c S‖ ^ 2) = ∑ S, ‖c S‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, expect_sum_comm, ← expect_mul,
    walsh_pair, ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, ite_true]

theorem dirichlet (P : Cube I → E) :
    (𝔼 z, edges P univ z) = ∑ S, ‖TransportPin.coeff P S‖ ^ 2 * (4 * S.card) := by
  have hf (i : I) (z : Cube I) : P z - P (toggle i z) =
      ∑ S, walsh S z • (if i ∈ S then (2 : ℝ) • TransportPin.coeff P S else 0) := by
    conv_lhs => rw [← RationalWalsh.inversion P z, ← RationalWalsh.inversion P (toggle i z),
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    rw [walsh_toggle]
    change walsh S z • TransportPin.coeff P S - _ • TransportPin.coeff P S = _
    split <;> simp [two_smul, sub_eq_add_neg]
  unfold edges
  rw [expect_sum_comm]
  simp only [hf, synth_energy]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp [apply_ite norm, norm_smul, ite_pow]
  ring

theorem live_edges (P : Cube I → E) (x : Cube I) (H : Finset I) :
    (𝔼 z, edges P H (overwrite x H z)) =
      ∑ S, ‖conditional P H x S‖ ^ 2 * (4 * S.card) := by
  refine Eq.trans ?_ (dirichlet (fun z => P (overwrite x H z)))
  apply expect_congr rfl
  intro z _
  unfold edges
  refine Eq.trans (sum_congr rfl fun i hi => by rw [toggle_live hi]) ?_
  apply sum_subset (subset_univ H)
  intro i _ hi
  have h : overwrite x H (toggle i z) = overwrite x H z := by
    funext j
    by_cases hj : j = i <;> simp [overwrite, toggle, hj, hi]
  simp [h]

theorem variance_spectrum (P : Cube I → E) (x : Cube I) (H : Finset I) :
    liveSigma P x H ^ 2 = ∑ S, if S = ∅ then 0 else ‖conditional P H x S‖ ^ 2 := by
  have h := live_second_moment P x H 0
  simp only [sub_zero, ← RationalWalsh.parseval (fun z => P (overwrite x H z))] at h
  have he : conditional P H x ∅ = liveMean P x H := by
    simp [conditional, TransportPin.coeff, walsh, liveMean]
  apply add_right_cancel (b := ‖liveMean P x H‖ ^ 2)
  rw [← h, ← he]
  change (∑ S, ‖conditional P H x S‖ ^ 2) = _
  rw [← sum_erase_add _ _ (mem_univ (∅ : Finset I)),
    ← sum_erase_add _ (fun S => if S = ∅ then (0 : ℝ) else ‖conditional P H x S‖ ^ 2)
      (mem_univ (∅ : Finset I))]
  simp only [ite_true, add_zero]
  exact congrArg (· + _) (sum_congr rfl fun S hS => (ite_eq_right (mem_erase.mp hS).1).symm)

theorem poincare (P : Cube I → E) (x : Cube I) (H : Finset I) :
    4 * liveSigma P x H ^ 2 ≤ 𝔼 z, edges P H (overwrite x H z) := by
  rw [variance_spectrum, live_edges, mul_sum]
  apply sum_le_sum
  intro S _
  split
  · rw [mul_zero]; positivity
  · rename_i hs
    have h : (1 : ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖conditional P H x S‖)]

theorem spectrum_pay (hp : Poly univ d P) (x : Cube I) (H : Finset I) {v : ℝ} (hv : 0 ≤ v) :
    v * (𝔼 z, edges P H (overwrite x H z)) ≤
    4 * raw H (energy (conditional P H x)) (gen v) := by
  rw [live_edges, raw, mul_sum, mul_sum]
  have hs : H.powerset ⊆ (univ : Finset (Finset I)) := subset_univ _
  rw [← sum_subset hs (f := fun S => v * (‖conditional P H x S‖ ^ 2 * (4 * S.card))) (by
    intro S _ hn; simp [conditional_support hp H x (mt mem_powerset.mpr hn)])]
  apply sum_le_sum
  intro S _
  have h : (S.card : ℝ) * v ≤ gen v S.card := by
    unfold gen
    linarith [one_add_mul_le_pow (show -2 ≤ v by linarith) S.card]
  unfold energy
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ‖conditional P H x S‖)]

end Move
#print axioms Move.spectrum_pay
#print axioms Move.poincare
