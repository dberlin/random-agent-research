module

public import AllJumpSets

@[expose] public section
noncomputable section
namespace AllJump
open Finset JumpCharge SpectralThinning Move TransportPin
open scoped BigOperators

variable {I E : Type*} [DecidableEq I] [NormedAddCommGroup E]

theorem flip_empty (x : Cube I) : Move.flip x ∅ = x := by
  funext i; simp [Move.flip, overwrite]

theorem walsh_flip (S B : Finset I) (x : Cube I) :
    walsh S (Move.flip x B) = walsh S x * (1+(-2 : ℝ)) ^ (B ∩ S).card := by
  induction B using Finset.induction_on with
  | empty => simp [flip_empty]
  | insert i B hi ih =>
    have he : Move.flip x (insert i B) = toggle i (Move.flip x B) := by
      funext j; by_cases h : j = i <;> simp [h, toggle, Move.flip, overwrite, hi]
    rw [he, walsh_toggle, ih]
    by_cases hs : i ∈ S
    · rw [ite_eq_left hs, insert_inter_of_mem hs, card_insert_of_notMem (by simp [hi]), pow_succ]
      ring
    · rw [ite_eq_right hs, insert_inter_of_notMem hs]

variable [Fintype I] [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ}

/-- Coefficients in the indicators of the flipped set, including the constant term. -/
def term (P : Cube I → E) (x : Cube I) (T : Finset I) : E :=
  ∑ S, walsh S x • ((if T ⊆ S then (-2 : ℝ)^T.card else 0) • TransportPin.coeff P S)

theorem expand (P : Cube I → E) (x : Cube I) (B : Finset I) :
    (∑ T ∈ B.powerset, term P x T) = P (Move.flip x B) := by
  unfold term
  rw [sum_comm, ← RationalWalsh.inversion P (Move.flip x B)]
  apply sum_congr rfl
  intro S _
  rw [← smul_sum, ← sum_smul, subsets, walsh_flip, mul_smul]
  rfl

theorem constant (P : Cube I → E) (x : Cube I) : term P x ∅ = P x := by
  simpa [flip_empty] using expand P x ∅

def amp (P : Cube I → E) (x : Cube I) (T : Finset I) : ℝ :=
  if T = ∅ then 0 else ‖term P x T‖

theorem jump_le (P : Cube I → E) (x : Cube I) (B : Finset I) :
    ‖P (Move.flip x B) - P x‖ ≤ ∑ T ∈ B.powerset, amp P x T := by
  rw [← expand P x B, ← constant P x, ← sum_erase_eq_sub (mem_powerset.mpr (empty_subset B)),
    ← sum_erase_add B.powerset (amp P x) (mem_powerset.mpr (empty_subset B))]
  simp only [amp, ite_true, add_zero]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun T hT => (ite_eq_right (mem_erase.mp hT).1).symm

theorem restrict_term (P : Cube I → E) (x y : Cube I) (H : Finset I)
    {T : Finset I} (hT : T ⊆ H) :
    term P (overwrite x H y) T = term (fun z => P (overwrite x H z)) y T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have he : Move.flip (overwrite x H y) T = overwrite x H (Move.flip y T) := by
      funext i
      by_cases hi : i ∈ T
      · simp [Move.flip, overwrite, hi, hT hi]
      · simp [Move.flip, overwrite, hi]
    have eq := (expand P (overwrite x H y) T).trans ((congrArg P he).trans
      (expand (fun z => P (overwrite x H z)) y T).symm)
    rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl T)),
      ← sum_erase_add _ (term (fun z => P (overwrite x H z)) y) (mem_powerset.mpr (Subset.refl T))] at eq
    have hv (R : Finset I) (hr : R ∈ T.powerset.erase T) :
        term P (overwrite x H y) R = term (fun z => P (overwrite x H z)) y R := by
      have hs := mem_powerset.mp (mem_erase.mp hr).2
      exact ih R (Finset.ssubset_iff_subset_ne.mpr ⟨hs,(mem_erase.mp hr).1⟩) (hs.trans hT)
    rw [sum_congr rfl hv] at eq
    exact add_left_cancel eq

def Z (P : Cube I → E) (V : Finset I) (x : Cube I) :=
  ∑ T ∈ V.powerset, (amp P x T)^2

theorem energy_term (P : Cube I → E) (T : Finset I) :
    (𝔼 x, ‖term P x T‖^2) = ∑ S, (if T ⊆ S then (4 : ℝ)^T.card else 0) * ‖TransportPin.coeff P S‖^2 := by
  unfold term
  rw [synth_energy]
  apply sum_congr rfl
  intro S _
  split
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm T.card, pow_mul]
    norm_num
  · simp

/-- Exact live expectation, before any capping or division by mass. -/
theorem live_energy (hp : Poly univ d P) (H : Finset I) (x : Cube I) :
    (𝔼 z, Z P H (overwrite x H z)) = raw H (energy (conditional P H x)) (gen 4) := by
  let Q := fun z => P (overwrite x H z)
  have eq (y : Cube I) : Z P H (overwrite x H y) + ‖Q y‖^2 =
      ∑ T ∈ H.powerset, ‖term Q y T‖^2 := by
    rw [Z, ← sum_erase_add _ _ (mem_powerset.mpr (empty_subset H)),
      ← sum_erase_add _ (fun T => ‖term Q y T‖^2) (mem_powerset.mpr (empty_subset H))]
    simp only [amp, ite_true, zero_pow (by decide : 2 ≠ 0), add_zero, constant]
    congr 1
    apply sum_congr rfl
    intro T hT
    rw [ite_eq_right (mem_erase.mp hT).1, restrict_term P x y H (mem_powerset.mp (mem_erase.mp hT).2)]
  have he := expect_congr (s := univ) rfl (fun y _ => eq y)
  rw [expect_add_distrib, expect_sum_comm] at he
  simp only [energy_term] at he
  rw [sum_comm] at he
  change (𝔼 z, Z P H (overwrite x H z)) + (𝔼 z, ‖P (overwrite x H z)‖^2) = _ at he
  rw [← conditional_mass hp] at he
  apply add_right_cancel (b := mass H (energy (conditional P H x)))
  rw [he, raw, mass, ← sum_add_distrib]
  symm
  refine Eq.trans ?_ (sum_subset (subset_univ H.powerset) (fun S _ hn => by
    change (∑ T ∈ H.powerset, _ * ‖conditional P H x S‖^2) = 0
    simp [conditional_support hp H x (mt mem_powerset.mpr hn)]))
  apply sum_congr rfl
  intro S hS
  rw [← sum_mul, subsets, inter_eq_right.mpr (mem_powerset.mp hS)]
  change ‖conditional P H x S‖^2 * gen 4 S.card + ‖conditional P H x S‖^2 =
    _ * ‖conditional P H x S‖^2
  unfold gen; ring

end AllJump
#check AllJump.live_energy
#print axioms AllJump.live_energy
#print axioms AllJump.jump_le
