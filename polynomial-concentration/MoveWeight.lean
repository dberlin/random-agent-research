module

public import MoveEnergy

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge SpectralThinning TransportPin
open scoped BigOperators RealInnerProductSpace

variable {I : Type*} [DecidableEq I] {t p q a : ℝ}

omit [DecidableEq I] in
theorem split_sum {J : Type*} [Fintype J] (H : Finset I) (t : ℝ) (f : Finset I → J → ℝ) :
    splitAvg H t (fun G => ∑ j, f G j) = ∑ j, splitAvg H t (fun G => f G j) := by
  simp only [splitAvg, mul_sum]; rw [sum_comm]

omit [DecidableEq I] in
theorem split_ex {J : Type*} [Fintype J] (H : Finset I) (t : ℝ) (f : Finset I → J → ℝ) :
    splitAvg H t (fun G => 𝔼 j, f G j) = 𝔼 j, splitAvg H t (fun G => f G j) := by
  simp only [splitAvg, expect_sum_comm, ← mul_expect]

/-- Enlarging an independent mask by a second independent draw, in reverse order. -/
theorem enlarge (H : Finset I) (ha : a = p+(1-p)*t) (hq : a*q = p)
    (f : Finset I → Finset I → ℝ) :
    splitAvg H p (fun A => splitAvg H t (fun B => f (A ∪ B) A)) =
      splitAvg H a (fun G => splitAvg G q (f G)) := by
  induction H using Finset.induction_on generalizing f with
  | empty => simp [splitAvg]
  | insert i H hi ih =>
    have he : splitAvg H a (fun G => splitAvg (insert i G) q (f (insert i G))) =
        splitAvg H a (fun G => (1-q)*splitAvg G q (f (insert i G)) +
          q * splitAvg G q (fun A => f (insert i G) (insert i A))) := by
      apply sum_congr rfl
      intro G hG
      exact congrArg (_ * ·) (split_insert (notMem_mono (mem_powerset.mp hG) hi) q (f (insert i G)))
    rw [split_insert hi, split_insert hi, he]
    simp only [split_insert hi, union_insert, insert_union, insert_idem, split_add, split_mul,
      ih, ih (fun G => f (insert i G)), ih (fun G A => f (insert i G) (insert i A))]
    rw [mul_add a, ← mul_assoc a q, hq, ← mul_assoc a (1-q), mul_sub a, hq, ha]
    ring

variable [Fintype I]

theorem miss (S : Finset I) (t c : ℝ) :
    splitAvg univ t (fun G => if Disjoint S G then c else 0) = (1-t)^S.card * c := by
  simp_rw [disjoint_iff_inter_eq_empty]
  rw [split_inter (subset_univ S) t (fun B => if B = ∅ then c else 0)]
  simp [splitAvg, mul_ite]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {W : Cube I → F} {k : ℕ}

def outside (W : Cube I → F) (t : ℝ) (G : Finset I) (x : Cube I) :=
  ∑ S, walsh S x • (if Disjoint S G then ((1-t)^S.card)⁻¹ • TransportPin.coeff W S else 0)

theorem outside_fixed (W : Cube I → F) (G : Finset I) (x y : Cube I) :
    outside W t G (overwrite x G y) = outside W t G x := by
  apply sum_congr rfl
  intro S _
  split
  · rename_i hs
    have hw : walsh S (overwrite x G y) = walsh S x :=
      prod_congr rfl fun i hi => by simp [overwrite, disjoint_left.mp hs hi]
    rw [hw]
  · simp

theorem outside_average (W : Cube I → F) (ht : t < 1) (H : Finset I) (x : Cube I) (b : F) :
    splitAvg univ t (fun G => ⟪outside W t (H ∪ G) x, b⟫) = ⟪outside W 0 H x, b⟫ := by
  simp only [outside, sum_inner, split_sum]
  apply sum_congr rfl
  intro S _
  by_cases hs : Disjoint S H
  · have hh (G : Finset I) :
        ⟪walsh S x • (if Disjoint S (H ∪ G) then ((1-t)^S.card)⁻¹ • TransportPin.coeff W S else 0), b⟫ =
        if Disjoint S G then walsh S x * (((1-t)^S.card)⁻¹ * ⟪TransportPin.coeff W S, b⟫) else 0 := by
      simp only [disjoint_union_right, hs, true_and]
      split <;> simp [real_inner_smul_left]
    simp only [hh, miss, ite_eq_left hs, sub_zero, one_pow, inv_one, one_smul, real_inner_smul_left]
    have ht' : 0 < 1-t := by linarith
    field_simp
  · simp [hs, split_const]

theorem outside_jensen (W : Cube I → F) (ht : 0 ≤ t) (ht' : t < 1) (H : Finset I) (x : Cube I) :
    ‖outside W 0 H x‖ ^ 2 ≤ splitAvg univ t (fun G => ‖outside W t (H ∪ G) x‖ ^ 2) := by
  let b := outside W 0 H x
  have h (G : Finset I) : 2*⟪outside W t (H ∪ G) x,b⟫ ≤ ‖outside W t (H ∪ G) x‖^2 + ‖b‖^2 := by
    linarith [norm_sub_sq_real (outside W t (H ∪ G) x) b, sq_nonneg ‖outside W t (H ∪ G) x - b‖]
  have hh := split_mono ht ht'.le (H := univ) fun G _ => h G
  rw [split_mul, outside_average W ht', split_add, split_const] at hh
  unfold b at hh
  rw [real_inner_self_eq_norm_sq] at hh
  linarith

theorem outside_energy (hw : Poly univ k W) (ht : 0 ≤ t) (ht' : (k : ℝ)*t ≤ 1/2)
    (G : Finset I) : (𝔼 x, ‖outside W t G x‖ ^ 2) ≤ 4 * (𝔼 x, ‖W x‖ ^ 2) := by
  unfold outside
  rw [synth_energy, ← RationalWalsh.parseval W, mul_sum]
  apply sum_le_sum
  intro S _
  change _ ≤ 4 * ‖TransportPin.coeff W S‖ ^ 2
  split
  · by_cases hS : k < S.card
    · simp [coeff_degree hw S hS]
    have h : 1/2 ≤ (1-t)^S.card := by
      have hkt := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hS) : (S.card : ℝ) ≤ k) ht
      by_cases hz : S.card = 0
      · norm_num [hz]
      have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      rw [sub_eq_add_neg]
      linarith [one_add_mul_le_pow (show -2 ≤ -t by nlinarith) S.card]
    have h' : 0 < (1-t)^S.card := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h'), mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have he := (inv_le_comm₀ h' (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    nlinarith [inv_pos.mpr h']
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]; positivity

theorem outside_error (hw : Poly univ k W) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    splitAvg univ p (fun H => 𝔼 x, ‖W x - outside W 0 H x‖ ^ 2) ≤
      (k : ℝ)*p * (𝔼 x, ‖W x‖ ^ 2) := by
  have he (H : Finset I) (x : Cube I) : W x - outside W 0 H x =
      ∑ S, walsh S x • (if Disjoint S H then 0 else TransportPin.coeff W S) := by
    conv_lhs => lhs; rw [← expansion hw x]
    rw [outside, ← sum_sub_distrib]
    exact sum_congr rfl fun S _ => by split <;> simp
  simp only [he, synth_energy, split_sum]
  rw [← RationalWalsh.parseval W, mul_sum]
  apply sum_le_sum
  intro S _
  let c := ‖TransportPin.coeff W S‖^2
  have h (H : Finset I) : ‖if Disjoint S H then (0 : F) else TransportPin.coeff W S‖ ^ 2 +
      (if Disjoint S H then c else 0) = c := by split <;> simp [c]
  have hh := congrArg (splitAvg univ p) (funext h)
  rw [split_add, miss, split_const] at hh
  change _ ≤ (k : ℝ)*p * c
  by_cases hs : k < S.card
  · have hz : c = 0 := by simp [c, coeff_degree hw S hs]
    rw [hz] at hh ⊢; linarith
  have hb : 1 - k*p ≤ (1-p)^S.card := by
    rw [sub_eq_add_neg 1 p]
    linarith [one_add_mul_le_pow (show -2 ≤ -p by linarith) S.card,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hs) : (S.card : ℝ) ≤ k) hp]
  linarith only [hh, mul_le_mul_of_nonneg_right hb (show 0 ≤ c from sq_nonneg _)]

end Move
#print axioms Move.outside_error
#print axioms Move.outside_jensen
#print axioms Move.enlarge
