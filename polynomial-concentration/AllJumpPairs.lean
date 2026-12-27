module

public import AllJumpSets

@[expose] public section
noncomputable section
namespace AllJump
open Finset SpectralThinning Move
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {q p β : ℝ}
  {ν m : Finset I → ℝ} {π : I → ℝ}

/-- Horvitz–Thompson weights of retained masks inside the auxiliary sample. -/
def lift (m : Finset I → ℝ) (q : ℝ) (V U : Finset I) : ℝ :=
  if U ⊆ V then m U / q ^ U.card else 0

def cluster (w : Finset I → ℝ) (T : Finset I) : ℝ :=
  ∑ U, if T ⊆ U then w U else 0

/-- Includes the empty-set square, so this is `A² + J`. -/
def collision (w : Finset I → ℝ) := ∑ T, (cluster w T)^2

theorem lift_mean (m : Finset I → ℝ) (hq : 0 < q) :
    splitAvg univ q (fun V => ∑ U, lift m q V U) = ∑ U, m U := by
  simp only [lift, split_sum, contain, mul_div_cancel₀ _ (pow_ne_zero _ hq.ne')]

theorem collision_pairs (w : Finset I → ℝ) :
    collision w = ∑ U, ∑ B, w U * w B * 2 ^ (U ∩ B).card := by
  simp only [collision, cluster, sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  calc
    _ = ∑ T, if T ∈ (U ∩ B).powerset then w U * w B else 0 := by
      apply sum_congr rfl
      intro T _
      by_cases hu : T ⊆ U <;> by_cases hb : T ⊆ B <;> simp [hu,hb,mul_comm]
    _ = _ := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
        card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      ring

theorem pair_mean (m : Finset I → ℝ) (hq : 0 < q) (U B : Finset I) :
    splitAvg univ q (fun V => lift m q V U * lift m q V B * 2 ^ (U ∩ B).card) =
      m U * m B * (2 / q) ^ (U ∩ B).card := by
  have he (V : Finset I) : lift m q V U * lift m q V B * 2 ^ (U ∩ B).card =
      if U ∪ B ⊆ V then (m U / q ^ U.card) * (m B / q ^ B.card) * 2 ^ (U ∩ B).card else 0 := by
    by_cases hu : U ⊆ V <;> by_cases hb : B ⊆ V <;> simp [lift,hu,hb]
  simp only [he, contain]
  have hp : q ^ (U ∪ B).card * q ^ (U ∩ B).card = q ^ U.card * q ^ B.card := by
    rw [← pow_add, card_union_add_card_inter, pow_add]
  rw [div_pow]
  field_simp
  linarith only [congrArg (fun a => m U * m B * a) hp]

omit [Fintype I] [DecidableEq I] in
theorem small_power {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hs : n*x ≤ 1/2) :
    (1+x)^n - 1 ≤ 2 * (n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hs
    rw [pow_succ, Nat.cast_succ]
    have ht := ih (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right ht hx, mul_le_mul_of_nonneg_right hs hx]

theorem Law.row (h : Law ν π p) (hn : ∀ B, 0 ≤ m B) (hm : ∀ B, m B ≤ ν B)
    (hq : 0 < q) (hb : β ≤ 1) (U : Finset I) (hs : U.card * (2/q*p) ≤ β/16) :
    (∑ B, m B * (2/q) ^ (U ∩ B).card) ≤ (∑ B, m B) + β/8 := by
  have hp := h.bound
  have ht := (h.overlap U (show 0 ≤ 2/q by positivity)).trans
    (small_power (show 0 ≤ 2/q*p by positivity) (by linarith))
  refine le_trans ?_ (add_le_add (le_refl (∑ B, m B)) (ht.trans (by linarith)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro B _
  have hl := pow_le_pow_left₀ (show 0 ≤ 2/q by positivity) (show 2/q ≤ 1+2/q by linarith)
    (U ∩ B).card
  have he := one_le_pow₀ (show 1 ≤ 1+2/q by linarith [show 0 < 2/q by positivity])
    (n := (U ∩ B).card)
  linarith only [mul_le_mul_of_nonneg_left hl (hn B),
    mul_le_mul_of_nonneg_right (hm B) (sub_nonneg.mpr he)]

theorem Law.collision_bound (h : Law ν π p) (hn : ∀ U, 0 ≤ m U) (hm : ∀ U, m U ≤ ν U)
    (hq : 0 < q) (hb : β ≤ 1) (hs : ∀ U, 0 < m U → U.card * (2/q*p) ≤ β/16) :
    splitAvg univ q (fun V => collision (lift m q V)) ≤ (∑ U, m U) * ((∑ U, m U) + β/8) := by
  simp only [collision_pairs, split_sum, pair_mean m hq]
  rw [sum_mul]
  apply sum_le_sum
  intro U _
  rcases (hn U).eq_or_lt with h0|h0
  · simp [← h0]
  simp_rw [mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.row hn hm hq hb U (hs U h0)) h0.le

end AllJump
#check AllJump.Law.collision_bound
#print axioms AllJump.Law.collision_bound
