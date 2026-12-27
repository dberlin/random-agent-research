module

public import MoveTransfer

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge SpectralThinning
open scoped BigOperators

variable {I : Type*} [DecidableEq I] {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] {P : Cube I → E} {p K : ℝ}

/-- A cap samples the local mass directly, with no rounding of the threshold. -/
theorem sample (P : Cube I → E) (x : Cube I) (h : 0 ≤ p) (h' : p ≤ 1) (H : Finset I) :
    p * localSum P H x ≤ (2 + p * localSum P H x) *
      splitAvg H p (fun B => min 1 (localSum P B x)) := by
  induction H using Finset.induction_on with
  | empty => simp [splitAvg, localSum]
  | insert i H hi ih =>
    let m := splitAvg H p (fun B => min 1 (localSum P B x))
    let b := detector P i x
    have hb : 0 ≤ b := D_nonneg _ _
    have hb' : b ≤ 2 := D_le_two _ _
    have hm : 0 ≤ m := (split_const H p 0).symm.trans_le
      (split_mono h h' fun B _ => le_min zero_le_one (local_nonneg P B x))
    have hm' : m ≤ 1 := (split_mono h h' (H := H) fun B _ => min_le_left 1 (localSum P B x)).trans_eq
      (split_const H p 1)
    have he (B : Finset I) (hB : B ∈ H.powerset) :
        b/2 + (1-b/2)*min 1 (localSum P B x) ≤ min 1 (localSum P (insert i B) x) := by
      have heq : localSum P (insert i B) x = b + localSum P B x :=
        sum_insert (notMem_mono (mem_powerset.mp hB) hi)
      rw [heq]
      have hl := le_min zero_le_one (local_nonneg P B x)
      exact le_min (by nlinarith [min_le_left 1 (localSum P B x)])
        (by nlinarith [min_le_right 1 (localSum P B x)])
    have hu := split_mono h h' he
    rw [split_add, split_const, split_mul] at hu
    have hn : localSum P (insert i H) x = b + localSum P H x := sum_insert hi
    rw [hn, split_insert hi]
    have hl := local_nonneg P H x
    have hplus : 0 ≤ (p * localSum P H x + p*b)*(p*b)*(1-m) := by
      have := sub_nonneg.mpr hm'; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu h)) (by positivity))
    change _ ≤ _ * ((1-p)*m + p*(b/2 + (1-b/2)*m))
    change _ ≤ _ * m at ih
    linarith only [ih, hplus]

variable [Fintype I] [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
  {d k : ℕ} {W : Cube I → F}

omit [InnerProductSpace ℝ E] in
theorem paid_local (P : Cube I → E) : Paid P 1 (fun H x => min 1 (localSum P H x)) where
  bounds H x := ⟨le_min zero_le_one (local_nonneg P H x), min_le_left ..⟩
  vanish H x hc z := by
    have he : localSum P H (overwrite x H z) = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [detector, toggle_live hi, hc]
    simp [he]
  cost H x := by rw [one_mul]; exact expect_le_expect fun _ _ => local_pay _ _ _

def weighted (W : Cube I → F) (f : Cube I → ℝ) := (𝔼 x, ‖W x‖^2 * f x) / size W

omit [InnerProductSpace ℝ F] in
theorem normalize {x b : ℝ} (hb : 0 ≤ b) (h : x ≤ b * size W) : x / size W ≤ b := by
  rcases (size_nonneg W).eq_or_lt with h0|h0
  · simpa [← h0] using hb
  exact (div_le_iff₀ h0).mpr h

/-- Relative movement tail for all positive real thresholds. The zero weight gives zero. -/
theorem relative_tail (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W) (hK : 0 < K) :
    weighted W (fun x => if K ≤ localSum P univ x then 1 else 0) ≤
      3 * C * (d : ℝ)^2 * Real.sqrt (((k : ℝ)+1)/K) := by
  have hc := C_pos
  apply normalize (by positivity)
  by_cases h : 1 ≤ K
  · have h' : 1/K ≤ 1 := (div_le_iff₀ hK).mpr (by linarith)
    have step (x : Cube I) : (if K ≤ localSum P univ x then (1 : ℝ) else 0) ≤
        3 * splitAvg univ (1/K) (fun B => min 1 (localSum P B x)) := by
      have ht := sample P x (by positivity) h' univ
      have hm := (split_const univ (1/K) 0).symm.trans_le
        (split_mono (by positivity) h' fun B _ => le_min zero_le_one (local_nonneg P B x))
      have hu := (split_mono (by positivity) h' (H := univ) fun B _ => min_le_left 1 (localSum P B x)).trans_eq
        (split_const univ (1/K) 1)
      split
      · rename_i hl
        have hh : 1 ≤ 1/K * localSum P univ x := by rw [one_div, inv_mul_eq_div]; exact (le_div_iff₀ hK).mpr (by simpa)
        nlinarith
      · positivity
    have hf := (paid_local P).transfer hp hd le_rfl hw (by positivity) h'
    rw [iid, split_ex, mul_one, ← mul_div_assoc, mul_one] at hf
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring))
    rw [mul_expect]
    apply expect_le_expect
    intro x _
    rw [split_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (step x) (sq_nonneg _)
  · have hh : 1 ≤ Real.sqrt (((k : ℝ)+1)/K) := by
      simpa using Real.sqrt_le_sqrt (show 1 ≤ ((k : ℝ)+1)/K from (le_div_iff₀ hK).mpr (by linarith))
    apply le_trans (b := size W)
    · apply expect_le_expect
      intro x _
      dsimp only
      split <;> simp
    · apply le_mul_of_one_le_left (size_nonneg W)
      rw [mul_assoc 3 C]
      exact one_le_mul_of_one_le_of_one_le (by linarith [degree_one hd]) hh

def threshold (zero : Bool) (x : ℝ) : Bool := if x = 0 then zero else decide (0 < x)

def sensitivity (P : Cube I → ℝ) (zero : Bool) (x : Cube I) : ℝ :=
  ∑ i, if threshold zero (P x) = threshold zero (P (toggle i x)) then (0 : ℝ) else 1

theorem sensitivity_le (P : Cube I → ℝ) (zero : Bool) (x : Cube I) :
    sensitivity P zero x ≤ localSum P univ x := by
  apply sum_le_sum
  intro i _
  split
  · exact D_nonneg _ _
  · rename_i hn
    let a := P x
    let b := P (toggle i x)
    change threshold zero a ≠ threshold zero b at hn
    have hab : a*b ≤ 0 := by
      by_contra! hh
      rcases mul_pos_iff.mp hh with ⟨ha,hb⟩|⟨ha,hb⟩
      · simp [threshold, ha.ne', hb.ne', ha, hb] at hn
      · simp [threshold, ha.ne, hb.ne, ha.not_gt, hb.not_gt] at hn
    have h : 0 < a^2 + b^2 := by
      by_contra! he
      have ha : a = 0 := by nlinarith [sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a]
      simp [ha, hb] at hn
    change 1 ≤ D a b
    simp only [D, Real.norm_eq_abs, sq_abs]
    exact (le_div_iff₀ h).mpr (by nlinarith)

theorem threshold_tail {Q : Cube I → ℝ} (hq : Poly univ d Q) (hd : 1 ≤ d) (hw : Poly univ k W)
    (zero : Bool) (hK : 0 < K) :
    weighted W (fun x => if K ≤ sensitivity Q zero x then 1 else 0) ≤
      3 * C * (d : ℝ)^2 * Real.sqrt (((k : ℝ)+1)/K) := by
  refine le_trans ?_ (relative_tail hq hd hw hK)
  apply div_le_div_of_nonneg_right _ (size_nonneg W)
  apply expect_le_expect
  intro x _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h := sensitivity_le Q zero x
  dsimp only
  split_ifs <;> linarith

end Move
#check Move.relative_tail
#print axioms Move.relative_tail
#print axioms Move.threshold_tail
