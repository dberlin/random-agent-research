module

public import AllJumpPairs
public import AllJumpTrigger

@[expose] public section
noncomputable section
namespace AllJump
open Finset JumpCharge SpectralThinning Move
open scoped BigOperators

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  {P : Cube I → E} {x : Cube I} {ν m w : Finset I → ℝ} {π : I → ℝ} {q p β : ℝ}

/-- Success at `x` means that at least one *submask* produces a nonzero jump of full size. -/
def Hit (P : Cube I → E) (x : Cube I) (U : Finset I) : Prop :=
  ∃ B ⊆ U, ‖P x‖ ≤ ‖P (flip x B) - P x‖ ∧ 0 < ‖P (flip x B) - P x‖

open Classical in
def event (P : Cube I → E) (x : Cube I) (U : Finset I) : ℝ := if Hit P x U then 1 else 0

def chance (ν : Finset I → ℝ) (P : Cube I → E) (x : Cube I) := ∑ U, ν U * event P x U

variable [InnerProductSpace ℝ E]

theorem Hit.charge {U : Finset I} (h : Hit P x U) :
    ‖P x‖ ≤ ∑ T ∈ U.powerset, amp P x T ∧ 0 < ∑ T ∈ U.powerset, amp P x T := by
  obtain ⟨B,hB,h₁,h₂⟩ := h
  have he := (jump_le P x B).trans (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hB)
    (fun T _ _ => by unfold amp; split <;> simp))
  exact ⟨h₁.trans he,h₂.trans_le he⟩

theorem cluster_total (w : Finset I → ℝ) (b : Finset I → ℝ) :
    (∑ T, cluster w T * b T) = ∑ U, w U * ∑ T ∈ U.powerset, b T := by
  simp only [cluster, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [mul_sum, ← sum_filter]
  have h : univ.filter (· ⊆ U) = U.powerset := by ext; simp
  rw [h]

theorem cluster_cauchy (P : Cube I → E) (x : Cube I) (V : Finset I)
    (hw : ∀ U, ¬ U ⊆ V → w U = 0) :
    (∑ U, w U * ∑ T ∈ U.powerset, amp P x T)^2 ≤
      (collision w - (∑ U, w U)^2) * Z P V x := by
  let c (T : Finset I) := if T = ∅ then 0 else cluster w T
  let b (T : Finset I) := if T ⊆ V then amp P x T else 0
  have he (T : Finset I) : c T * b T = cluster w T * amp P x T := by
    by_cases ht : T = ∅
    · simp [ht,c,amp]
    by_cases hs : T ⊆ V
    · simp [c,b,ht,hs]
    have hz : cluster w T = 0 := by
      apply sum_eq_zero
      intro U _
      split
      · rename_i hu; exact hw U (fun h => hs (hu.trans h))
      · rfl
    simp [c,hz]
  have hc : (∑ T, (c T)^2) = collision w - (∑ U, w U)^2 := by
    rw [eq_sub_iff_add_eq, collision, ← sum_erase_add _ _ (mem_univ (∅ : Finset I)),
      ← sum_erase_add _ (fun T => cluster w T ^ 2) (mem_univ (∅ : Finset I))]
    have hx : cluster w ∅ = ∑ U, w U := by simp [cluster]
    simp only [c, ite_true, zero_pow (by decide : 2 ≠ 0), add_zero, hx]
    exact congrArg (· + _) (sum_congr rfl fun T hT => by rw [ite_eq_right (mem_erase.mp hT).1])
  have hb : (∑ T, (b T)^2) = Z P V x := by
    have h : univ.filter (· ⊆ V) = V.powerset := by ext; simp
    simp only [b, ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter, h, Z]
  simpa only [he, cluster_total, hc, hb] using sum_mul_sq_le_sq_mul_sq univ c b

theorem bad_collision (V : Finset I) (hn : ∀ U, 0 ≤ w U)
    (hs : ∀ U, 0 < w U → U ⊆ V ∧ Hit P x U) (hb : trigger P V x = 0) :
    2 * (∑ U, w U)^2 ≤ collision w := by
  let A := ∑ U, w U
  let g (U : Finset I) := w U * ∑ T ∈ U.powerset, amp P x T
  have hc := cluster_cauchy (w := w) P x V (fun U h => (hn U).eq_or_lt.elim Eq.symm
    (fun hu => (h (hs U hu).1).elim))
  change (∑ U, g U)^2 ≤ (collision w - A^2) * Z P V x at hc
  change 2 * A^2 ≤ collision w
  have hg (U : Finset I) (_ : U ∈ univ) : 0 ≤ g U := mul_nonneg (hn U)
    (sum_nonneg fun _ _ => by unfold amp; split <;> simp)
  rcases (sum_nonneg (s := univ) fun U _ => hn U).eq_or_lt with hh|hh
  · rw [show A = 0 from hh.symm]; simpa using (show 0 ≤ collision w from sum_nonneg fun _ _ => sq_nonneg _)
  have hg' : 0 < ∑ U, g U := by
    obtain ⟨U,hu⟩ : ∃ U, 0 < w U := by
      by_contra! h
      exact hh.not_ge (sum_nonpos fun U _ => h U)
    exact sum_pos' hg ⟨U,mem_univ U,mul_pos hu (hs U hu).2.charge.2⟩
  have hz : 0 < Z P V x := by
    rcases (show 0 ≤ Z P V x from sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with h|h
    · rw [← h,mul_zero] at hc; nlinarith
    exact h
  have ht : Z P V x < ‖P x‖^2 := by
    by_contra! h; simp [trigger,hz,h] at hb
  have hle : A * ‖P x‖ ≤ ∑ U, g U := by
    unfold A; rw [sum_mul]
    apply sum_le_sum
    intro U _
    rcases (hn U).eq_or_lt with he|he
    · simp [g,← he]
    exact mul_le_mul_of_nonneg_left (hs U he).2.charge.1 he.le
  have ha : 0 < A := hh
  have he := (sq_le_sq₀ (by positivity) hg'.le).mpr hle
  rw [mul_pow] at he
  apply le_of_mul_le_mul_right _ hz
  linarith only [hc,he,mul_le_mul_of_nonneg_left ht.le (sq_nonneg A)]

/-- One quadratic inequality handles the variance of `A` and the Markov bound on `J`. -/
theorem Law.sample (h : Law ν π p) (hn : ∀ U, 0 ≤ m U) (hm : ∀ U, m U ≤ ν U)
    (hq : 0 < q) (hq' : q ≤ 1) (hb : 0 < β) (hb' : β ≤ 1) (ht : β/2 ≤ ∑ U, m U)
    (hs : ∀ U, 0 < m U → U.card * (2/q*p) ≤ β/16 ∧ Hit P x U) :
    1 ≤ 2 * splitAvg univ q (fun V => trigger P V x) := by
  let γ := ∑ U, m U
  have hγ : 0 < γ := lt_of_lt_of_le (by positivity) ht
  have point (V : Finset I) : 4 * γ * (∑ U, lift m q V U) ≤
      2 * collision (lift m q V) + γ^2 + γ^2 * trigger P V x := by
    let w := lift m q V
    have hn' (U : Finset I) : 0 ≤ w U := by
      unfold w lift; split; exact div_nonneg (hn U) (by positivity); exact le_rfl
    have hs' (U : Finset I) (hu : 0 < w U) : U ⊆ V ∧ Hit P x U := by
      unfold w lift at hu; split at hu
      · rw [lt_div_iff₀ (by positivity), zero_mul] at hu
        exact ⟨by assumption,(hs U hu).2⟩
      exact (lt_irrefl _ hu).elim
    have h0 : (∑ U, w U)^2 ≤ collision w := by
      have he : cluster w ∅ = ∑ U, w U := by simp [cluster]
      rw [← he]; exact single_le_sum (f := fun T => cluster w T ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
    change 4 * γ * (∑ U, w U) ≤ 2 * collision w + γ^2 + γ^2 * trigger P V x
    by_cases hz : trigger P V x = 0
    · rw [hz]; linarith only [bad_collision V hn' hs' hz, sq_nonneg (2 * (∑ U, w U) - γ)]
    have ho : trigger P V x = 1 := by unfold trigger at *; split_ifs <;> simp_all
    rw [ho]; linarith only [h0, sq_nonneg ((∑ U, w U) - γ)]
  have he := split_mono hq.le hq' (H := univ) fun V _ => point V
  rw [split_mul, lift_mean m hq, split_add, split_add, split_mul, split_const, split_mul] at he
  have hc := h.collision_bound hn hm hq hb' (fun U hu => (hs U hu).1)
  apply le_of_mul_le_mul_left _ (show 0 < γ^2 by positivity)
  unfold γ at *
  linarith only [he,hc,mul_le_mul_of_nonneg_left ht hγ.le]

end AllJump
#check AllJump.Law.sample
#print axioms AllJump.Law.sample
