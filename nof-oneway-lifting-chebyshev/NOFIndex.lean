module

public import NOFDuality

@[expose] public section
noncomputable section
open Finset Real Classical
namespace NOF

variable {X : Type} [Fintype X]

def indexTask (X : Type) : Task (X → Bool) X := ⟨fun _ _ => true,fun y x => y x⟩

def reward (h y : X → Bool) := ∏ x, (1 + hit (h x) (y x))

theorem reward_exp (h y : X → Bool) :
    reward h y = exp (log 2 * ∑ x, hit (h x) (y x)) := by
  rw [reward,mul_sum,exp_sum]
  apply prod_congr rfl; intro x _
  cases h x <;> cases y x <;> norm_num [hit,ind,exp_log]

theorem reward_sum (h : X → Bool) : ∑ y, reward h y = 3^(Fintype.card X) := by
  unfold reward
  rw [← Fintype.prod_sum (fun (x : X) (b : Bool) => 1 + hit (h x) b)]
  have he (x : X) : (∑ b : Bool, (1 + hit (h x) b)) = 3 := by
    cases h x <;> norm_num [Fintype.sum_bool, hit,ind]
  simp only [he,prod_const,card_univ]

theorem reward_lower {ε : ℝ} (p : Box (indexTask X) ε) (y : X → Bool) :
    exp (log 2 * ((Fintype.card X:ℝ)*(1-ε))) ≤ ∑ h, p.w h y * reward h y := by
  let d : Law (X → Bool) := ⟨fun h => p.w h y, fun _ => (p.range_w _ _).1,p.total y⟩
  let a := log 2 * ((Fintype.card X:ℝ)*(1-ε))
  let t := fun h : X → Bool => log 2 * ∑ x, hit (h x) (y x)
  have ht : a ≤ d.E t := by
    unfold a t
    rw [Law.scale,Law.sumE]
    apply mul_le_mul_of_nonneg_left _ (log_pos (by norm_num)).le
    simpa only [sum_const,card_univ,nsmul_eq_mul,d,Law.E,indexTask] using
      sum_le_sum (s := univ) (fun x _ => p.good y x rfl)
  have h := d.mono (f := fun h => t h - a + 1) (g := fun h => exp (t h - a))
    (fun h => add_one_le_exp _)
  rw [Law.add,Law.sub,Law.const,Law.const] at h
  have he : 1 ≤ d.E (fun h => exp (t h - a)) := by linarith
  have hm := mul_le_mul_of_nonneg_left he (exp_pos a).le
  rw [mul_one,← Law.scale] at hm
  simp only [← exp_add,show ∀ h, a + (t h - a) = t h from fun h => by ring] at hm
  simp_rw [reward_exp]
  exact hm

theorem optimal_box {Y : Type} [Fintype Y] (f : Task Y X) {ε : ℝ} (h₀ : 0 ≤ ε) :
    ∃ p : Box f ε, (∑ h, p.W h) = prt f ε := by
  obtain ⟨_,_,cols,he,_⟩ := optimum LP.duality f h₀
  obtain ⟨p,hp⟩ := cols.box
  exact ⟨p,hp.trans he⟩

set_option maxHeartbeats 600000 in
theorem index_count {ε : ℝ} (h₀ : 0 ≤ ε) (X : Type) [Fintype X] :
    let q := Fintype.card X
    (2:ℝ)^q * exp (log 2 * ((q:ℝ)*(1-ε))) ≤ prt (indexTask X) ε * 3^q := by
  obtain ⟨p,htotal⟩ := optimal_box (indexTask X) h₀
  let q := Fintype.card X
  have bound : (2:ℝ)^q * exp (log 2 * ((q:ℝ)*(1-ε))) ≤ prt (indexTask X) ε * 3^q := by
    have hh := sum_le_sum (s := univ) fun y _ => reward_lower p y
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      sum_comm] at hh
    apply hh.trans
    rw [← htotal,sum_mul]
    apply sum_le_sum; intro h _
    rw [show (3:ℝ)^q = _ from (reward_sum h).symm, mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (p.range_w h y).2
      (by rw [reward_exp]; positivity)
  exact bound

theorem index_arithmetic {ε V : ℝ} {q : ℕ} (h₁ : ε ≤ 1/3) (hv : 0 < V)
    (bound : (2:ℝ)^q * exp (log 2 * ((q:ℝ)*(1-ε))) ≤ V * 3^q) :
    (2:ℝ) ^ ((q : ℝ)/16) ≤ V := by
  have hlog := log_le_log (by positivity) bound
  rw [log_mul (by positivity) (by positivity), log_pow,log_exp,
    log_mul hv.ne' (by positivity), log_pow] at hlog
  have h3 := log_le_log (by norm_num : (0:ℝ) < 3^48) (by norm_num : (3:ℝ)^48 ≤ 2^77)
  rw [log_pow, log_pow] at h3
  norm_num at h3
  rw [← log_le_log_iff (by positivity) hv, log_rpow (by norm_num)]
  have hq : 0 ≤ (q:ℝ) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hq (log_pos (by norm_num : (1:ℝ) < 2)).le)
  linarith only [hlog,h4,mul_le_mul_of_nonneg_left h3 hq]

/-- A quantitative version of the large-domain obstruction. The proof
counts all possible sender rows with a multiplicative correct-bit weight. -/
theorem index_partition {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1/3) (X : Type) [Fintype X] :
    (2:ℝ) ^ ((Fintype.card X : ℝ)/16) ≤ prt (indexTask X) ε :=
  index_arithmetic h₁ (lt_of_lt_of_le zero_lt_one (one_le_prt LP.duality _ h₀)) (index_count h₀ X)

theorem index_communication (X : Type) [Fintype X] :
    (Fintype.card X:ℝ)/16 ≤ R (indexTask X) (1/3) := by
  apply (rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
  rw [rpow_natCast]
  exact (index_partition (by norm_num) le_rfl X).trans (alice_bound (alice_opt _ (by norm_num)))

end NOF
