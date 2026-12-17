module
public import AdaptiveSieve

@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset GrowingBudget Real Filter
open scoped Classical
variable {m k W T : ℕ} {y : Bool}

/-- The output layer at the truncation accepts exactly the inputs accepted by
that deadline. No condition is imposed on non-promised computations. -/
def BP.Separates (P : BP m W) (T : ℕ) (y : Bool) :=
  (∀ x, Required m y (value x) → x ∈ P.accepted T) ∧
  (∀ x, forbidden m (value x) → x ∉ P.accepted T)

def lg (a : ℝ) := log a / log 2
def space (W : ℕ) := lg W
def budget (m T : ℕ) := max 8 (2 + ⌈(T:ℝ)/m⌉₊)

lemma budget_fit (hm : 0 < m) : T+2*m ≤ budget m T*m := by
  have h : (T:ℝ) ≤ ⌈(T:ℝ)/m⌉₊ * (m:ℝ) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have e : T ≤ ⌈(T:ℝ)/m⌉₊ * m := by exact_mod_cast h
  apply le_trans _ (Nat.mul_le_mul_right m (le_max_right 8 _))
  rw [add_mul]; omega

lemma width_two (P : BP m W) (hs : P.Separates T y) (hm : 5 ≤ m)
    (hne : (marked m y).Nonempty) : 2 ≤ W := by
  obtain ⟨x,hx⟩ := hne
  let z := digits m 0
  have hz : forbidden m (value z) := by
    refine ⟨2,le_rfl,?_,?_⟩
    · exact (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · simp [z,value]; omega
  have neq : P.run z T ≠ P.run x T := by
    intro e
    apply hs.2 z hz; rw [P.mem_accepted,e]
    exact P.mem_accepted.mp (hs.1 x (mem_filter.mp hx).2)
  omega

lemma space_one (hw : 2 ≤ W) : 1 ≤ space W := by
  unfold space lg
  rw [one_le_div (by positivity)]
  exact log_le_log (by norm_num) (by exact_mod_cast hw)

lemma s0_large (hk : 8 ≤ k) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2)) (hl : 10^14 ≤ log m) :
    2^16*(30+2*log m) ≤ s0 m k := by
  apply le_trans _ (lower_s0 hk hm)
  have h : (log m/4)^2 ≤ exp (log m/2) := by
    rw [show log m/2 = (2:ℕ)*(log m/4) by push_cast; ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (log m/4)]) _
  nlinarith

lemma dense (hk : 8 ≤ k) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2)) (hl : 10^14 ≤ log m)
    (hd : 2^m ≤ 2^24*(m+1)^2*(marked m y).card) :
    (2:ℝ)^m * exp (-s0 m k / 2^16) ≤ (marked m y).card := by
  have mp := m_pos hk hm
  have h : log ((m:ℝ)+1) ≤ log 2 + log m := by
    rw [← log_mul (by norm_num) (by positivity)]
    apply log_le_log (by positivity); linarith [show (1:ℝ) ≤ m by exact_mod_cast mp]
  let C := (2:ℝ)^24 * (m+1:ℝ)^2
  have hc : 0 < C := by unfold C; positivity
  have e : C * exp (-s0 m k / 2^16) ≤ 1 := by
    rw [← exp_log hc,← exp_add,exp_le_one_iff]
    unfold C
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    linarith [s0_large hk hm hl,log_two_le]
  have hh : (2:ℝ)^m ≤ C*(marked m y).card := by unfold C; exact_mod_cast hd
  apply (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (by positivity) e

lemma explicit_at (P : BP m W) (hs : P.Separates T y) (hk : 8 ≤ k) (ht : T+2*m ≤ k*m)
    (hl : 10^14 ≤ log m) (hm : 5 ≤ m) (hd : 2^m ≤ 2^24*(m+1)^2*(marked m y).card) :
    1 ≤ space W ∧ (m:ℝ)*(q k)^(4*k^2)/(2^32*(k:ℝ)^2) ≤ space W := by
  have hne := card_pos.mp (Nat.pos_of_mul_pos_left ((show 0 < (2:ℕ)^m by positivity).trans_le hd))
  have hw := space_one (width_two P hs hm hne)
  have kp : 0 < k := by omega
  refine ⟨hw,?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hk' : (k:ℝ)^2 ≤ space W * (2^32*(k:ℝ)^2) := by
    linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (k:ℝ)),sq_nonneg (k:ℝ)]
  by_contra! h
  have big := hk'.trans h.le
  have hD := dense hk big hl hd
  have hW : log W * (k:ℝ)^2 ≤ m*(q k)^(4*k^2)/2^32 := by
    have e : log W ≤ space W := by
      unfold space lg
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right (log_natCast_nonneg W) log_two_le
    linarith only [h,mul_le_mul_of_nonneg_right e (sq_nonneg (k:ℝ))]
  obtain ⟨R,cover,_,rect⟩ := marked_cover P (marked m y)
    (fun x hx => hs.1 x (mem_filter.mp hx).2) hk ht big hD hW
  have sub : (marked m y ∩ R.biUnion id) ⊆ exceptional m k := by
    intro x hx
    obtain ⟨Q,hQ,hx'⟩ := mem_biUnion.mp (mem_inter.mp hx).2
    obtain ⟨accept,r⟩ := rect Q hQ
    exact bad_of_rectangle r (fun z hz h => hs.2 z h (accept hz)) hx'
  have low : (2:ℝ)^m * exp (-s0 m k / 2^16) ≤ 2*(exceptional m k).card :=
    hD.trans (by exact_mod_cast cover.trans (Nat.mul_le_mul_left 2 (card_le_card sub)))
  have small := low.trans (mul_le_mul_of_nonneg_left (exceptional_bound hk big hl) (by norm_num))
  rw [mul_left_comm] at small
  have he := le_of_mul_le_mul_left small (show (0:ℝ) < 2^m by positivity)
  rw [← exp_log (show (0:ℝ) < 2 by norm_num),← exp_add,exp_le_exp,exp_log (by norm_num)] at he
  linarith [s0_large hk big hl,log_two_le]

lemma space_log {S : ℝ} (hk : 8 ≤ k) (hm : 0 < m) (hs : 1 ≤ S)
    (he : (m:ℝ)*(q k)^(4*k^2)/(2^32*(k:ℝ)^2) ≤ S) :
    log (m/S) ≤ 512 * (k:ℝ)^2 * log k := by
  have hp := q_pos hk
  have kp : 0 < k := by omega
  have sp : 0 < S := by linarith
  have e := log_le_log (by positivity) he
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at e
  rw [log_div (by positivity) sp.ne']
  have hq : log (q k) = -(50*log 2 + 4*log k) := by
    unfold q
    rw [log_div (by norm_num) (by positivity),log_one,log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast; ring
  rw [hq] at e; push_cast at e
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hl := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ k by linarith)
  have h₂ : 1 ≤ (k:ℝ)^2 := by nlinarith
  linarith only [e,hl,mul_le_mul_of_nonneg_left hl (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_right h₂ (log_natCast_nonneg k), log_natCast_nonneg k]

lemma exponential_form {S : ℝ} (hm : 0 < m) (hs : 1 ≤ S)
    (hl : log (m/S) ≤ 512 * (k:ℝ)^2 * log k) :
    (m:ℝ) * (2:ℝ)^(-(512*(k:ℝ)^2*lg k)) ≤ S := by
  have sp : 0 < S := by linarith
  have lp : 0 < log 2 := by positivity
  rw [Real.rpow_def_of_pos (by norm_num),← exp_log (show 0 < (m:ℝ) by positivity),← exp_add,
    ← log_le_log_iff (exp_pos _) sp,log_exp]
  rw [log_div (by positivity) sp.ne'] at hl
  unfold lg
  rw [show log 2 * -(512*(k:ℝ)^2*(log k/log 2)) = -(512*(k:ℝ)^2*log k) by field_simp]
  linarith

/-- Uniform in both deadline and width; `true` marks all primes and `false`
marks all products of two distinct primes of the prescribed bit length. -/
theorem deadline_space : ∀ᶠ m : ℕ in atTop, ∀ {W T : ℕ} (P : BP m W) (y : Bool),
    P.Separates T y → let k := budget m T
    1 ≤ space W ∧ (m:ℝ)*(q k)^(4*k^2)/(2^32*(k:ℝ)^2) ≤ space W ∧
    (m:ℝ)*(2:ℝ)^(-(512*(k:ℝ)^2*lg k)) ≤ space W := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [marked_density,eventually_ge_atTop 5,ht.eventually (eventually_ge_atTop (10^14))]
    with m hd hm hl W T P y hs
  have mp : 0 < m := by omega
  have hk : 8 ≤ budget m T := le_max_left ..
  obtain ⟨a,b⟩ := explicit_at P hs hk (budget_fit mp) hl hm (hd y)
  exact ⟨a,b,exponential_form mp a (space_log hk mp a b)⟩
#print axioms deadline_space
end AdaptiveDivisorBounds
