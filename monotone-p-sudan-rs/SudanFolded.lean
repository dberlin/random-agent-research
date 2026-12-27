module
public import SudanGrid
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Sudan.Folded
variable {s d ℓ m Q M U r : ℕ}

/-- For every folded encoder, including any choice of distinct evaluation
positions, the probability of its zero-message prefix is at least the
probability of that message. -/
theorem symbols {K : Type} [Field K] [Fintype K]
    (w : Msg K d → Fin m → Fin s → K) (len : 2*ℓ ≤ m)
    (joint : ∀ z : Fin (2*ℓ) → Fin s → K,
      Law.uniform.pr (fun u => ∀ i : Fin (2*ℓ), w u (i.castLE len) = z i) ≤
        1 / ((Fintype.card K : ℝ)^s)^(2*ℓ)) : 2*s*ℓ ≤ d+1 := by
  have a := joint (fun i => w 0 (i.castLE len))
  have b : Law.uniform.pr (fun u : Msg K d => u = 0) ≤ 1 / ((Fintype.card K : ℝ)^s)^(2*ℓ) :=
    (Law.pr_mono _ (fun u (h : u = 0) i => by rw [h])).trans a
  rw [Law.uniform_pr] at b
  have one : univ.filter (fun u : Msg K d => u = 0) = {0} := by ext; simp
  rw [one,card_singleton,Nat.cast_one] at b
  have card : Fintype.card (Msg K d) = Fintype.card K ^ (d+1) := by simp [Msg]
  rw [card,Nat.cast_pow] at b
  have e : 1 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.one_lt_card
  have le := (one_div_le_one_div (by positivity : 0 < (Fintype.card K:ℝ)^(d+1))
    (by positivity : 0 < ((Fintype.card K:ℝ)^s)^(2*ℓ))).mp b
  rw [← pow_mul] at le
  exact (by simpa [mul_assoc,mul_left_comm,mul_comm] using (pow_le_pow_iff_right₀ e).mp le)

/-- The finite box includes every (1,d,…,d)-weighted exponent vector. -/
def indices (s d r m : ℕ) :=
  univ.filter (fun z : Fin (r*m) × (Fin s → Fin ((r*m-1)/d+1)) =>
    z.1.val + d * ∑ j, (z.2 j).val < r*m)

theorem equation_count (r s : ℕ) :
    r^(s+1) ≤ (s+1).factorial * (r+s).choose (s+1) := by
  have h := Nat.pow_succ_le_ascFactorial r (s+1)
  rw [Nat.ascFactorial_eq_factorial_mul_choose',show r+(s+1)-1 = r+s by omega] at h
  exact h

/-- A single estimate covers d ≥ m and d < m and all multiplicities r. -/
theorem monomial_budget (hr : 1 ≤ r) (ld : ℓ ≤ d) (lm : ℓ ≤ m)
    (count : M*(r+s).choose (s+1) < (indices s d r m).card) :
    M * ℓ^s ≤ (s+1).factorial * (2*m)^s * m := by
  have box : (indices s d r m).card ≤ r*m*((r*m-1)/d+1)^s := by
    simpa using card_le_univ (indices s d r m)
  have side : ((r*m-1)/d+1)*ℓ ≤ r*(2*m) := by
    have e := (Nat.mul_le_mul_left ((r*m-1)/d) ld).trans (Nat.div_mul_le_self _ _)
    have k := e.trans (Nat.sub_le _ _)
    nlinarith [show m ≤ r*m by exact Nat.le_mul_of_pos_left m hr]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r^(s+1) by positivity)
  calc
    _ ≤ ((s+1).factorial * (r+s).choose (s+1)) * (M*ℓ^s) := Nat.mul_le_mul_right _ (equation_count r s)
    _ = (s+1).factorial * (M*(r+s).choose (s+1)) * ℓ^s := by ring
    _ ≤ (s+1).factorial * (r*m*((r*m-1)/d+1)^s) * ℓ^s := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (count.le.trans box))
    _ = (s+1).factorial * (r*m) * (((r*m-1)/d+1)*ℓ)^s := by rw [mul_pow]; ring
    _ ≤ (s+1).factorial * (r*m) * (r*(2*m))^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left side _)
    _ = _ := by rw [pow_succ,mul_pow r]; ring

/-- The log lower bound alone would be weak for κ close to one. In that
case the upper bound on log(2ℓ/ε) already bounds ℓ absolutely. -/
theorem balance {ε p κ C c : ℝ} (hl : 1 ≤ ℓ) (ep : 0 < ε) (eh : ε ≤ 1)
    (hp : 0 < p) (ph : p ≤ 1) (hc : 1 ≤ C) (cp : 0 < c)
    (a : c*ℓ*log κ ≤ log (2*ℓ/ε)) (b : C*log (2*ℓ/ε)/p ≤ κ) :
    (ℓ:ℝ) ≤ (2/c + exp 2) * (κ*p) := by
  have h : (1:ℝ) ≤ ℓ := by exact_mod_cast hl
  have e : 2*(ℓ:ℝ) ≤ 2*ℓ/ε := (le_div_iff₀ ep).mpr (mul_le_of_le_one_right (by positivity) eh)
  have i : 1/2 ≤ log (2*ℓ/ε) := by
    have := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ 2*(ℓ:ℝ)/ε by linarith)
    linarith [log_two_gt_d9]
  rw [div_le_iff₀ hp] at b
  have le : log (2*ℓ/ε) ≤ κ*p := (le_mul_of_one_le_left (by linarith) hc).trans b
  have kp : 0 ≤ κ := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ κ*p) hp
  rw [add_mul]
  by_cases t : 2 ≤ κ
  · have g : 1/2 ≤ log κ := by linarith [log_le_log (by norm_num : (0:ℝ)<2) t,log_two_gt_d9]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ cp]
    nlinarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ c*ℓ)]
  · have hlog : log (2*ℓ/ε) ≤ 2 := le.trans ((mul_le_of_le_one_right kp ph).trans (by linarith))
    have j := (log_le_iff_le_exp (by positivity)).mp hlog
    apply le_add_of_nonneg_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (i.trans le) (exp_pos 2).le]

/-- Theorem 4(1), integer-power form of ℓ = O_s(N^(s/(s+1)^2)).
`m*s ≤ Q ≤ (s+1)*m` covers both allowed conventions for block length. -/
theorem barrier {p κ A : ℝ} (hs : 1 ≤ s) (hl : 1 ≤ ℓ) (hr : 1 ≤ r)
    (len : 2*ℓ ≤ m) (blocks : m*s ≤ Q) (pack : Q ≤ (s+1)*m)
    (indep : 2*s*ℓ ≤ d+1) (count : M*(r+s).choose (s+1) < (indices s d r m).card)
    (hp : 0 < p) (density : p*m*(Q:ℝ)^s ≤ M) (cap : κ ≤ (Q:ℝ)^s/2)
    (ha : 0 < A) (bal : (ℓ:ℝ) ≤ A*(κ*p)) :
    (ℓ:ℝ)^((s+1)^2) ≤ (A*(s+1).factorial*2^s)^(s+1) *
      ((s:ℝ)+1)^s * ((m:ℝ)*Q^s)^s := by
  have me : m ≤ Q := (Nat.le_mul_of_pos_right m hs).trans blocks
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ld : ℓ ≤ d := by nlinarith
  have c := monomial_budget hr ld (by omega) count
  have cr : (M:ℝ)*ℓ^s ≤ (s+1).factorial * (2*m:ℝ)^s * m := by exact_mod_cast c
  have c1 : (ℓ:ℝ)^(s+1) ≤ A*(s+1).factorial*2^s * (Q:ℝ)^s := by
    apply le_of_mul_le_mul_right _ mp
    calc
      _ = (ℓ:ℝ)*(m*ℓ^s) := by ring
      _ ≤ A*((Q:ℝ)^s*p) * (m*ℓ^s) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact bal.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (cap.trans (half_le_self (by positivity))) hp.le) ha.le)
      _ = A * (p*m*Q^s) * ℓ^s := by ring
      _ ≤ A*M*ℓ^s := by gcongr
      _ = A*((M:ℝ)*ℓ^s) := by ring
      _ ≤ A*((s+1).factorial*(2*m:ℝ)^s*m) := mul_le_mul_of_nonneg_left cr ha.le
      _ ≤ _ := by
        rw [mul_pow 2]; have mQ : (m:ℝ) ≤ Q := by exact_mod_cast me
        have e := pow_le_pow_left₀ (Nat.cast_nonneg _) mQ s
        exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by positivity)) (by positivity)) mp.le) ha.le)
          (by apply le_of_eq; ring)
  have pk : (Q:ℝ) ≤ (s+1)*m := by exact_mod_cast pack
  rw [sq,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) c1 (s+1)).trans ?_
  rw [mul_pow,pow_succ ((Q:ℝ)^s),mul_pow (m:ℝ)]
  have e := pow_le_pow_left₀ (Nat.cast_nonneg _) pk s
  rw [mul_pow] at e
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

def exponent (s : ℕ) : ℝ := s / ((s:ℝ)+1)^2

theorem unique (s : ℕ) : exponent s ≤ 1/4 ∧ (exponent s = 1/4 ↔ s = 1) ∧
    (2 ≤ s → exponent s ≤ 2/9) := by
  unfold exponent
  have h : 0 < ((s:ℝ)+1)^2 := by positivity
  refine ⟨(div_le_iff₀ h).mpr (by nlinarith [sq_nonneg ((s:ℝ)-1)]),?_,?_⟩
  · rw [div_eq_iff h.ne']; constructor
    · intro e
      have : ((s:ℝ)-1)^2 = 0 := by linarith
      exact_mod_cast (sub_eq_zero.mp (sq_eq_zero_iff.mp this))
    · rintro rfl; norm_num
  · intro hs
    have l : (2:ℝ) ≤ s := by exact_mod_cast hs
    rw [div_le_iff₀ h]; nlinarith

end Sudan.Folded
