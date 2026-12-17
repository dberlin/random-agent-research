module
public import Results

@[expose] public section
namespace BooleanTransfer
variable {n k d M N T : ℕ}

theorem quartic_le_exp (a : ℕ) (ha : 16 ≤ a) : a^4 ≤ 2^a := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    have he := Nat.pow_le_pow_left (show 8*(a+1) ≤ 9*a by omega) 4
    rw [mul_pow, mul_pow] at he
    rw [pow_succ 2 a]; omega

theorem log_next (n : ℕ) : n < 2^(Nat.log 2 n + 1) := by
  by_contra! h
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  omega

def loglog (n : ℕ) := Nat.log 2 (Nat.log 2 n)
def logloglog (n : ℕ) := Nat.log 2 (loglog n)

/-- Polynomial size forces the inner budget exponent to be at least
log log n. The inequality is uniform in k. -/
theorem budget_inversion (hn : 0 < n) (hd : d+16 ≤ Nat.log 2 n) (hk : 1 ≤ k)
    (hs : 2^(n/rate k) ≤ 2*n^d) :
    loglog n ≤ 2^50*k*(Nat.clog 2 (2*k))^2 := by
  let a := Nat.log 2 n
  let u := 2^50*k*(Nat.clog 2 (2*k))^2
  have h1 : n/rate k ≤ 1+(a+1)*d := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add,pow_one,pow_mul]
    exact hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (log_next n).le _))
  have h2 : n < (a^2) * 2^(2^u) := by
    have ha : d+16 ≤ a := hd
    have he : n/rate k < a^2 := by nlinarith
    exact ((Nat.div_lt_iff_lt_mul (rate_pos k)).mp he).trans_le (Nat.mul_le_mul_left _ (rate_bound hk))
  have h3 : a^4 ≤ n := (quartic_le_exp a (by unfold a; omega)).trans (Nat.pow_log_le_self _ hn.ne')
  have h4 : n < 2^(2^(u+1)) := by
    have ht := Nat.pow_lt_pow_left h2 (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow, ← pow_mul, show (2:ℕ)*2 = 4 by decide, ← pow_mul, ← pow_succ (2:ℕ) u, sq n] at ht
    exact (Nat.mul_lt_mul_left hn).mp (ht.trans_le (Nat.mul_le_mul_right _ h3))
  have ht : a < 2^(u+1) := Nat.log_lt_of_lt_pow hn.ne' h4
  have := Nat.log_lt_of_lt_pow (show a ≠ 0 by unfold a; omega) ht
  exact Nat.le_of_lt_succ this

/-- Polynomial-size programs deciding a complete color require a
superlinear deadline, with all three nested logs explicit. -/
theorem polynomial_deadline (h : RectangleInput M) (hn : 70 ≤ n) (hm : 70 * max M 65536 ≤ n)
    (hd : d+16 ≤ Nat.log 2 n) (hl : 2^50 < loglog n) (P : FullProgram n N)
    (hs : N ≤ n^d) (c : Bit) (hc : Decides hn P T c) :
    n * loglog n ≤ 2^55 * T * (logloglog n)^2 := by
  let k := T/n + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  have ht : T ≤ k*n := by
    exact ((Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mp (show T/n < k by unfold k; omega)).le
  have hb := budget_inversion (by omega) hd hk
    ((complete_size h hn hm hk P ht c hc).trans (Nat.mul_le_mul_left _ hs))
  have hkn : k*n ≤ 2*T := by
    have h1 : n ≤ T := by
      by_contra! hlt
      have h2 : k = 1 := by unfold k; rw [Nat.div_eq_of_lt hlt]
      rw [h2, mul_one, show Nat.clog 2 2 = 1 by decide] at hb
      omega
    unfold k; rw [add_mul,one_mul]; have := Nat.div_mul_le_self T n; omega
  let l := loglog n
  let r := logloglog n
  have hr : 1 ≤ r := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ loglog n by omega)
  have he : l ≤ 2^54 * k * r^2 := by
    by_cases hkl : k ≤ l
    · have hcl : Nat.clog 2 (2*k) ≤ 3*r := by
        rw [Nat.clog_le_iff_le_pow (by decide)]
        have hp : l < 2^(r+1) := log_next l
        refine (Nat.mul_le_mul_left 2 (hkl.trans hp.le)).trans ?_
        rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
      refine hb.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcl 2)).trans ?_)
      rw [mul_pow]; nlinarith [Nat.zero_le (k*r^2)]
    · have ht' : 1 ≤ r^2 := Nat.one_le_pow _ _ hr
      exact (le_of_not_ge hkl).trans ((Nat.le_mul_of_pos_left k (by positivity : 0 < 2^54)).trans
        (Nat.le_mul_of_pos_right _ ht'))
  refine (Nat.mul_le_mul_left n he).trans ?_
  calc
    n*(2^54*k*r^2) = 2^54*(k*n)*r^2 := by ring
    _ ≤ 2^54*(2*T)*r^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkn)
    _ = _ := by unfold r; ring

/-- Eventual form with only the fixed polynomial exponent and the
external rectangle theorem as parameters. -/
theorem eventual_deadline (h : RectangleInput M) (d : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ hn : 70 ≤ n, ∀ {N T} (P : FullProgram n N), N ≤ n^d →
      ∀ c, Decides hn P T c → n * loglog n ≤ 2^55 * T * (logloglog n)^2 := by
  let L := 2^50 + 1
  refine ⟨max (70 * max M 65536) (2^(max (d+16) (2^L))), ?_⟩
  intro n h₀ hn N T P hs c hc
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (max_le_iff.mp h₀).2
  have hll : L ≤ loglog n := Nat.le_log_of_pow_le (by decide : 1 < 2) (max_le_iff.mp hl).2
  exact polynomial_deadline h hn (max_le_iff.mp h₀).1 (max_le_iff.mp hl).1 hll P hs c hc

#print axioms budget_inversion
#print axioms polynomial_deadline
#print axioms eventual_deadline
end BooleanTransfer
