import Mathlib

/-!
# The prime calendar, the pool parameters and the budget (Section 3)

* `tower`, `intervalPrime`, `calPrime`: the calendar; `exists_interval`: every prime is the prime of
  infinitely many intervals; `calPrime_eq`: on `[a_j, a_{j+1})` the calendar prime is that of the
  interval; `calPrime_le`: `p_s ≤ s + 2`.
* `poolP`, `poolK`, `poolM`: the parameters `P_s`, `K_s`, `M_s` of a level; conditions (1) are
  `poolP_gt`, `poolP_le`, `poolK_pow`, `poolM_pow`, `poolP_dvd_poolK`, `poolK_lt_poolM`,
  `poolM_le_two_mul`, `pool_slack`, `poolK_le`.
* `contacts`: the number of oracle contacts of all jobs through level `s`;
  `three_mul_contacts`: `3 * contacts s + 4 = 4 ^ (s + 1)`; `contacts_lt_poolP`;
  `free_pool`: at least `K + P - 1` positions stay free; `degree_lt_poolP`.
-/

namespace LwppOracle

open Finset

/-! ## The calendar -/

/-- `a_0 = 4`, `a_{j+1} = 2 ^ a_j`. -/
def tower : ℕ → ℕ
  | 0 => 4
  | j + 1 => 2 ^ tower j

/-- The prime of the interval `[a_j, a_{j+1})`: `2 + v_2(j+1)` if this is prime, else `2`. -/
noncomputable def intervalPrime (j : ℕ) : ℕ :=
  if (2 + multiplicity 2 (j + 1)).Prime then 2 + multiplicity 2 (j + 1) else 2

theorem intervalPrime_prime (j : ℕ) : (intervalPrime j).Prime := by
  unfold intervalPrime
  split_ifs with h
  · exact h
  · exact Nat.prime_two

/-- Every prime `p` is the prime of the intervals with index `2^(p-2) (2k+1) - 1`. -/
theorem intervalPrime_eq (p : ℕ) (hp : p.Prime) (k : ℕ) :
    intervalPrime (2 ^ (p - 2) * (2 * k + 1) - 1) = p := by
  have hpos : 0 < 2 ^ (p - 2) * (2 * k + 1) := by positivity
  have hv : multiplicity 2 (2 ^ (p - 2) * (2 * k + 1)) = p - 2 := by
    have h2 : (2 * k + 1) ≠ 0 := by omega
    rw [Nat.multiplicity_mul (by positivity) h2, Nat.multiplicity_prime_pow,
      multiplicity_eq_zero_of_not_dvd (by omega)]
    simp
  have h2p : 2 ≤ p := hp.two_le
  unfold intervalPrime
  rw [Nat.sub_add_cancel hpos, hv, show 2 + (p - 2) = p by omega, if_pos hp]

theorem exists_interval (p : ℕ) (hp : p.Prime) (N : ℕ) : ∃ j, N ≤ j ∧ intervalPrime j = p := by
  refine ⟨2 ^ (p - 2) * (2 * N + 1) - 1, ?_, intervalPrime_eq p hp N⟩
  have : 1 ≤ 2 ^ (p - 2) := Nat.one_le_two_pow
  have : 2 * N + 1 ≤ 2 ^ (p - 2) * (2 * N + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem tower_lt_succ (j : ℕ) : tower j < tower (j + 1) := by
  show tower j < 2 ^ tower j
  exact Nat.lt_two_pow_self

theorem tower_strictMono : StrictMono tower := strictMono_nat_of_lt_succ tower_lt_succ

theorem tower_ge (j : ℕ) : j + 4 ≤ tower j := by
  induction j with
  | zero => simp [tower]
  | succ j ih => have := tower_lt_succ j; omega

/-- The calendar prime `p_s` of level `s`. -/
noncomputable def calPrime (s : ℕ) : ℕ :=
  if s < 4 then 2 else intervalPrime (Nat.findGreatest (fun j => tower j ≤ s) s)

theorem calPrime_prime (s : ℕ) : (calPrime s).Prime := by
  unfold calPrime
  split_ifs
  · exact Nat.prime_two
  · exact intervalPrime_prime _

/-- On the interval `[a_j, a_{j+1})` the calendar prime is the prime of the interval. -/
theorem calPrime_eq (j s : ℕ) (h1 : tower j ≤ s) (h2 : s < tower (j + 1)) :
    calPrime s = intervalPrime j := by
  have h4 : ¬ s < 4 := by have := tower_ge j; omega
  unfold calPrime
  rw [if_neg h4]
  congr 1
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by have := tower_ge j; omega, fun _ => h1, ?_⟩
  intro k hk _ hks
  have : tower (j + 1) ≤ tower k := tower_strictMono.monotone hk
  omega

theorem intervalPrime_le (j : ℕ) : intervalPrime j ≤ j + 2 := by
  unfold intervalPrime
  split_ifs
  · have hd : 2 ^ multiplicity 2 (j + 1) ∣ j + 1 := pow_multiplicity_dvd 2 (j + 1)
    have hle : 2 ^ multiplicity 2 (j + 1) ≤ j + 1 := Nat.le_of_dvd (by omega) hd
    have : multiplicity 2 (j + 1) < 2 ^ multiplicity 2 (j + 1) := Nat.lt_two_pow_self
    omega
  · omega

/-- `p_s ≤ s + 2`. -/
theorem calPrime_le (s : ℕ) : calPrime s ≤ s + 2 := by
  unfold calPrime
  split_ifs with h
  · omega
  · have h1 := intervalPrime_le (Nat.findGreatest (fun j => tower j ≤ s) s)
    have h2 := Nat.findGreatest_le (P := fun j => tower j ≤ s) s
    omega

/-! ## Pool parameters -/

/-- `P_s`: the least power of `p` strictly greater than `8 * 4 ^ s`. -/
def poolP (p s : ℕ) : ℕ := p ^ (Nat.log p (8 * 4 ^ s) + 1)

theorem poolP_gt {p : ℕ} (hp : 2 ≤ p) (s : ℕ) : 8 * 4 ^ s < poolP p s :=
  Nat.lt_pow_succ_log_self (by omega) _

theorem poolP_le {p : ℕ} (s : ℕ) : poolP p s ≤ p * (8 * 4 ^ s) := by
  unfold poolP
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self p (by positivity))

/-- The least power of two strictly greater than `x`. -/
def dyadicAbove (x : ℕ) : ℕ := 2 ^ (Nat.log 2 x + 1)

theorem dyadicAbove_gt (x : ℕ) : x < dyadicAbove x := Nat.lt_pow_succ_log_self (by omega) _

theorem dyadicAbove_le {x : ℕ} (hx : x ≠ 0) : dyadicAbove x ≤ 2 * x := by
  unfold dyadicAbove
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hx)

/-- The pair `(K_s, M_s)`. -/
def poolKM (p s : ℕ) : ℕ × ℕ :=
  if p = 2 then (4 * poolP p s, 8 * poolP p s)
  else if p ^ 2 * poolP p s + 2 * poolP p s ≤ dyadicAbove (p ^ 2 * poolP p s) then
    (p ^ 2 * poolP p s, dyadicAbove (p ^ 2 * poolP p s))
  else (p * (p ^ 2 * poolP p s), dyadicAbove (p * (p ^ 2 * poolP p s)))

/-- `K_s`. -/
def poolK (p s : ℕ) : ℕ := (poolKM p s).1
/-- `M_s`. -/
def poolM (p s : ℕ) : ℕ := (poolKM p s).2

theorem poolP_pos {p : ℕ} (hp : 2 ≤ p) (s : ℕ) : 0 < poolP p s := by
  unfold poolP; exact pow_pos (by omega) _

/-- `K_s` is a power of `p`. -/
theorem poolK_pow {p : ℕ} (s : ℕ) : ∃ t, poolK p s = p ^ t := by
  unfold poolK poolKM poolP
  split_ifs with h2 h
  · subst h2
    exact ⟨Nat.log 2 (8 * 4 ^ s) + 3,
      by show 4 * 2 ^ (Nat.log 2 (8 * 4 ^ s) + 1) = _; ring⟩
  · exact ⟨Nat.log p (8 * 4 ^ s) + 3,
      by show p ^ 2 * p ^ (Nat.log p (8 * 4 ^ s) + 1) = _; ring⟩
  · exact ⟨Nat.log p (8 * 4 ^ s) + 4,
      by show p * (p ^ 2 * p ^ (Nat.log p (8 * 4 ^ s) + 1)) = _; ring⟩

/-- `M_s` is a power of two. -/
theorem poolM_pow {p : ℕ} (s : ℕ) : ∃ r, poolM p s = 2 ^ r := by
  unfold poolM poolKM poolP dyadicAbove
  split_ifs with h2 h
  · subst h2
    exact ⟨Nat.log 2 (8 * 4 ^ s) + 4,
      by show 8 * 2 ^ (Nat.log 2 (8 * 4 ^ s) + 1) = _; ring⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem poolP_dvd_poolK {p : ℕ} (s : ℕ) : poolP p s ∣ poolK p s := by
  unfold poolK poolKM
  split_ifs
  · exact Dvd.intro_left _ rfl
  · exact Dvd.intro_left _ rfl
  · exact Dvd.intro (p * p ^ 2) (by ring)

theorem poolK_pos {p : ℕ} (hp : 2 ≤ p) (s : ℕ) : 0 < poolK p s := by
  have := poolP_pos hp s
  unfold poolK poolKM
  split_ifs <;> positivity

theorem poolK_lt_poolM {p : ℕ} (hp : 2 ≤ p) (s : ℕ) : poolK p s < poolM p s := by
  have := poolP_pos hp s
  unfold poolK poolM poolKM
  split_ifs
  · simp only; omega
  · exact dyadicAbove_gt _
  · exact dyadicAbove_gt _

/-- Density at least one half: `M_s ≤ 2 K_s`. -/
theorem poolM_le_two_mul {p : ℕ} (hp : 2 ≤ p) (s : ℕ) : poolM p s ≤ 2 * poolK p s := by
  have := poolP_pos hp s
  unfold poolK poolM poolKM
  split_ifs
  · simp only; omega
  · exact dyadicAbove_le (by positivity)
  · exact dyadicAbove_le (by positivity)

theorem poolK_le {p : ℕ} (hp : 2 ≤ p) (s : ℕ) : poolK p s ≤ p ^ 3 * poolP p s := by
  have hP := poolP_pos hp s
  unfold poolK poolKM
  split_ifs with h2 h
  · show 4 * poolP p s ≤ p ^ 3 * poolP p s
    subst h2; norm_num; omega
  · show p ^ 2 * poolP p s ≤ p ^ 3 * poolP p s
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  · show p * (p ^ 2 * poolP p s) ≤ p ^ 3 * poolP p s
    rw [← mul_assoc, ← pow_succ']

/-- Slack: `K_s + 2 P_s ≤ M_s` (for a prime `p`). -/
theorem pool_slack {p : ℕ} (hp : p.Prime) (s : ℕ) : poolK p s + 2 * poolP p s ≤ poolM p s := by
  have hp2 := hp.two_le
  have hP := poolP_pos hp2 s
  unfold poolK poolM poolKM
  split_ifs with h2 h
  · simp only; omega
  · exact h
  · simp only
    set P := poolP p s
    set K₀ := p ^ 2 * P with hK₀
    have hodd : Odd p := hp.eq_two_or_odd'.resolve_left h2
    have hp3 : 3 ≤ p := by
      rcases hodd with ⟨k, hk⟩; omega
    have hK₀pos : 0 < K₀ := by positivity
    have hM₀gt : K₀ < dyadicAbove K₀ := dyadicAbove_gt K₀
    have hfail : dyadicAbove K₀ < K₀ + 2 * P := by omega
    have hpP : 2 * p * P ≤ K₀ := by
      rw [hK₀, sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    -- `(p - 1) M₀ < p K₀`
    have hkey : (p - 1) * dyadicAbove K₀ < p * K₀ := by
      have h1 : p * dyadicAbove K₀ < p * K₀ + 2 * p * P := by
        have := Nat.mul_lt_mul_of_pos_left hfail (by omega : 0 < p)
        calc p * dyadicAbove K₀ < p * (K₀ + 2 * P) := this
          _ = p * K₀ + 2 * p * P := by ring
      have h2 : (p - 1) * dyadicAbove K₀ + dyadicAbove K₀ = p * dyadicAbove K₀ := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    set M₀ := dyadicAbove K₀ with hM₀
    set M := dyadicAbove (p * K₀) with hM
    have hMgt : p * K₀ < M := dyadicAbove_gt _
    -- `M = M₀ * g` with `g = 2 ^ (f - e)` and `g ≥ p + 1`
    have hM₀def : M₀ = 2 ^ (Nat.log 2 K₀ + 1) := rfl
    have hMdef : M = 2 ^ (Nat.log 2 (p * K₀) + 1) := rfl
    have hlt : M₀ < M := by
      have : 2 * M₀ ≤ (p - 1) * M₀ := Nat.mul_le_mul_right _ (by omega)
      omega
    have hexp : Nat.log 2 K₀ + 1 < Nat.log 2 (p * K₀) + 1 := by
      rw [hM₀def, hMdef] at hlt
      exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt
    set g := 2 ^ (Nat.log 2 (p * K₀) - Nat.log 2 K₀) with hg
    have hMg : M = M₀ * g := by
      rw [hMdef, hM₀def, hg, ← pow_add]; congr 1; omega
    have hgeven : Even g := by
      rw [hg]; exact (Nat.even_pow' (by omega)).mpr even_two
    have hgp : p - 1 < g := by
      have h1 : M₀ * (p - 1) < M₀ * g := by
        rw [← hMg, mul_comm]; omega
      exact Nat.lt_of_mul_lt_mul_left h1
    have hgne : g ≠ p := by
      intro h; rw [h] at hgeven; exact (Nat.not_even_iff_odd.mpr hodd) hgeven
    have hg1 : p + 1 ≤ g := by omega
    have hM₀K : K₀ ≤ M₀ := le_of_lt hM₀gt
    have h2P : 2 * P ≤ M₀ := by
      have : 2 * P ≤ K₀ := by
        calc 2 * P ≤ 2 * p * P := Nat.mul_le_mul_right _ (by omega)
          _ ≤ K₀ := hpP
      omega
    calc p * K₀ + 2 * P ≤ p * M₀ + M₀ := by
          have := Nat.mul_le_mul_left p hM₀K; omega
      _ = M₀ * (p + 1) := by ring
      _ ≤ M₀ * g := Nat.mul_le_mul_left _ hg1
      _ = M := hMg.symm

/-! ## Budget -/

/-- Oracle contacts of all jobs through level `s`: level `i` has `2 ^ i` jobs, each running
`2 ^ i` steps. -/
def contacts (s : ℕ) : ℕ := ∑ i ∈ range s, 2 ^ (i + 1) * 2 ^ (i + 1)

theorem three_mul_contacts (s : ℕ) : 3 * contacts s + 4 = 4 ^ (s + 1) := by
  induction s with
  | zero => simp [contacts]
  | succ s ih =>
    unfold contacts at *
    rw [sum_range_succ, mul_add, add_right_comm, ih, ← mul_pow, pow_succ 4 (s + 1)]
    norm_num
    ring

/-- Fewer than `P_s` positions of a row at level `s` are ever locked. -/
theorem contacts_lt_poolP {p : ℕ} (hp : 2 ≤ p) (s : ℕ) : contacts s < poolP p s := by
  have h1 := three_mul_contacts s
  have h2 := poolP_gt hp s
  rw [pow_succ] at h1
  omega

/-- If fewer than `P` positions are lost, at least `K + P + 1 ≥ K + P - 1` remain. -/
theorem free_pool {K P M lost : ℕ} (hslack : K + 2 * P ≤ M) (hlost : lost < P) :
    K + P + 1 ≤ M - lost := by omega

/-- In an event window `[n, Q(n)]`, with `d = (p - 1) Q(n) < 8 * 4 ^ n`, the degree is below
`P_s` for every level `s ≥ n`. -/
theorem degree_lt_poolP {p : ℕ} (hp : 2 ≤ p) {d n s : ℕ} (hd : d < 8 * 4 ^ n) (hns : n ≤ s) :
    d < poolP p s := by
  have : 4 ^ n ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hns
  have := poolP_gt hp s
  omega

end LwppOracle

#print axioms LwppOracle.exists_interval
#print axioms LwppOracle.calPrime_eq
#print axioms LwppOracle.calPrime_le
#print axioms LwppOracle.pool_slack
#print axioms LwppOracle.poolM_le_two_mul
#print axioms LwppOracle.contacts_lt_poolP
#print axioms LwppOracle.degree_lt_poolP
