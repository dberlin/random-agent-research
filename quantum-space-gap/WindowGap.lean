module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log

/-! From short overflow continuations to large peaks in every sufficiently
long window. Only the upper budget, never the peaks, must be nondecreasing. -/

@[expose] public section
namespace QuantumSpaceGap

variable {α : Type*} [Fintype α]

/-- The worst space at length `n`, given the finite essential supremum of
space on each input. An empty set of words contributes zero. -/
noncomputable def worstCase (peak : List α → ℕ) (n : ℕ) : ℕ :=
  Finset.univ.sup fun w : Fin n → α => peak (List.ofFn w)

theorem lt_worstCase_iff {peak : List α → ℕ} {S n : ℕ} :
    S < worstCase peak n ↔ ∃ w : List α, w.length = n ∧ S < peak w := by
  rw [worstCase, Finset.lt_sup_iff]
  constructor
  · rintro ⟨w, _, h⟩
    exact ⟨List.ofFn w, List.length_ofFn, h⟩
  · rintro ⟨w, rfl, h⟩
    exact ⟨w.get, Finset.mem_univ _, by rwa [List.ofFn_get]⟩

/-- Keep the first `m` letters of an overflow word and shorten only the suffix. -/
theorem overflow_window_of_short_continuation {peak : List α → ℕ} {S H : ℕ}
    (short : ∀ x y, S < peak (x ++ y) → ∃ z, z.length < H ∧ S < peak (x ++ z))
    (m : ℕ) (later : ∃ n ≥ m, S < worstCase peak n) :
    ∃ n, m ≤ n ∧ n < m + H ∧ S < worstCase peak n := by
  obtain ⟨n, hn, h⟩ := later
  obtain ⟨w, rfl, hw⟩ := lt_worstCase_iff.mp h
  obtain ⟨z, hz, hpeak⟩ := short (w.take m) (w.drop m) (by rwa [List.take_append_drop])
  refine ⟨_, ?_, ?_, lt_worstCase_iff.mpr ⟨w.take m ++ z, rfl, hpeak⟩⟩
  all_goals rw [List.length_append, List.length_take, min_eq_left hn]; omega

private theorem unbounded_tail {u : ℕ → ℕ} (unbounded : ∀ B, ∃ n, B < u n) (S m : ℕ) :
    ∃ n ≥ m, S < u n := by
  obtain ⟨n, hn⟩ := unbounded (max S ((Finset.range m).sup u))
  refine ⟨n, ?_, (le_max_left ..).trans_lt hn⟩
  by_contra! h
  exact hn.not_ge ((Finset.le_sup (Finset.mem_range.mpr h)).trans (le_max_right ..))

theorem width_bound {S d C : ℕ} (hS : 1 ≤ S) (hd : d ≤ 2 ^ (C * (S + 1))) :
    (2 * d + 1).choose d ≤ 2 ^ (2 ^ ((2 * C + 2) * S)) := by
  have hexp : C * (S + 1) + 2 ≤ (2 * C + 2) * S := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
    have := Nat.le_mul_of_pos_right C hS
    omega
  calc
    (2 * d + 1).choose d ≤ 2 ^ (2 * d + 1) := by
      rw [← Nat.sum_range_choose]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    _ ≤ 2 ^ (2 ^ ((2 * C + 2) * S)) := by
      apply Nat.pow_le_pow_right (by decide)
      refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
      rw [Nat.pow_add]
      have := Nat.one_le_pow (C * (S + 1)) 2 (by decide)
      omega

private theorem double_log_ge {k L : ℕ} (h : 2 ^ (2 ^ k) ≤ L) :
    k ≤ Nat.log 2 (Nat.log 2 L) :=
  Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide) h)

/-- Theorem 1. A single threshold works for all starting lengths `m`.
The witness formulation avoids choosing a maximizer of the window. -/
theorem window_gap {u D : ℕ → ℕ} {C : ℕ}
    (short : ∀ S ≥ 1, ∀ m, (∃ n ≥ m, S < u n) →
      ∃ n, m ≤ n ∧ n < m + (2 * D S + 1).choose (D S) ∧ S < u n)
    (growth : ∀ S ≥ 1, D S ≤ 2 ^ (C * (S + 1)))
    (unbounded : ∀ B, ∃ n, B < u n) :
    ∃ K : ℕ, 0 < K ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ m : ℕ,
      ∃ n, m ≤ n ∧ n < m + L ∧ Nat.log 2 (Nat.log 2 L) ≤ K * u n := by
  let K := 2 * C + 2
  have hK : 0 < K := by unfold K; omega
  refine ⟨K, hK, 2 ^ (2 ^ K), ?_⟩
  intro L hL m
  let S := Nat.log 2 (Nat.log 2 L) / K
  have hS : 1 ≤ S := Nat.div_pos (double_log_ge hL) hK
  have hlog : 0 < Nat.log 2 L := (Nat.pow_pos (by decide : 0 < 2)).trans_le
    (Nat.le_log_of_pow_le (by decide) hL)
  have hpos : 0 < L := (Nat.pow_pos (by decide : 0 < 2)).trans_le hL
  have fits : (2 * D S + 1).choose (D S) ≤ L :=
    (width_bound hS (growth S hS)).trans (Nat.pow_le_of_le_log hpos.ne'
      (Nat.pow_le_of_le_log hlog.ne' (Nat.mul_div_le _ K)))
  obtain ⟨n, hmn, hn, hu⟩ := short S hS m (unbounded_tail unbounded S m)
  exact ⟨n, hmn, hn.trans_le (Nat.add_le_add_left fits m),
    (Nat.lt_mul_div_succ _ hK).le.trans (Nat.mul_le_mul_left K hu)⟩

/-- Even an eventual affine upper bound suffices. The large peak in `[0,n)`
eventually exceeds both the exceptional initial values and the additive term. -/
theorem budget_omega_double_log {u s : ℕ → ℕ}
    (gap : ∃ K : ℕ, 0 < K ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ m : ℕ,
      ∃ n, m ≤ n ∧ n < m + L ∧ Nat.log 2 (Nat.log 2 L) ≤ K * u n)
    (mono : Monotone s) (dom : ∃ A B N : ℕ, ∀ n ≥ N, u n ≤ A * s n + B) :
    ∃ M : ℕ, 0 < M ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, Nat.log 2 (Nat.log 2 n) ≤ M * s n := by
  obtain ⟨K, hK, L₀, window⟩ := gap
  obtain ⟨A, B, N, upper⟩ := dom
  let b := max B ((Finset.range N).sup u)
  refine ⟨K * (A + B + 1), Nat.mul_pos hK (Nat.succ_pos _),
    max L₀ (2 ^ (2 ^ (K * b + 1))), ?_⟩
  intro n hn
  obtain ⟨i, _, hi, hpeak⟩ := window n ((le_max_left ..).trans hn) 0
  rw [Nat.zero_add] at hi
  have large : b < u i := by
    have h := (double_log_ge ((le_max_right ..).trans hn)).trans hpeak
    exact Nat.lt_of_not_ge fun h' => (Nat.not_succ_le_self _)
      (h.trans (Nat.mul_le_mul_left K h'))
  have late : N ≤ i := by
    by_contra! h
    exact large.not_ge ((Finset.le_sup (Finset.mem_range.mpr h)).trans (le_max_right ..))
  have bound := upper i late
  have pos : 0 < s i := by
    have : B < u i := (le_max_left ..).trans_lt large
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero, Nat.zero_add] at bound
    exact this.not_ge bound
  rw [Nat.mul_assoc]
  refine hpeak.trans (Nat.mul_le_mul_left K (le_trans ?_ (Nat.mul_le_mul_left _ (mono hi.le))))
  rw [Nat.add_mul, Nat.add_mul]
  have := Nat.le_mul_of_pos_right B pos
  omega

end QuantumSpaceGap
