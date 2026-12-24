module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.ByContra

@[expose] public section

namespace SymmetricPeriods

variable {K : Type*} [Field K]

/-- One contraction uses two consecutive weights. Only starts with every
    argument inside the given finite window will be used. -/
def diff (a : K) (f : ℕ → K) (i : ℕ) := f (i+1) - a * f i

def contract : List K → (ℕ → K) → (ℕ → K)
  | [], f => f
  | a :: l, f => contract l (diff a f)

theorem contract_append (l t : List K) (f : ℕ → K) :
    contract (l ++ t) f = contract t (contract l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => exact ih (diff a f)

theorem contract_diff (l : List K) (a : K) (f : ℕ → K) :
    contract l (diff a f) = diff a (contract l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    have swap : diff b (diff a f) = diff a (diff b f) := by
      funext i; unfold diff; ring
    rw [contract, swap, ih, contract]

/-- Two distinct roots cannot both annihilate a nonzero string of length
    at least the sum of the multiplicities. The last fitting start matters. -/
theorem recover {a b : K} (ne : a ≠ b) (f : ℕ → K) (u v n : ℕ)
    (size : u + v ≤ n)
    (left : ∀ i, i + u < n → contract (List.replicate u a) f i = 0)
    (right : ∀ i, i + v < n → contract (List.replicate v b) f i = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n generalizing f u v with
  | zero => omega
  | succ n ih =>
    cases u with
    | zero => exact left
    | succ u =>
      cases v with
      | zero => exact right
      | succ v =>
        have A := ih (diff a f) u (v+1) (by omega)
          (fun i hi => by
            simpa only [List.replicate_succ, contract] using left i (by omega))
          (fun i hi => by rw [contract_diff, diff, right _ (by omega), right _ (by omega)]; ring)
        have B := ih (diff b f) (u+1) v (by omega)
          (fun i hi => by rw [contract_diff, diff, left _ (by omega), left _ (by omega)]; ring)
          (fun i hi => by
            simpa only [List.replicate_succ, contract] using right i (by omega))
        have early (i : ℕ) (hi : i < n) : f i = 0 := by
          have eq := (sub_eq_zero.mp (A i hi)).symm.trans (sub_eq_zero.mp (B i hi))
          exact (mul_eq_zero.mp ((sub_mul a b (f i)).trans (sub_eq_zero.mpr eq))).resolve_left
            (sub_ne_zero.mpr ne)
        intro i hi
        by_cases h : i < n
        · exact early i h
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
        rw [sub_eq_zero.mp (A j (by omega)), early j (by omega), mul_zero]

variable [DecidableEq K]

/-- Leave exactly one root unused and spend `e` copies of every other
    root. The witness index is inside the contracted window, not an
    evaluation of a continuation of the weight sequence. -/
theorem eliminate (s : Finset K) (e n : ℕ) (f : ℕ → K) (roots : s.Nonempty)
    (size : s.card * e ≤ n) (live : ∃ i, i < n ∧ f i ≠ 0) :
    ∃ a ∈ s, ∃ l : List K, l.length = (s.card - 1) * e ∧
      (∀ b, l.count b = if b ∈ s ∧ b ≠ a then e else 0) ∧
      ∃ i, i + l.length < n ∧ contract l f i ≠ 0 := by
  induction hk : s.card generalizing s n f with
  | zero => exact absurd hk (Nat.ne_of_gt (Finset.card_pos.mpr roots))
  | succ k ih =>
    by_cases small : k = 0
    · subst k
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hk
      refine ⟨a, by simp, [], by simp, fun b => ?_, ?_⟩
      · simp
      · simpa only [List.length_nil, Nat.add_zero, contract] using live
    obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
    have fit : k * e + e ≤ n := by simpa only [hk, Nat.succ_mul] using size
    have two : e + e ≤ n := by
      have h := Nat.mul_le_mul_right e (show 1 ≤ k by omega)
      rw [one_mul] at h
      omega
    have pick : ∃ c ∈ s, ∃ i, i + e < n ∧ contract (List.replicate e c) f i ≠ 0 := by
      by_contra! dead
      obtain ⟨i, hi, ok⟩ := live
      exact ok (recover ne f e e n two (dead a ha) (dead b hb) i hi)
    obtain ⟨c, hc, j, hj, ok⟩ := pick
    have card : (s.erase c).card = k := by rw [Finset.card_erase_of_mem hc, hk]; rfl
    obtain ⟨d, hd, l, len, count, i, hi, nz⟩ := ih (s.erase c) (n-e)
      (contract (List.replicate e c) f) (Finset.card_pos.mp (by omega))
      (by rw [card]; omega) ⟨j, by omega, ok⟩ card
    obtain ⟨dc, ds⟩ := Finset.mem_erase.mp hd
    refine ⟨d, ds, List.replicate e c ++ l, ?_, ?_, i, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate, len, Nat.succ_sub_one, Nat.add_comm,
        ← Nat.succ_mul, show (k - 1).succ = k by omega]
    · intro x
      rw [List.count_append, List.count_replicate, count]
      by_cases eq : x = c
      · subst x; simp [hc, Ne.symm dc]
      · simp [eq, Ne.symm eq]
    · rw [List.length_append, List.length_replicate]; omega
    · rwa [contract_append]

end SymmetricPeriods
