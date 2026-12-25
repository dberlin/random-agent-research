module
public import LinearGreedy
public import LinearCircuitWidth

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset

variable {m k N : ℕ}

namespace Greedy

/-- The pack after `t` updates, including the initial and terminal packs. -/
def state (e : Fin m ≃ Fin m) : ℕ → Multiset (Finset (Fin m) × ℕ)
  | 0 => pack (fun _ => 1)
  | t+1 => advance (state e t) (pick e (state e t))

/-- The trace emits exactly the columns of `run`, from any starting time. -/
theorem run_state (e : Fin m ≃ Fin m) (t : ℕ) (i : Fin k) :
    run e k (state e t) i = pick e (state e (t + i.val)) := by
  induction k generalizing t with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp [run]
    | succ i =>
      rw [run, Fin.cons_succ, ← state, ih, Fin.val_succ]
      congr 2
      omega

theorem state_spec (e : Fin m ≃ Fin m) (t : ℕ) :
    ∃ w : Finset (Fin m) → ℕ, state e t = pack w ∧ ∀ v, w v ≤ 3^t := by
  induction t with
  | zero => exact ⟨fun _ => 1, rfl, fun _ => by simp⟩
  | succ t ih =>
    obtain ⟨w, hw, bound⟩ := ih
    let x := pick e (state e t)
    refine ⟨fun v => w v * factor v x, ?_, fun v => ?_⟩
    · change advance (state e t) x = _
      rw [hw, advance, pack, Multiset.map_map]
      rfl
    · rw [pow_succ]
      exact Nat.mul_le_mul (bound v) (by unfold factor; split <;> decide)

theorem rows_card (m : ℕ) : (rows (Fin m)).card = 2^m - 1 := by
  rw [rows, card_erase_of_mem (by simp), card_powerset, card_univ, Fintype.card_fin]

/-- Each element is one updated row weight, with multiplicities retained. -/
def scoreTerms (w : Multiset (Finset (Fin m) × ℕ)) (x : Fin m → Bool) : Multiset ℕ :=
  w.map fun p => p.2 * factor p.1 x

theorem cost_eq_sum (w : Multiset (Finset (Fin m) × ℕ)) (x : Fin m → Bool) :
    cost w x = (scoreTerms w x).sum := rfl

/-- Charge one parity evaluation per summand in each binary candidate's score
and one per entry of the selected update. The current pack and pick are shared;
this counts scans, not reductions of Lean expressions or machine instructions. -/
def scans (e : Fin m ≃ Fin m) (k : ℕ) : ℕ :=
  ∑ t : Fin k, ((∑ i : Fin (2^m), (scoreTerms (state e t) (binary e i)).card) +
    (advance (state e t) (pick e (state e t))).card)

theorem scans_eq (e : Fin m ≃ Fin m) (k : ℕ) :
    scans e k = k * ((2^m + 1) * (2^m - 1)) := by
  have card (t : ℕ) : (state e t).card = 2^m - 1 := by
    obtain ⟨w, hw, _⟩ := state_spec e t
    rw [hw, pack, Multiset.card_map]
    exact rows_card m
  simp [scans, scoreTerms, advance, card, add_mul]

/-- Every partial accumulator, in any order, is bounded by the full score. -/
theorem partial_cost_le (e : Fin m ≃ Fin m) (t : ℕ) (x : Fin m → Bool)
    {s : Multiset ℕ} (hs : s ≤ scoreTerms (state e t) x) :
    s.sum ≤ cost (state e t) x ∧ cost (state e t) x ≤ (2^m - 1) * 3^(t+1) := by
  constructor
  · obtain ⟨r, hr⟩ := exists_add_of_le hs
    rw [cost_eq_sum, hr, Multiset.sum_add]
    exact Nat.le_add_right _ _
  · obtain ⟨w, hw, bound⟩ := state_spec e t
    rw [hw, cost, pack, Multiset.map_map, ← rows_card]
    change (∑ v ∈ rows (Fin m), w v * factor v x) ≤ _
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v _ => ?_
    rw [pow_succ]
    exact Nat.mul_le_mul (bound v) (by unfold factor; split <;> decide)

end Greedy

open Greedy

/-- Dense syndrome tabulation visits each (pattern, output bit, group) exactly
once, testing the pattern bit even if the corresponding sign is skipped. -/
def syndromeScans (m k : ℕ) : ℕ :=
  Fintype.card ((Fin k → Bool) × Fin m × Fin k)

theorem syndromeScans_eq (m k : ℕ) : syndromeScans m k = 2^k * (m * k) := by
  simp [syndromeScans]

private theorem dimensions (large : 16 ≤ depth N) : labels N ≤ N ∧ groups N ≤ N := by
  have g : groups N ≤ N :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have := (group_bound large).1
  omega

theorem candidate_bound (large : 16 ≤ depth N) : 2^labels N ≤ N^9 := by
  have n := base_size large
  have hm : labels N ≤ (Nat.log 2 N + 1) * 8 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans ?_
  rw [add_mul, one_mul, pow_add, pow_mul, pow_succ N 8]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : N ≠ 0)) _)
    (by omega)

/-- At most `m` sign reads per parity evaluation (including updates). -/
theorem greedy_scan_bound (large : 16 ≤ depth N) (e : Fin (labels N) ≃ Fin (labels N)) :
    scans e (groups N) ≤ N^19 ∧ scans e (groups N) * labels N ≤ N^20 := by
  obtain ⟨hm, hk⟩ := dimensions large
  have sq (a : ℕ) : (a + 1) * (a - 1) ≤ a^2 := by
    cases a with
    | zero => decide
    | succ a => rw [Nat.succ_sub_one]; nlinarith
  have h : scans e (groups N) ≤ N^19 := by
    rw [scans_eq]
    refine (Nat.mul_le_mul hk ((sq _).trans (Nat.pow_le_pow_left (candidate_bound large) 2))).trans_eq ?_
    ring
  exact ⟨h, (Nat.mul_le_mul h hm).trans_eq (pow_succ N 19).symm⟩

theorem syndrome_scan_bound (large : 16 ≤ depth N) :
    syndromeScans (labels N) (groups N) ≤ N^2050 := by
  obtain ⟨hm, hk⟩ := dimensions large
  rw [syndromeScans_eq, show (2050 : ℕ) = 2048 + 2 by decide, pow_add, sq]
  exact Nat.mul_le_mul (pattern_bound large) (Nat.mul_le_mul hm hk)

/-- Covers stored weights, every candidate score (hence also the winner), and
all partial sums, even allowing a hypothetical score at the terminal pack. -/
theorem greedy_integer_bound (large : 16 ≤ depth N) (e : Fin (labels N) ≃ Fin (labels N))
    {t : ℕ} (ht : t ≤ groups N) :
    (∀ p ∈ state e t, p.2 ≤ N^(2048*2)) ∧
    ∀ x : Fin (labels N) → Bool, cost (state e t) x ≤ N^(9 + (2048*2 + 1)) ∧
      ∀ s ≤ scoreTerms (state e t) x, s.sum ≤ N^(9 + (2048*2 + 1)) := by
  have h := pattern_bound large
  generalize 2048 = d at h ⊢
  have w : 3^t ≤ N^(d*2) := by
    rw [pow_mul]
    calc
      _ ≤ (2^2)^t := Nat.pow_le_pow_left (by decide) _
      _ = (2^t)^2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) ht).trans h) _
  constructor
  · obtain ⟨f, hf, bound⟩ := state_spec e t
    rw [hf, pack]
    intro p hp
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hp
    exact (bound v).trans w
  · intro x
    have b : cost (state e t) x ≤ N^(9 + (d*2 + 1)) := by
      refine (partial_cost_le e t x le_rfl).2.trans ?_
      rw [pow_succ, pow_add, pow_succ N (d*2)]
      exact Nat.mul_le_mul ((Nat.sub_le _ _).trans (candidate_bound large))
        (Nat.mul_le_mul w ((by decide : 3 ≤ 2^51).trans (base_size large)))
    exact ⟨b, fun _ hs => (partial_cost_le e t x hs).1.trans b⟩

#check Greedy.run_state
#print axioms Greedy.run_state
#check Greedy.state_spec
#print axioms Greedy.state_spec
#check Greedy.rows_card
#print axioms Greedy.rows_card
#check Greedy.cost_eq_sum
#print axioms Greedy.cost_eq_sum
#check Greedy.scans_eq
#print axioms Greedy.scans_eq
#check Greedy.partial_cost_le
#print axioms Greedy.partial_cost_le
#check candidate_bound
#print axioms candidate_bound
#check greedy_scan_bound
#print axioms greedy_scan_bound
#check greedy_integer_bound
#print axioms greedy_integer_bound
#check syndromeScans_eq
#print axioms syndromeScans_eq
#check syndrome_scan_bound
#print axioms syndrome_scan_bound
end PartialComposition.Secret.Linear
