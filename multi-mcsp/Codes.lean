module

public import Model
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace Multi
noncomputable section
open Finset
open scoped Classical

/-- A length-`4L` word gives one data bit per position and alphabet symbol. -/
abbrev CodeBit (n : ℕ) := Fin (4 * (Nat.log 2 n + 1)) × Fin 32

abbrev CodeWord (n : ℕ) := Fin (4 * (Nat.log 2 n + 1)) → Fin 32

namespace Greedy

abbrev Word (L : ℕ) := Fin (4 * L) → Fin 32

variable {L k : ℕ}

def agree (x y : Word L) := univ.filter fun i => x i = y i

/-- After fixing the letters in `T`, restriction to the complement is injective. -/
private theorem fixed_bound (x : Word L) (T : Finset (Fin (4 * L))) (hT : T.card = L) :
    (univ.filter fun y : Word L => T ⊆ agree y x).card ≤ 32 ^ (3 * L) := by
  let rest (y : Word L) : ↥(Tᶜ) → Fin 32 := fun i => y i
  calc
    _ ≤ (univ : Finset (↥(Tᶜ) → Fin 32)).card := by
      apply card_le_card_of_injOn rest (fun _ _ => mem_univ _)
      intro y hy z hz heq
      funext i
      by_cases hi : i ∈ T
      · have hyi := (mem_filter.mp ((mem_filter.mp hy).2 hi)).2
        have hzi := (mem_filter.mp ((mem_filter.mp hz).2 hi)).2
        exact hyi.trans hzi.symm
      · exact congrFun heq ⟨i, mem_compl.mpr hi⟩
    _ = _ := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        card_compl, Fintype.card_fin, hT, show 4 * L - L = 3 * L by omega]

private def bad (x : Word L) := univ.filter fun y => L ≤ (agree y x).card

/-- A forbidden word has some `L` matching positions; there are at most `2^(4L)` masks. -/
private theorem bad_bound (x : Word L) : (bad x).card ≤ 2 ^ (4 * L) * 32 ^ (3 * L) := by
  let masks := (univ : Finset (Fin (4 * L))).powersetCard L
  let fixed := fun T => univ.filter fun y : Word L => T ⊆ agree y x
  calc
    _ ≤ (masks.biUnion fixed).card := by
      apply card_le_card
      intro y hy
      obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (mem_filter.mp hy).2
      exact mem_biUnion.mpr ⟨T, mem_powersetCard_univ.mpr ht, mem_filter.mpr ⟨mem_univ _, hT⟩⟩
    _ ≤ masks.card * 32 ^ (3 * L) :=
      card_biUnion_le_card_mul _ _ _ fun T hT => fixed_bound x T (mem_powersetCard_univ.mp hT)
    _ ≤ _ := Nat.mul_le_mul_right _ (by
      simpa only [Fintype.card_finset, Fintype.card_fin] using card_le_univ masks)

/-- Test base-32 ranks directly. The union of forbidden sets is only used in the proof. -/
def available (prev : Fin k → Word L) : Finset (Fin (32 ^ (4 * L))) :=
  univ.filter fun r => ∀ i, (agree (finFunctionFinEquiv.symm r) (prev i)).card < L

theorem available_nonempty (prev : Fin k → Word L) (hk : k < 2 ^ L) :
    (available prev).Nonempty := by
  have h : (univ.biUnion fun i => bad (prev i)).card < (univ : Finset (Word L)).card := by
    calc
      _ ≤ (univ : Finset (Fin k)).card * (2 ^ (4 * L) * 32 ^ (3 * L)) :=
        card_biUnion_le_card_mul _ _ _ fun i _ => bad_bound (prev i)
      _ < 2 ^ L * (2 ^ (4 * L) * 32 ^ (3 * L)) := by
        rw [card_univ, Fintype.card_fin]
        exact Nat.mul_lt_mul_of_pos_right hk (by positivity)
      _ = _ := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          show (32 : ℕ) = 2 ^ 5 by decide, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨finFunctionFinEquiv y, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  intro i
  rw [Equiv.symm_apply_apply]
  exact lt_of_not_ge fun hi => hy (mem_biUnion.mpr ⟨i, mem_univ _,
    mem_filter.mpr ⟨mem_univ _, hi⟩⟩)

def first (prev : Fin k → Word L) (hk : k < 2 ^ L) : Word L :=
  finFunctionFinEquiv.symm ((available prev).min' (available_nonempty prev hk))

private theorem first_spec (prev : Fin k → Word L) (hk : k < 2 ^ L) :
    ∀ i, (agree (first prev hk) (prev i)).card < L :=
  (mem_filter.mp ((available prev).min'_mem (available_nonempty prev hk))).2

/-- At each stage prepend the least admissible rank to the previously built tuple. -/
def build (L : ℕ) : (k : ℕ) → k ≤ 2 ^ L → Fin k → Word L
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := build L k (Nat.le_of_succ_le hk)
    Fin.cons (α := fun _ => Word L) (first prev hk) prev

theorem build_agree (L k : ℕ) (hk : k ≤ 2 ^ L) :
    ∀ i j : Fin k, i ≠ j → (agree (build L k hk i) (build L k hk j)).card < L := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    rw [build]
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun h => (h rfl).elim
    · intro _
      rw [Fin.cons_zero, Fin.cons_succ]
      exact first_spec _ _ _
    · intro _
      rw [Fin.cons_succ, Fin.cons_zero]
      simpa only [agree, eq_comm] using first_spec (build L k (Nat.le_of_succ_le hk)) hk ‹Fin k›
    · intro h
      rw [Fin.cons_succ, Fin.cons_succ]
      exact ih _ _ _ (fun e => h (congrArg Fin.succ e))

/-- A union of four sets of at most `L-1` positions cannot cover all `4L` positions. -/
theorem one_hot_separates (hL : 0 < L) (w : Fin k → Word L)
    (hw : ∀ i j, i ≠ j → (agree (w i) (w j)).card < L) :
    Separates (fun v => univ.filter fun p : Fin (4 * L) × Fin 32 => p.2 = w v p.1) := by
  intro v B hB hv hsub
  let ties := fun u => agree (w v) (w u)
  have cover : univ ⊆ B.biUnion ties := by
    intro i hi
    let _ : DecidableEq (Fin (4 * L) × Fin 32) := fun a b => Classical.propDecidable (a = b)
    obtain ⟨u, hu, he⟩ := mem_biUnion.mp (hsub (x := (i, w v i)) (mem_filter.mpr ⟨mem_univ _, rfl⟩))
    exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hi, (mem_filter.mp he).2⟩⟩
  have bound : ∀ u ∈ B, (ties u).card ≤ L - 1 := by
    intro u hu
    have ht := hw v u (fun e => hv (e ▸ hu))
    exact Nat.le_sub_one_of_lt ht
  have h := (card_le_card cover).trans ((card_biUnion_le_card_mul B ties _ bound).trans
    (Nat.mul_le_mul_right _ hB))
  rw [card_univ, Fintype.card_fin] at h
  omega

end Greedy

def code (n : ℕ) (v : Fin n) : Finset (CodeBit n) :=
  let w := Greedy.build (Nat.log 2 n + 1) n (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  univ.filter fun p => p.2 = w v p.1

theorem code_separates (n : ℕ) : Separates (code n) :=
  Greedy.one_hot_separates (Nat.succ_pos _) _ (Greedy.build_agree (Nat.log 2 n + 1) n
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)

theorem card_codeBit (n : ℕ) : Fintype.card (CodeBit n) = 128 * (Nat.log 2 n + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

private theorem pow_log_succ_le {n : ℕ} (hn : 2 ≤ n) : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

/-- Number of candidate ranks scanned at each greedy step. -/
theorem card_codeWord_le {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (CodeWord n) ≤ (2 * n) ^ 20 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show (32 : ℕ) = 2 ^ 5 by decide, ← pow_mul,
    show 5 * (4 * (Nat.log 2 n + 1)) = (Nat.log 2 n + 1) * 20 by omega, pow_mul]
  exact Nat.pow_le_pow_left (pow_log_succ_le hn) _

/-- Truth-table rows, including the guard bit. -/
theorem code_rows_le {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (Bool × Finset (CodeBit n)) ≤ 2 * (2 * n) ^ 128 := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, card_codeBit,
    Nat.mul_comm 128, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_log_succ_le hn) _)

end
end Multi
