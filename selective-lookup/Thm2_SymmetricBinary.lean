module

public import Circuit

/-! Binary multiplicities at a symmetric gate (Paper, Counting local rules). -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.SymmetricTop
open Finset
noncomputable section

/-- Bit `i` gets a block of `2 ^ i` copies. The empty word has no pins. -/
def pins (l : ℕ) : ℕ → List Pin
  | 0 => []
  | n + 1 => pins l n ++ List.replicate (2 ^ n) (.wire l n false)

theorem pins_mem {l n : ℕ} {p : Pin} (hp : p ∈ pins l n) :
    ∃ i < n, p = .wire l i false := by
  induction n with
  | zero => simp [pins] at hp
  | succ n ih =>
    rw [pins, List.mem_append] at hp
    rcases hp with h | h
    · obtain ⟨i, hi, rfl⟩ := ih h
      exact ⟨i, by omega, rfl⟩
    · exact ⟨n, Nat.lt_succ_self _, (List.mem_replicate.mp h).2⟩

theorem pins_length (l n : ℕ) : (pins l n).length + 1 = 2 ^ n := by
  induction n with
  | zero => simp [pins]
  | succ n ih =>
    rw [pins, List.length_append, List.length_replicate, pow_succ]
    omega

/-- Count the true positions, not the distinct true sources. -/
theorem count_positions (L : List Pin) (v : Pin → Bool) :
    (univ.filter fun j : Fin L.length => v (L.get j) = true).card =
      (L.filter v).length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [Finset.card_filter]
    refine (Fin.sum_univ_succ (fun j : Fin (L.length + 1) =>
      if v ((p :: L).get j) then 1 else (0 : ℕ))).trans ?_
    rw [Finset.card_filter] at ih
    change (if v p then 1 else 0) + (∑ j : Fin L.length, if v (L.get j) then 1 else 0) = _
    rw [ih]
    cases h : v p <;> simp [h, Nat.add_comm]

def code (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => code x n + if x n then 2 ^ n else 0

theorem pins_count (l n : ℕ) (v : Pin → Bool) :
    ((pins l n).filter v).length = code (fun i => v (.wire l i false)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pins, List.filter_append, List.length_append, ih, code]
    cases h : v (.wire l n false) <;> simp [h]

theorem code_lt (x : ℕ → Bool) (n : ℕ) : code x n < 2 ^ n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code, pow_succ]
    split <;> omega

theorem code_eq {x y : ℕ → Bool} {n : ℕ} :
    code x n = code y n ↔ ∀ i < n, x i = y i := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code, code]
    constructor
    · intro h
      have hx := code_lt x n
      have hy := code_lt y n
      have he : x n = y n := by
        cases h₁ : x n <;> cases h₂ : y n <;> simp [h₁, h₂] at h ⊢ <;> omega
      rw [he, Nat.add_right_cancel_iff] at h
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
      · exact he
      · exact ih.mp h i hl
    · intro h
      rw [ih.mpr (fun i hi => h i (by omega)), h n (by omega)]

/-- The zero-input convention is the constant value at count zero. -/
def top (l n : ℕ) (f : ℕ → Bool) : UpperGate := ⟨pins l n, .symmetric f⟩

theorem top_val (l n : ℕ) (f : ℕ → Bool) (prev : ℕ → ℕ → Bool) :
    (top l n f).val prev = f (code (prev l) n) := by
  unfold top UpperGate.val
  simp only [Rule.val, count_positions _ (Pin.val prev), pins_count]
  simp [Pin.val]

theorem top_empty (l : ℕ) (f : ℕ → Bool) (prev : ℕ → ℕ → Bool) :
    (top l 0 f).pins = [] ∧ (top l 0 f).val prev = f 0 := by
  simp [top_val, code, show (top l 0 f).pins = [] from rfl]

#print axioms code_eq
#print axioms top_val
#print axioms top_empty
end
end SelectiveLookup.SymmetricTop
