module

public import UniformCounter

@[expose] public section

namespace VectorScores.Printer

/-- This program has only two settings, not an oracle for an arbitrary specification. -/
def family (second : Bool) : Spec := if second then spec2 else spec1

def positions (second : Bool) (k : ℕ) := 16 * (family second).words k

/-- Start at the binary length of the unary input count and compare successive
lengths downwards, stopping at the first fit. In particular no trial forms `4^N`. -/
def search (second : Bool) (N : ℕ) : ℕ :=
  Nat.findGreatest (fun i => 4 ≤ i ∧ (family second).len i ≤ N) (Nat.size N)

theorem search_le (second : Bool) (N : ℕ) : search second N ≤ Nat.size N :=
  Nat.findGreatest_le _

theorem search_eq (second : Bool) (N : ℕ) : search second N = (family second).scale N := by
  let S := family second
  unfold search Spec.scale
  rw [Nat.findGreatest_eq_iff]
  have h := Nat.findGreatest_eq_iff.mp
    (show Nat.findGreatest (fun i => 4 ≤ i ∧ S.len i ≤ N) N = S.scale N from rfl)
  refine ⟨?_, h.2.1, fun i hi _ hfit => h.2.2 hi ((S.le_len i).trans hfit.2) hfit⟩
  change S.scale N ≤ Nat.size N
  by_cases hz : S.scale N = 0
  · omega
  have hl := (h.2.1 hz).2
  have h₁ : 2 ^ S.scale N ≤ 2 ^ S.scale N * 2 ^ S.scale N :=
    Nat.le_mul_of_pos_right _ (by positivity)
  apply le_of_lt
  rw [Nat.lt_size]
  unfold Spec.len varCount at hl
  omega

private theorem size_mul (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  rw [Nat.size_le, pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.lt_size_self x).le)
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self y) (by positivity))

private theorem size_add (x y : ℕ) : Nat.size (x + y) ≤ Nat.size x + Nat.size y + 1 := by
  rw [Nat.size_le, pow_succ, mul_two]
  exact Nat.add_lt_add (lt_of_lt_of_le (Nat.lt_size_self x)
    (Nat.pow_le_pow_right (by decide) (by omega))) (lt_of_lt_of_le (Nat.lt_size_self y)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem size_power (x i : ℕ) : Nat.size (x ^ i) ≤ i * Nat.size x + 1 := by
  induction i with
  | zero => rw [pow_zero, zero_mul]; decide
  | succ i ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (size_mul _ _).trans (by omega)

private theorem size_self (i : ℕ) : Nat.size i ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self

/-- Every candidate length and both of its address/auxiliary counts fit a fixed
multiple of the candidate counter's value in bits, even for failed probes. -/
theorem probe_bits (second : Bool) (k : ℕ) :
    Nat.size ((family second).len k) ≤ 32 * (k + 1) ∧
    Nat.size (positions second k) ≤ 32 * (k + 1) ∧
    Nat.size ((family second).aux k) ≤ 32 * (k + 1) := by
  have h4 := size_power 4 k
  rw [show Nat.size 4 = 3 by decide] at h4
  have h2 := size_power k 2
  have h3 := size_power k 3
  have h₄ := size_power k 4
  have hk := size_self k
  have ha := size_mul 2 (4 ^ k)
  have hb := size_mul 104 (k ^ 3)
  have hc := size_mul 192 (k ^ 4)
  have hd := size_add (2 * 4 ^ k) (104 * k ^ 3)
  have he := size_add (2 * 4 ^ k) (192 * k ^ 4)
  have hf := size_mul 16 (2 * k ^ 2)
  have hg := size_mul 16 (4 * k ^ 3)
  have hh := size_mul 2 (k ^ 2)
  have hi := size_mul 4 (k ^ 3)
  have hj := size_mul 8 (k ^ 3)
  have : Nat.size 104 = 7 := by decide
  have : Nat.size 192 = 8 := by decide
  have : Nat.size 16 = 5 := by decide
  have : Nat.size 8 = 4 := by decide
  have : Nat.size 4 = 3 := by decide
  have : Nat.size 2 = 2 := by decide
  have : Nat.size 0 = 0 := by decide
  cases second
  · change Nat.size (spec1.len k) ≤ _ ∧ Nat.size (16 * (2 * k ^ 2)) ≤ _ ∧
      Nat.size (8 * k ^ 3) ≤ _
    rw [spec1_len]; omega
  · change Nat.size (spec2.len k) ≤ _ ∧ Nat.size (16 * (4 * k ^ 3)) ≤ _ ∧ Nat.size 0 ≤ _
    rw [spec2_len]; omega

/-- Binary size of the largest live parameter field. In particular the `b*w`-bit
minterm is costed in full, not as a single bit or an external lookup. -/
theorem field_bits {k : ℕ} (hk : 4 ≤ k) :
    Nat.size (bP k ^ 8) ≤ E8 + 2 * k + 1 ∧ Nat.size (bP k) ≤ E8 + 2 * k + 1 ∧
    Nat.size (wdP k) ≤ E8 + 2 * k + 1 ∧ wdP k ≤ E8 + 2 * k ∧
    wdP k * bP k ≤ E8 + 2 * k := by
  have h := expo_le (show 1 ≤ k by omega)
  have h₁ := size_self (wdP k)
  unfold bP
  rw [← pow_mul, Nat.size_pow, Nat.size_pow]
  omega

/-- Register width for the gate loop, the active port loop, and the arithmetic
scratch registers. It includes even the transient child index before taking its
remainder and the partial sum *before* any bit is selected. -/
def bits (N : ℕ) := 512 * (E8 + 1) * Nat.size (N + 1)

private theorem allowance (N : ℕ) {k : ℕ} (hk : k ≤ Nat.size N) :
    300 * (E8 + k + 1) ≤ bits N := by
  have h₁ : Nat.size N ≤ Nat.size (N + 1) := Nat.size_le_size (Nat.le_succ N)
  have h₂ : 0 < Nat.size (N + 1) := Nat.size_pos.mpr (by omega)
  unfold bits E8
  omega

theorem scalar_bits (N : ℕ) : Nat.size N ≤ bits N := by
  have := allowance N (le_refl _)
  omega

theorem search_bits {N k : ℕ} (second : Bool) (hk : k ≤ Nat.size N) :
    Nat.size ((family second).len k) ≤ bits N ∧ Nat.size (positions second k) ≤ bits N ∧
    Nat.size ((family second).aux k) ≤ bits N ∧ Nat.size (2 ^ k) ≤ bits N := by
  have := allowance N hk
  obtain ⟨h₁, h₂, h₃⟩ := probe_bits second k
  rw [Nat.size_pow]
  omega

abbrev G (second : Bool) (k : ℕ) := Gate k (positions second k) (bP k) 8 (wdP k)

/-- The number of bits needed for each active loop counter and the two nontrivial
scratch computations. This bound holds at *every* step, including silent ports. -/
theorem run_bits {N k : ℕ} (second : Bool) (hk : 4 ≤ k) (hkn : k ≤ Nat.size N) :
    Nat.size (gates k (positions second k) (bP k) (wdP k)).limit ≤ bits N ∧
    (∀ g : G second k, Nat.size (ports g).2.limit ≤ bits N) ∧
    (∀ (c : Fin (bP k) → Fin (2 ^ wdP k)) (i : ℕ), i ≤ bP k →
      Nat.size (scan c i) ≤ bits N) ∧
    (∀ (i : Fin (bP k ^ 8)) (r : Fin (bP k)), Nat.size (bP k * i.val + r.val) ≤ bits N) := by
  have allowance' := allowance N hkn
  have hm := (probe_bits second k).2.1
  obtain ⟨hA,hb,hw,hW,hB⟩ := field_bits hk
  have h3 : Nat.size 3 = 2 := by decide
  have h8 : Nat.size 8 = 4 := by decide
  have h9 : Nat.size 9 = 4 := by decide
  have hsize := size_self k
  refine ⟨(Counter.terminal _).trans ?_, fun g => (Counter.terminal _).trans ?_, ?_, ?_⟩
  · simp only [gates, Counter.width, Nat.size_pow]
    omega
  · rcases g with s | g | a | a | a | p | a | a | a | u <;>
      simp only [ports, Counter.width, Nat.size_pow] <;> omega
  · intro c i hi
    refine (Nat.size_le_size (scan_le c hi)).trans ((size_mul _ _).trans ?_)
    rw [Nat.size_pow]
    omega
  · intro i r
    have hi := (size_mul (bP k) i.val).trans
      (Nat.add_le_add_left (Nat.size_le_size i.isLt.le) _)
    have hr := Nat.size_le_size r.isLt.le
    exact (size_add _ _).trans (by omega)

end VectorScores.Printer
