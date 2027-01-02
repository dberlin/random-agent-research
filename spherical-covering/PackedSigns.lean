module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace SphericalCovering.PackedSigns
open Finset

/-! Signed radix certificates. A whole plane of coefficient inequalities is
checked with one mask. Both the support length and the no-carry bound are
hypotheses of the soundness theorem, not promises made by the encoder. -/

def radix (w : ℕ) := 2^(w+1)

def pack (w n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, (radix w : ℤ)^i * f i

def ones (w n : ℕ) := (radix w ^ n - 1) / (radix w - 1)

def mask (w n : ℕ) := ones w n * 2^w

def nonneg (w n : ℕ) (z : ℤ) : Bool :=
  let g := mask w n
  ((g + z : ℤ).toNat &&& g) == g

def fits (w n : ℕ) (z e : ℤ) := nonneg w n (e+z) && nonneg w n (e-z)

private theorem radix_eq (w : ℕ) : radix w = 2^w * 2 := pow_succ 2 w

theorem ones_eq (w n : ℕ) : ones w n = ∑ i ∈ range n, radix w ^ i := by
  apply (Nat.geomSum_eq _ n).symm
  rw [radix_eq]; have := Nat.two_pow_pos w; omega

def natural (w n : ℕ) (a : ℕ → ℕ) := ∑ i ∈ range n, radix w^i * a i

theorem bit (w n : ℕ) (a : ℕ → ℕ) (ha : ∀ i < n, a i < radix w) (i : ℕ) (hi : i < n) :
    (natural w n a).testBit ((w+1)*i+w) = true ↔ 2^w ≤ a i := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    have h₀ := ha 0 (Nat.zero_lt_succ n)
    have hr : 0 < radix w := Nat.two_pow_pos _
    let t := natural w n fun j => a (j+1)
    have hp : natural w (n+1) a = a 0 + radix w * t := by
      unfold t natural
      rw [sum_range_succ', pow_zero, one_mul, add_comm, mul_sum]
      exact congrArg (a 0 + ·) (sum_congr rfl fun j _ => by rw [pow_succ', mul_assoc])
    rw [hp]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      rw [radix_eq] at h₀ ⊢
      rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.add_mul_mod_self_left]
      by_cases h : 2^w ≤ a 0
      · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
        exact iff_of_true rfl h
      · rw [Nat.div_eq_of_lt (by omega)]
        simp [h]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm _ (w+1), Nat.add_assoc, ← Nat.testBit_shiftRight,
        Nat.shiftRight_eq_div_pow]
      change ((a 0 + radix w*t) / radix w).testBit _ = true ↔ _
      rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt h₀, Nat.zero_add]
      exact ih (fun j => a (j+1)) (fun j hj => ha _ (by omega)) i (by omega)

private theorem shifted (w n : ℕ) (f : ℕ → ℤ) (hf : ∀ i < n, |f i| < (2:ℤ)^w) :
    ((mask w n : ℤ) + pack w n f).toNat = natural w n (fun i => ((2:ℤ)^w + f i).toNat) := by
  suffices (mask w n : ℤ) + pack w n f =
      (natural w n (fun i => ((2:ℤ)^w + f i).toNat) : ℤ) by rw [this, Int.toNat_natCast]
  unfold mask pack natural
  rw [ones_eq, sum_mul]
  push_cast
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := (abs_lt.mp (hf i (mem_range.mp hi))).1
  rw [Int.toNat_of_nonneg (by omega), mul_add]

theorem sound {w n : ℕ} {f : ℕ → ℤ} (hf : ∀ i < n, |f i| < (2:ℤ)^w)
    (h : nonneg w n (pack w n f)) (i : ℕ) (hi : i < n) : 0 ≤ f i := by
  simp only [nonneg, beq_iff_eq, shifted w n f hf] at h
  have hg : (mask w n).testBit ((w+1)*i+w) = true := by
    unfold mask
    rw [ones_eq, sum_mul]
    exact (bit w n (fun _ => 2^w) (fun _ _ => by rw [radix_eq]; have := Nat.two_pow_pos w; omega) i hi).2 le_rfl
  have hb := congrArg (fun u : ℕ => u.testBit ((w+1)*i+w)) h
  simp only [Nat.testBit_and, hg, Bool.and_true] at hb
  have ht := (bit w n (fun j => ((2:ℤ)^w + f j).toNat) (fun j hj => by
    have hu := (abs_lt.mp (hf j hj)).2
    have := Nat.two_pow_pos w
    rw [radix_eq]
    have hpow : (2:ℤ)^w = ((2^w : ℕ) : ℤ) := by push_cast; rfl
    omega) i hi).1 hb
  have hpow : (2:ℤ)^w = ((2^w : ℕ) : ℤ) := by push_cast; rfl
  have := Nat.two_pow_pos w
  omega

theorem fits_bound {w n : ℕ} {f e : ℕ → ℤ} (hb : ∀ i < n, |e i| + |f i| < (2:ℤ)^w)
    (h : fits w n (pack w n f) (pack w n e)) (i : ℕ) (hi : i < n) : |f i| ≤ e i := by
  rw [fits, Bool.and_eq_true] at h
  have hp : pack w n (fun j => e j + f j) = pack w n e + pack w n f := by
    simp only [pack, mul_add, sum_add_distrib]
  have hm : pack w n (fun j => e j - f j) = pack w n e - pack w n f := by
    simp only [pack, mul_sub, sum_sub_distrib]
  rw [← hp, ← hm] at h
  have hl := sound (fun j hj => (abs_add_le (e j) (f j)).trans_lt (hb j hj)) h.1 i hi
  have hu := sound (fun j hj => (abs_sub _ _).trans_lt (hb j hj)) h.2 i hi
  exact abs_le.mpr ⟨by omega, by omega⟩

end SphericalCovering.PackedSigns
