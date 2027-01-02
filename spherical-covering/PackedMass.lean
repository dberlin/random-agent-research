module

public import PackedSigns
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace SphericalCovering.PackedSigns
open Finset

/-- Candidate majorant: expand the nonnegative sign bits into data masks,
then form `2 * positivePart - value`. Soundness does not trust this step. -/
def envelope (w n : ℕ) (z : ℤ) : ℕ :=
  let g := mask w n
  let a := ((g : ℤ) + z).toNat
  let signs := a &&& g
  let p := a &&& (signs - (signs >>> w))
  (2*(p:ℤ) - z).toNat

def check (w n t : ℕ) (z : ℤ) (e : ℕ) : Bool :=
  decide (t < 2^w) && decide (n*t < radix w - 1) &&
  decide (e < (radix w)^n) && ((e &&& mask w n) == 0) &&
  nonneg w n ((ones w n : ℤ)*t-e) && fits w n z e

private theorem expand (w n v : ℕ) (h : v < radix w^n) :
    ∃ a, v = natural w n a ∧ ∀ i < n, a i < radix w := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero] at h
    exact ⟨fun _ => 0, by simp [natural,show v = 0 by omega], by simp⟩
  | succ n ih =>
    have hr : 0 < radix w := Nat.two_pow_pos _
    rw [pow_succ] at h
    obtain ⟨a,ha,hb⟩ := ih (v / radix w) ((Nat.div_lt_iff_lt_mul hr).mpr h)
    refine ⟨fun i => Nat.casesOn i (v % radix w) a, ?_, ?_⟩
    · conv => lhs; rw [← Nat.mod_add_div v (radix w), ha]
      unfold natural
      rw [sum_range_succ', pow_zero, one_mul, add_comm, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by simp only [pow_succ', mul_assoc]
    · rintro (_|i) hi
      · exact Nat.mod_lt _ hr
      · exact hb i (by omega)

private theorem mass_mod (w n : ℕ) (a : ℕ → ℕ) :
    natural w n a ≡ (∑ i ∈ range n, a i) [MOD radix w - 1] := by
  induction n with
  | zero => simp [natural, Nat.ModEq]
  | succ n ih =>
    have h := ((Nat.modEq_sub (show 1 ≤ radix w from Nat.two_pow_pos _)).pow n).mul_right (a n)
    rw [one_pow, one_mul] at h
    unfold natural at *
    rw [sum_range_succ, sum_range_succ]
    exact ih.add h

private theorem unpack {w n e : ℕ} (he : e < radix w^n) (hg : e &&& mask w n = 0) :
    ∃ a, e = natural w n a ∧ ∀ i < n, a i < 2^w := by
  obtain ⟨a,rfl,ha⟩ := expand w n e he
  refine ⟨a,rfl,?_⟩
  intro i hi
  by_contra! hge
  have hbit := (bit w n a ha i hi).2 hge
  have hm : (mask w n).testBit ((w+1)*i+w) = true := by
    unfold mask
    rw [ones_eq, sum_mul]
    apply (bit w n (fun _ => 2^w) _ i hi).2 le_rfl
    intro j _
    unfold radix
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hzero := congrArg (fun v : ℕ => v.testBit ((w+1)*i+w)) hg
  simp [Nat.testBit_and, hbit, hm] at hzero

theorem natural_cast (w n : ℕ) (a : ℕ → ℕ) :
    (natural w n a : ℤ) = pack w n (fun i => a i) := by
  unfold natural pack; push_cast; rfl

/-- A signed source word with arbitrary column bounds and zero padding. -/
def valid (w n : ℕ) (z cap : ℤ) : Bool :=
  let v := (cap + z).toNat
  decide (0 ≤ cap + z) && decide (v < radix w^n) && ((v &&& mask w n) == 0) &&
    nonneg w n (cap-z)

theorem valid_box {w n : ℕ} {z : ℤ} {t : ℕ → ℕ} (ht : ∀ i < n, 2*t i < 2^w)
    (h : valid w n z (natural w n t)) :
    ∃ f, z = pack w n f ∧ ∀ i < n, |f i| ≤ t i := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hz,hv⟩,hg⟩,hs⟩ := h
  obtain ⟨a,ha,hu⟩ := unpack hv hg
  have hsum := congrArg Nat.cast (α := ℕ) (β := ℤ) ha
  rw [Int.toNat_of_nonneg hz, natural_cast, natural_cast] at hsum
  rw [natural_cast] at hs
  have hdiff : z = pack w n (fun i => (a i:ℤ) - t i) := by
    simp only [pack, mul_sub, sum_sub_distrib]
    exact eq_sub_of_add_eq (add_comm _ _ |>.trans hsum)
  refine ⟨_,hdiff,fun i hi => ?_⟩
  have hid : pack w n (fun j => (t j:ℤ)) - z = pack w n (fun j => 2*(t j:ℤ)-a j) := by
    rw [hdiff]
    simp only [pack, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hid] at hs
  have hp : (2:ℤ)^w = ((2^w:ℕ):ℤ) := by push_cast; rfl
  have hl := sound (f := fun j => 2*(t j:ℤ)-a j) (fun j hj => by
    have := ht j hj
    have := hu j hj
    exact abs_lt.mpr ⟨by omega, by omega⟩) hs i hi
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- The upper bound `t` applies to every lane, including those of the
majorant. The explicit bound on `n*t` prevents ambiguity modulo `B-1`. -/
theorem check_mass {w n t e : ℕ} {f : ℕ → ℤ}
    (hb : ∀ i < n, (t:ℤ) + |f i| < (2:ℤ)^w) (h : check w n t (pack w n f) e) :
    ∑ i ∈ range n, |f i| ≤ ((e % (radix w-1) : ℕ) : ℤ) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨ht,hn⟩,he⟩,hg⟩,hd⟩,hf⟩
  obtain ⟨a,rfl,hu⟩ := unpack he hg
  have hp : (2:ℤ)^w = ((2^w:ℕ):ℤ) := by push_cast; rfl
  have heq := natural_cast w n a
  have hpack : (ones w n : ℤ)*t - natural w n a = pack w n (fun i => (t:ℤ)-a i) := by
    rw [heq, ones_eq]
    unfold pack
    push_cast
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  rw [hpack] at hd
  have hsmall (i : ℕ) (hi : i < n) : a i ≤ t := by
    have hh := sound (f := fun j => (t:ℤ)-a j) (fun j hj => by
      have := hu j hj
      exact abs_lt.mpr ⟨by omega, by omega⟩) hd i hi
    omega
  rw [heq] at hf
  have hm : (∑ i ∈ range n, a i) ≤ n*t := by
    simpa using sum_le_card_nsmul (range n) a t (fun i hi => hsmall i (mem_range.mp hi))
  have hr := mass_mod w n a
  unfold Nat.ModEq at hr
  rw [Nat.mod_eq_of_lt (hm.trans_lt hn)] at hr
  rw [hr, Nat.cast_sum]
  refine sum_le_sum fun i hi => fits_bound ?_ hf i (mem_range.mp hi)
  intro j hj
  have := hb j hj
  have := hsmall j hj
  rw [abs_of_nonneg (by exact Int.natCast_nonneg _ : (0:ℤ) ≤ a j)]
  omega

end SphericalCovering.PackedSigns
