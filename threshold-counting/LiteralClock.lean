module

public import LiteralScan

@[expose] public section
namespace ThresholdCounting.ProductPanel.Literal
open Counted

private theorem absorb {X T d : ℕ} (hX : 2 ≤ X) (hT : T = X ^ 32) :
    T ^ (KK * (2^(d+1) - 1)) + T^2 * (T + 1) ≤ X ^ (4500 * 2^d) := by
  have ht : 2 ≤ T := hT ▸ hX.trans (Nat.le_self_pow (by decide) X)
  have h : T^2 * (T + 1) ≤ T^4 := by
    rw [show 4 = 2 + 2 from rfl, pow_add]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have hx : 0 < X := by omega
  have hm : T ^ (KK * (2^(d+1) - 1)) ≤ X ^ (4480 * 2^d) := by
    rw [hT, ← pow_mul]
    apply Nat.pow_le_pow_right hx
    rw [pow_succ, KK]
    omega
  have hl : T ^ 4 ≤ X ^ (4480 * 2^d) := by
    rw [hT, ← pow_mul]
    have := Nat.one_le_two_pow (n := d)
    exact Nat.pow_le_pow_right hx (by omega)
  refine (Nat.add_le_add hm (h.trans hl)).trans ?_
  rw [← mul_two]
  have := Nat.one_le_two_pow (n := d)
  exact (Nat.mul_le_mul_left _ hX).trans ((pow_succ _ _).symm.le.trans
    (Nat.pow_le_pow_right hx (by omega)))

variable {I U : Type} {A : I → Type} {d : ℕ} [Fintype I] [DecidableEq I]
    [∀ i, DecidableEq (A i)]

/-- The returned list uses actual row scans and repairs zero-probability
letters. No maximum over words is used to define the input length. -/
def run (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (us : Roster U) (tests : U → Product A d) (ρ : ℚ) (hp : 0 < ρ) :=
  csupported w letters order d ρ hp us (fun u => clockTest (oneHot letters) order.items.length (tests u))

set_option synthInstance.maxSize 10000 in
set_option maxHeartbeats 900000 in
theorem run_cost (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (us : Roster U) (tests : U → Product A d) (ρ : ℚ) (hp : 0 < ρ) :
    (run w letters order us tests ρ hp).cost ≤
      (size w letters order us tests ρ + ⌈1/ρ⌉₊) ^ (4500 * 2^d) := by
  let N := size w letters order us tests ρ
  let X := N + ⌈1/ρ⌉₊
  obtain ⟨hn,hr,ho,hu,ha,hw⟩ := input_bounds w letters order us tests ρ
  rw [order.length] at ho
  have hNX : N ≤ X := Nat.le_add_right _ _
  have hX : 2 ≤ X := hn.trans hNX
  have hNT := hNX.trans (Nat.le_self_pow (by decide : 32 ≠ 0) X)
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 N 1 0 := ⟨by simpa using hNX⟩
  have : Pw X 1 (Fintype.card I) 1 0 := ⟨by simpa using ho.trans hNX⟩
  have : Pw X 1 us.items.length 1 0 := ⟨by simpa using hu.trans hNX⟩
  have : Pw X 1 ⌈1/ρ⌉₊ 1 0 := ⟨by
    rw [pow_one, pow_zero, mul_one]
    exact Nat.le_add_left _ N⟩
  refine (csupported_cost w letters order (W := N) (alpha := N) (R := N)
    (fun i a => Fits.ofBits (hw i a)) ha d (X^32) ρ hp us _ N (scanCost N) N
    (clockTest_bdd w letters order us tests ρ) (Fits.ofBits hr) ?_ hNT hNT ?_ hNT hNT hNT ?_).trans
      (absorb hX rfl)
  · exact Pw.bound1 X _ hX (by decide)
  · exact Pw.bound1 X _ hX (by decide)
  · exact Pw.bound1 X _ hX (by decide)

/-- **Theorem 3 for literal tables.** Support, size, simultaneous error,
and the binary operation bound all refer to the same output. -/
theorem literal_clock [∀ i, Fintype (A i)] [Fintype U] [Nonempty U]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (hw : ∀ i a, 0 ≤ (w i a : ℝ)) (total : ∀ i, ∑ a, (w i a : ℝ) = 1)
    (ρ : ℚ) (hp : 0 < ρ) (us : Roster U) (tests : U → Product A d) :
    let D := run w letters order us tests ρ hp
    let μ := law (fun i a => (w i a : ℝ))
    0 < count order.items.length us.items.length ρ ∧
    count order.items.length us.items.length ρ = trials I U ρ ∧
    (∀ j, 0 < μ (D.val j)) ∧
    (∀ u, ‖mix (uniform _) (fun j => productValue (tests u) (D.val j)) -
      mix μ (productValue (tests u))‖ ≤ (ρ : ℝ)) ∧
    D.cost ≤ (size w letters order us tests ρ + ⌈1/ρ⌉₊) ^ (4500 * 2^d) := by
  obtain ⟨hc,he,hs,ha⟩ := literal_compression w letters order hw total ρ hp us tests
    (oneHot letters) order.items.length
  refine ⟨hc,he,?_,?_,run_cost w letters order us tests ρ hp⟩
  · simpa only [run, csupported_val, clockTest_erase] using hs
  · simpa only [run, csupported_val, clockTest_erase] using ha

#print axioms run_cost
#print axioms literal_clock
end ThresholdCounting.ProductPanel.Literal
