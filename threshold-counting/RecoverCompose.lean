module

public import RecoverMain

@[expose] public section
namespace ThresholdCounting.Recover
open Matrix

/-- Even without a promise every returned residual passed both budget checks,
or is the zero residual. Thus calling the list algorithm needs no promise test. -/
theorem output_sparse {s v : ℕ} (W : Matrix (Fin s) (Fin v) ℚ) (d γ : ℕ) :
    (∀ i, hammingNorm ((recover W d γ).2.row i) ≤ d) ∧
    (∀ j, hammingNorm ((recover W d γ).2.col j) ≤ γ) := by
  have hz : (∀ i, hammingNorm ((0 : Matrix (Fin s) (Fin v) ℚ).row i) ≤ d) ∧
      (∀ j, hammingNorm ((0 : Matrix (Fin s) (Fin v) ℚ).col j) ≤ γ) := by
    constructor
    · intro i
      change hammingNorm (0 : Fin v → ℚ) ≤ d
      simp
    · intro j
      change hammingNorm (0 : Fin s → ℚ) ≤ γ
      simp
  unfold recover
  split
  · exact hz
  · cases he : (List.range (min s v + 1)).findSome? (fun cap => attemptBoth W d γ cap) with
    | none => exact hz
    | some pair =>
      obtain ⟨L, E⟩ := pair
      obtain ⟨cap, -, hc⟩ := List.exists_of_findSome?_eq_some he
      exact (attemptBoth_sound hc).2.2

private theorem pad {x y n : ℕ} (hx : 2 ≤ x) (hn : 0 < n) :
    x ^ n + y ≤ (x + y) ^ (n + 1) := by
  have h1 : x ^ n ≤ (x + y) ^ n := Nat.pow_le_pow_left (by omega) _
  have h2 : y ≤ (x + y) ^ n := (Nat.le_add_left _ _).trans (Nat.le_self_pow hn.ne' _)
  rw [pow_succ]
  exact (Nat.add_le_add h1 h2).trans ((mul_two _).symm.le.trans
    (Nat.mul_le_mul_left _ (by omega)))

private theorem mul_powers {x y z i j l : ℕ} (hx : x ≤ z) (hy : y ≤ z) (hz : 0 < z)
    (hij : i + j ≤ l) : x ^ i * y ^ j ≤ z ^ l := by
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hx i) (Nat.pow_le_pow_left hy j)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right hz hij

/-- A polynomial increase in the representation length is harmless. The
rank-only factor is added, never raised to the sparse exponent. `t` is the
sum of the original width product and rounded term/accuracy ratio. -/
theorem compose_cost {N S t P r k n a b : ℕ} (hN : 2 ≤ N) (hr : r + 2 ≤ N)
    (hk : 1 ≤ k) (hn : 0 < n) (hs : S ≤ N ^ 11)
    (ha : a ≤ ((r + 2) ^ (r + 1)) ^ 4000 * N ^ 10000)
    (hb : b ≤ (S + t) ^ n) (hc : S + t ≤ (S ^ (r + k) + P) ^ 15) :
    a + b ≤ ((r + 2) ^ (r + 1)) ^ 4000 * N ^ 10000 + (N + t) ^ (12 * n) ∧
    a + b ≤ (N ^ (r + k) + P) ^ (14001 * n) := by
  constructor
  · apply Nat.add_le_add ha
    rw [pow_mul]
    exact hb.trans (Nat.pow_le_pow_left ((Nat.add_le_add_right hs t).trans (pad hN (by decide))) _)
  let U := N ^ (r + k) + P
  have hNU : N ≤ U := (Nat.le_self_pow (by omega : r + k ≠ 0) N).trans (Nat.le_add_right _ _)
  have hU : 2 ≤ U := hN.trans hNU
  have hUp : 0 < U := by omega
  have hx : (r + 2) ^ (r + 1) ≤ U :=
    ((Nat.pow_le_pow_left hr _).trans (Nat.pow_le_pow_right (by omega : 0 < N) (by omega : r+1 ≤ r+k))).trans
      (Nat.le_add_right _ _)
  have hy : S ^ (r + k) + P ≤ U ^ 12 := by
    have hw := Nat.pow_le_pow_left hs (r + k)
    rw [← pow_mul, Nat.mul_comm, pow_mul] at hw
    exact (Nat.add_le_add_right hw P).trans (pad (hN.trans (Nat.le_self_pow (by omega) N)) (by decide))
  have ha' : a ≤ U ^ (14000 * n) := by
    exact ha.trans (mul_powers (i := 4000) (j := 10000) hx hNU hUp (by omega))
  have hb' : b ≤ U ^ (14000 * n) := by
    refine hb.trans ((Nat.pow_le_pow_left (hc.trans (Nat.pow_le_pow_left hy _)) _).trans ?_)
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right hUp (by omega)
  refine (Nat.add_le_add ha' hb').trans ?_
  rw [← mul_two]
  exact (Nat.mul_le_mul_left _ hU).trans ((pow_succ _ _).symm.le.trans
    (Nat.pow_le_pow_right hUp (by omega)))

#print axioms output_sparse
#print axioms compose_cost
end ThresholdCounting.Recover
