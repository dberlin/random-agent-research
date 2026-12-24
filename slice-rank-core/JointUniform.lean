module

public import JointCube

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F V Z J : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [Fintype J]

/-- The weak comparison needs no restriction on the common intersection:
at the full dimension price, the zero subspace is always an optimizer. -/
theorem average_bound_weak (K : J → Submodule F V) (L : J → Submodule F Z) (e : ℕ)
    (compare : ∀ (N i : ℕ) (U : Submodule F V) (B : Submodule F Z),
      Best K N i U → Best L N i B → (∀ C, Best L N i C → finrank F C ≤ finrank F B) →
        finrank F U ≤ finrank F B + e) :
    (∑ y, finrank F (K y)) ≤ (∑ y, finrank F (L y)) + Fintype.card J * e := by
  let m := Fintype.card J
  let N := m * finrank F Z + 1
  have pick (i : ℕ) : ∃ U, Best K N i U ∧ (i = N * m → U = ⊥) := by
    by_cases hi : i = N * m
    · refine ⟨⊥, ?_, fun _ => rfl⟩
      intro A
      rw [finrank_bot, Nat.mul_zero, Nat.add_zero, hi, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left N (mass_bound K A)).trans (Nat.le_add_left _ _)
    obtain ⟨U, hu, _⟩ := min_best K N i
    exact ⟨U, hu, fun h => (hi h).elim⟩
  choose U hu last using pick
  choose B hb tie using max_best L N
  have start := hu 0 ⊤
  simp only [Nat.zero_mul, Nat.add_zero] at start
  have stop := hb (N * m) ⊥
  rw [finrank_bot, Nat.mul_zero, Nat.add_zero] at stop
  have avg := slope_sum (fun i => mass K (U i)) (fun i => mass L (B i))
    (fun i => finrank F (U i)) (fun i => finrank F (B i)) N m e (Nat.succ_pos _)
    (Nat.lt_succ_of_le (Nat.mul_le_mul_left m (B 0).finrank_le))
    (by simp [last _ rfl, mass]) ((Nat.le_add_left _ _).trans stop)
    (fun i => compare N i (U i) (B i) (hu i) (hb i) (tie i))
    (fun i j => hu i (U j)) (fun i j => hb i (B j))
  calc
    _ ≤ mass K ⊤ := Finset.sum_le_sum fun _ _ => finrank_mono (le_inf le_rfl le_top)
    _ ≤ mass K (U 0) := Nat.le_of_mul_le_mul_left start (Nat.succ_pos _)
    _ ≤ mass L (B 0) + m * e := avg
    _ ≤ _ := Nat.add_le_add_right (Finset.sum_le_sum fun _ _ => finrank_mono inf_le_left) _

/-- Translating the parameter by `j` sends the image of each kernel under
`T j` into the corresponding translated range. This compares uniform means
without requiring the joint kernel to be trivial. -/
theorem uniform_average {Y : Type} [AddCommGroup Y] [Module F Y] [Fintype Y]
    (T : Y →ₗ[F] (V →ₗ[F] Z)) (e : ℕ) (price : Price T e) :
    Fintype.card Y * finrank F V ≤ 2 * (∑ y, finrank F (LinearMap.range (T y))) +
      Fintype.card Y * e := by
  let K := fun y => LinearMap.ker (T y)
  let L := fun y => LinearMap.range (T y)
  have avg : (∑ y, finrank F (K y)) ≤ (∑ y, finrank F (L y)) + Fintype.card Y * e := by
    apply average_bound_weak K L e
    intro N i U B hu hb tie
    apply price U B
    intro j
    apply carry_best K L N i U B hu hb tie (T j) (Equiv.addRight j)
    rintro y _ ⟨v, hv, rfl⟩
    refine ⟨v, ?_⟩
    change T (y + j) v = T j v
    rw [map_add, LinearMap.add_apply, LinearMap.mem_ker.mp hv, zero_add]
  have total : (∑ y, (finrank F (L y) + finrank F (K y))) = Fintype.card Y * finrank F V := by
    simp only [L, K, LinearMap.finrank_range_add_finrank_ker, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  rw [Finset.sum_add_distrib] at total
  rw [← total, two_mul, add_assoc]
  exact Nat.add_le_add_left avg _

#check average_bound_weak
#print axioms average_bound_weak
#check uniform_average
#print axioms uniform_average
end SliceCore.Block.JointKernel
end
