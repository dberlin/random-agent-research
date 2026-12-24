module

public import ProbeShape
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace SliceCore.Block.Joint

/-- Zero-based: entry `i` is the first prefix budget `L_{i+1}` of Theorem 23. -/
def limit (q M : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => Nat.sqrt q
  | i + 2 => 2 * M * (4 * q * M * limit q M i) * limit q M i

/-- `height q M i` is the threshold for the two new axes after prefix `i+1`. -/
def height (q M i : ℕ) := 4 * q * M * limit q M i

/-- Twice the exponent of `limit`, so that no rounding of half-powers is needed. -/
def slope : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i + 2 => 2 + 2 * slope i

variable {q M : ℕ}

theorem limit_pos (hq : 0 < q) (hM : 0 < M) (i : ℕ) : 0 < limit q M i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => exact Nat.one_pos
    | 1 => exact Nat.sqrt_pos.mpr hq
    | j + 2 =>
      rw [limit]
      have := ih j (by omega)
      positivity

theorem square_step (q M i : ℕ) :
    2 * q * limit q M (i+2) = height q M i ^ 2 := by
  rw [limit, height]
  ring

/-- The all-subsets estimate in the bounded case, with both factors paid. -/
theorem bounded_step (hM : 0 < M) (q i : ℕ) :
    height q M i ^ 2 * limit q M (i+1) ≤ height q M (i+1) * limit q M (i+2) := by
  rw [← square_step, height]
  calc
    _ = 2 * q * limit q M (i+1) * limit q M (i+2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((show 2*q ≤ 4*q by omega).trans (Nat.le_mul_of_pos_right _ hM)))

/-- Absorb the width of the actual span, losing one dimension for the
    designated nonpivot. Both conclusions include that exceptional slice. -/
theorem high_step (hq : 0 < q) (hM : 0 < M) (i w U : ℕ)
    (tests : height q M i * (w-1) ≤ q * U)
    (cells : U ≤ M * limit q M i * (height q M i + w)) :
    w ≤ height q M i ∧ U ≤ limit q M (i+2) := by
  let H := height q M i
  have hl := limit_pos hq hM i
  have large : 2 ≤ H := by
    change 2 ≤ 4 * q * M * limit q M i
    exact (show 2 ≤ 4 * q by omega).trans ((Nat.le_mul_of_pos_right _ hM).trans
      (Nat.le_mul_of_pos_right _ hl))
  have bound : 4 * (w-1) ≤ H+w := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < H by omega)
    calc
      _ = 4 * (H * (w-1)) := by ring
      _ ≤ 4 * (q * (M * limit q M i * (H+w))) :=
        Nat.mul_le_mul_left _ (tests.trans (Nat.mul_le_mul_left _ cells))
      _ = H * (H+w) := by unfold H height; ring
  have hw : w ≤ H := by omega
  refine ⟨hw, cells.trans ?_⟩
  calc
    _ ≤ M * limit q M i * (H + H) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hw _)
    _ = limit q M (i+2) := by rw [limit]; unfold H height; ring

/-- The finite budgets have the required exponents, with an explicit base. -/
theorem limit_square (q M i : ℕ) (hM : 0 < M) :
    limit q M i ^ 2 ≤ (8 * M^2 * q) ^ slope i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => simp [limit, slope]
    | 1 =>
      rw [limit, slope, pow_one]
      rw [pow_two]
      exact (Nat.sqrt_le q).trans (Nat.le_mul_of_pos_left _ (by positivity))
    | j + 2 =>
      rw [limit, slope, pow_add, mul_comm 2 (slope j), pow_mul]
      calc
        _ = (8 * M^2 * q)^2 * (limit q M j ^ 2)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ih j (by omega)) _)

/-- Product before the finite union over axis permutations. -/
def boxVolume (q M : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2*q
  | 2 => (2*q)^2
  | i+3 => boxVolume q M (i+2) * (height q M (i+1) + q)

/-- Twice `p_n`. The first two restored axes have linear width. -/
def twicePower : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | i+3 => twicePower (i+2) + (2 + slope (i+1))

theorem box_square (hq : 0 < q) (hM : 0 < M) (n : ℕ) :
    boxVolume q M n ^ 2 ≤ (8 * M^2 * q) ^ twicePower n := by
  let A := 8 * M^2 * q
  have hm : M ≤ M^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hM
  have base : 2*q ≤ A := Nat.mul_le_mul_right _ (by omega)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [boxVolume, twicePower]
    | 1 => exact Nat.pow_le_pow_left base _
    | 2 =>
      rw [boxVolume, twicePower, ← pow_mul]
      exact Nat.pow_le_pow_left base 4
    | j+3 =>
      have hl := limit_pos hq hM (j+1)
      have h : height q M (j+1) + q ≤ A * limit q M (j+1) := by
        calc
          _ ≤ height q M (j+1) + q * limit q M (j+1) :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hl) _
          _ = ((4*M+1)*q) * limit q M (j+1) := by unfold height; ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      rw [boxVolume, twicePower, mul_pow, pow_add, pow_add]
      refine Nat.mul_le_mul (ih (j+2) (by omega)) ((Nat.pow_le_pow_left h 2).trans ?_)
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (limit_square q M (j+1) hM)

#check high_step
#print axioms high_step
#check bounded_step
#print axioms bounded_step
#check box_square
#print axioms box_square
end SliceCore.Block.Joint
