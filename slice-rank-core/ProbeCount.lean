module

public import ProbeShape
public import ProbeVolume

@[expose] public section
namespace SliceCore.Block
open Finset

/-- The three strictly increasing partial sums, shifted down by one, index
exactly the positive triples of total at most `n`. -/
def probeSimplex (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range n).biUnion fun k => (range k).biUnion fun j =>
    (range j).image fun i => (i + 1, j - i, k - j)

theorem mem_probeSimplex {n X Y Z : ℕ} :
    (X, Y, Z) ∈ probeSimplex n ↔ 0 < X ∧ 0 < Y ∧ 0 < Z ∧ X + Y + Z ≤ n := by
  simp only [probeSimplex, mem_biUnion, mem_range, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, j, hj, i, hi, hX, hY, hZ⟩
    omega
  · rintro ⟨hX, hY, hZ, h⟩
    exact ⟨X + Y + Z - 1, by omega, X + Y - 1, by omega, X - 1, by omega,
      by omega, by omega, by omega⟩

theorem card_probeSimplex (n : ℕ) : (probeSimplex n).card = n.choose 3 := by
  have hockey (m r : ℕ) : ∑ i ∈ range m, i.choose r = m.choose (r + 1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]
  unfold probeSimplex
  rw [card_biUnion, ← hockey n 2]
  · refine sum_congr rfl fun k _ => ?_
    rw [card_biUnion, ← hockey k 1]
    · refine sum_congr rfl fun j _ => ?_
      rw [card_image_of_injective, card_range, Nat.choose_one_right]
      intro a b h
      exact Nat.succ.inj (congrArg Prod.fst h)
    · intro j _ l _ hne
      apply disjoint_left.mpr
      simp only [mem_image, mem_range]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, eq⟩
      simp only [Prod.mk.injEq] at eq
      omega
  · intro k _ l _ hne
    apply disjoint_left.mpr
    simp only [mem_biUnion, mem_image, mem_range]
    rintro _ ⟨j, hj, a, ha, rfl⟩ ⟨m, hm, b, hb, eq⟩
    simp only [Prod.mk.injEq] at eq
    omega

def armBound (c q X Y Z : ℕ) : Prop :=
  27 * (X + Y + Z - (2*q+1))^2 ≤ c * (q+1-X-Y)^3

def probeEnvelope (c q X Y Z : ℕ) : Prop :=
  armBound c q X Y Z ∨ armBound c q Y Z X ∨ armBound c q Z X Y

private def height (c q i j : ℕ) : ℕ :=
  Nat.sqrt (c * (q + 1 - (i + 1) - (j + 1)) ^ 3 / 27)

private theorem le_height {c q i j h : ℕ} :
    h ≤ height c q i j ↔ 27 * h ^ 2 ≤ c * (q + 1 - (i + 1) - (j + 1)) ^ 3 := by
  rw [height, Nat.le_sqrt, Nat.le_div_iff_mul_le (by decide), pow_two, Nat.mul_comm _ 27]

private def orient (a : Fin 3) (X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  if a = 0 then (X, Y, Z) else if a = 1 then (Z, X, Y) else (Y, Z, X)

/-- Index only the excess above the simplex, starting at excess one. -/
private def extra (c q : ℕ) (a : Fin 3) : Finset (ℕ × ℕ × ℕ) :=
  (range q).biUnion fun i => (range q).biUnion fun j =>
    (range (height c q i j)).image fun k =>
      orient a (i + 1) (j + 1) (2 * q + 1 + (k + 1) - (i + 1) - (j + 1))

private theorem mem_extra {c q X Y Z : ℕ} (a : Fin 3) (hx : 0 < X) (hy : 0 < Y)
    (high : 2 * q + 1 < X + Y + Z) (arm : armBound c q X Y Z) :
    orient a X Y Z ∈ extra c q a := by
  have span : X + Y < q + 1 := by
    by_contra! h
    unfold armBound at arm
    rw [show q + 1 - X - Y = 0 by omega,zero_pow (by decide : 3 ≠ 0),mul_zero] at arm
    have hp : 0 < 27 * (X + Y + Z - (2 * q + 1)) ^ 2 := by
      have : 0 < X + Y + Z - (2 * q + 1) := by omega
      positivity
    omega
  simp only [extra, mem_biUnion, mem_range, mem_image]
  refine ⟨X - 1, by omega, Y - 1, by omega, X + Y + Z - (2 * q + 1) - 1, ?_, ?_⟩
  · apply Nat.lt_of_succ_le
    rw [show (X + Y + Z - (2 * q + 1) - 1).succ = X + Y + Z - (2 * q + 1) by omega,
      le_height, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy]
    exact arm
  · congr 1 <;> omega

/-- The finite count for both height inequalities, without disjointness. -/
theorem probe_count (c q : ℕ) (s : Finset (ℕ × ℕ × ℕ))
    (support : ∀ X Y Z, (X, Y, Z) ∈ s → 0 < X ∧ 0 < Y ∧ 0 < Z ∧ probeEnvelope c q X Y Z) :
    (s.card : ℝ) ≤ Nat.choose (2 * q + 1) 3 + 12 / 35 * √((c : ℝ) / 27) * (q : ℝ) ^ 3 * √q := by
  have cover : s ⊆ probeSimplex (2 * q + 1) ∪ univ.biUnion (extra c q) := by
    rintro ⟨X, Y, Z⟩ h
    obtain ⟨hx, hy, hz, arm⟩ := support X Y Z h
    by_cases low : X + Y + Z ≤ 2 * q + 1
    · exact mem_union_left _ (mem_probeSimplex.mpr ⟨hx, hy, hz, low⟩)
    apply mem_union_right
    apply mem_biUnion.mpr
    rcases arm with h | h | h
    · exact ⟨0, mem_univ _, mem_extra 0 hx hy (by omega) h⟩
    · exact ⟨1, mem_univ _, mem_extra 1 hy hz (by omega) h⟩
    · exact ⟨2, mem_univ _, mem_extra 2 hz hx (by omega) h⟩
  refine le_trans ?_ (cubic_volume c q (fun _ => height c q) (fun _ _ _ => le_height.mp le_rfl))
  apply Nat.cast_le.mpr
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  rw [card_probeSimplex]
  apply Nat.add_le_add_left
  refine card_biUnion_le.trans (sum_le_sum fun a _ => ?_)
  unfold extra
  refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
  exact card_image_le.trans_eq (card_range _)

#check mem_probeSimplex
#print axioms mem_probeSimplex
#check card_probeSimplex
#print axioms card_probeSimplex
#check probe_count
#print axioms probe_count
end SliceCore.Block
