module

public import DepthCost

/-! The dyadic threshold and the obstruction for a rejected table, even when
that table is not itself the output of a switch ladder. -/

@[expose] public section
noncomputable section
namespace Multi.DepthLadder
open Classical Finset Multi.ParityEdges Multi.TwistedLadder Multi.LadderConsequences
open Multi.UnorderedGraphTest (fits_mono)

variable {u v w d R t : ℕ} {P : Params}

def cutoff (b R t d : ℕ) := b / (R * t^d * (12*t))

/-- The floor loses at most a factor two, including in the first nonzero band. -/
theorem cutoff_bounds {b : ℕ} (hr : 1 ≤ R) (ht : 2 ≤ t) (large : R * t^d * (12*t) ≤ b)
    (hb : b ≤ 2^t) :
    1 ≤ cutoff b R t d ∧ cutoff b R t d - 1 < 2^t ∧
    R * t^d * (12*t*(cutoff b R t d - 1 + 1)) ≤ b ∧
    b < 2 * (R * t^d * (12*t)) * cutoff b R t d := by
  let q := R * t^d * (12*t)
  have hq : 0 < q := by unfold q; positivity
  have hk : 1 ≤ b / q := (Nat.le_div_iff_mul_le hq).mpr (by simpa [q] using large)
  have hle := (Nat.div_le_self b q).trans hb
  change 1 ≤ b / q ∧ b / q - 1 < 2^t ∧ R * t^d * (12*t*(b/q-1+1)) ≤ b ∧ b < 2*q*(b/q)
  refine ⟨hk, by omega, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hk, ← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  · calc b < q * (b / q + 1) := Nat.lt_mul_div_succ _ hq
         _ ≤ q * (2 * (b / q)) := Nat.mul_le_mul_left _ (by omega)
         _ = 2 * q * (b / q) := by ring

/-- In the nonzero band, almost every ladder on either parity needs both
budget and scalar cost at least the actual integer cutoff. -/
theorem cutoff_tails (external : DepthDecay d R) (ht : 2 ≤ t)
    (hu : 1 ≤ u) (ut : u ≤ t) (vt : v ≤ t) (cap : 2^u + v ≤ w) (width : w ≤ 2^t)
    (large : R * t^d * (12*t) ≤ P.b) (hb : P.b ≤ 2^t)
    (out : Cube P.b → Answer u v)
    (bits : ∀ i, Gate (edges P) w d (fun x => word hu v (out x) i = true))
    (decode : (Fin v → Bool) → ℕ)
    (correct : ∀ x, Fits {(out x).1} (decode (out x).2) ↔ parity x = false) (c : Bool) :
    let k := cutoff P.b R t d
    prob c (univ.filter fun x => Fits {(out x).1} (k-1) ∨ decode (out x).2 < k) ≤
      1 / (2 : ℝ)^(4*t*k) := by
  let k := cutoff P.b R t d
  obtain ⟨hk,hs,scale,_⟩ := cutoff_bounds external.2.1 ht large hb
  have tail := depth_tails external ht hu ut vt cap width hs scale out bits decode correct c
  rw [Nat.sub_add_cancel hk] at tail
  have low (i : ℕ) : i < k ↔ i ≤ k-1 := by change 1 ≤ k at hk; omega
  change prob c (univ.filter fun x => Fits {(out x).1} (k-1) ∨ decode (out x).2 < k) ≤ _
  simp_rw [low]
  exact tail

private theorem exists_outside {b : ℕ} (hb : 0 < b) (c : Bool) (S : Finset (Cube b))
    (h : prob c S < 1) : ∃ x, parity x = c ∧ x ∉ S := by
  by_contra! bad
  have sub : side b c ⊆ S := fun x hx => bad x (mem_filter.mp hx).2
  rw [prob, inter_eq_left.mpr sub, side_card hb] at h
  have hp : (0 : ℝ) < ↑((2 : ℕ)^(b-1)) := by positivity
  rw [div_self hp.ne'] at h
  exact lt_irrefl _ h

/-- The budget comparison can come from an arbitrary rejected domain point.
At span zero this rules out every rejected table of cost at most the cutoff. -/
theorem rejected_cost (external : DepthDecay d R) (ht : 2 ≤ t)
    (hu : 1 ≤ u) (ut : u ≤ t) (vt : v ≤ t) (cap : 2^u + v ≤ w) (width : w ≤ 2^t)
    (large : R * t^d * (12*t) ≤ P.b) (hb : P.b ≤ 2^t)
    (out : Cube P.b → Answer u v)
    (bits : ∀ i, Gate (edges P) w d (fun x => word hu v (out x) i = true))
    (decode : (Fin v → Bool) → ℕ)
    (correct : ∀ x, Fits {(out x).1} (decode (out x).2) ↔ parity x = false)
    {B span price : ℕ} (range : ∀ x, decode (out x).2 ≤ B + span)
    {α : Type} (T : Table α) (reject : ¬ Fits {T} B) (realized : Fits {T} price) :
    cutoff P.b R t d < price + span := by
  have hk := (cutoff_bounds external.2.1 ht large hb).1
  have tail := cutoff_tails external ht hu ut vt cap width large hb out bits decode correct false
  have hp : (1 : ℝ) < 2^(4*t*cutoff P.b R t d) := by
    have hpos : 1 ≤ 4*t*cutoff P.b R t d := by
      have : 0 < 4*t*cutoff P.b R t d := by positivity
      omega
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2^1)
      (pow_le_pow_right₀ (by norm_num) hpos)
  obtain ⟨x,_,hx⟩ := exists_outside (by have := P.b_ge_four; omega : 0 < P.b) false _
    (lt_of_le_of_lt tail ((div_lt_one (by positivity)).mpr hp))
  have hbudget : cutoff P.b R t d ≤ decode (out x).2 := by
    exact le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
  have hprice : B < price := lt_of_not_ge fun h => reject (fits_mono realized h)
  have := range x
  omega

#check cutoff_bounds
#print axioms cutoff_bounds
#check cutoff_tails
#print axioms cutoff_tails
#check rejected_cost
#print axioms rejected_cost
end Multi.DepthLadder
