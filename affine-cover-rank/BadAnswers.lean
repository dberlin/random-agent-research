import ColumnPotential
import CellGain
import ResidualPartition

/-! Bad offsets at a stabilized slice, measured on the actual projected
normal space. Empty answer classes are included in the count. -/
namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n d : ℕ}

def accepts (Y : Finset (Cube n)) (K : Space n) (τ : ℝ) (z : Cube n) : ℝ :=
  if τ ≤ ((cell Y (perp K) z).card : ℝ) then 1 else 0

lemma accepts_depends (Y : Finset (Cube n)) (K : Space n) (τ : ℝ)
    {x y : Cube n} (h : x+y ∈ perp K) : accepts Y K τ x = accepts Y K τ y := by
  unfold accepts; rw [cell_eq Y h]

/-- The mass cutoff and maximality of the column potential alone give
the required list of bad answers. In particular no conditional law or
entropy increment is supplied by the caller. `τ` is a count, not a density. -/
theorem bad_answers (Y : Finset (Cube n)) (W K : Space n)
    (A : Cube d →ₗ[ZMod 2] Cube n) (ha : LinearMap.range A = perp W)
    (z : Cube n) {τ c : ℝ} (ht : 0 < τ)
    (stable : potential Y K - potential Y (W ⊓ K) ≤ c * ((dim (W ⊔ K) : ℝ) - dim W))
    (keep : 2 * τ * 2 ^ dim (K.map (tr A)) ≤ ((cell Y (perp (W ⊓ K)) z).card : ℝ)) :
    ∃ B : Finset (Cube (dim (K.map (tr A)))),
      (∀ x, accepts Y K τ (A x+z) ≠ 1 → tr (inc (K.map (tr A))) x ∈ B) ∧
      2 * τ * B.card ≤ 5 * c * dim (K.map (tr A)) := by
  classical
  let U := K.map (tr A)
  let u := dim U
  let C := cell Y (perp (W ⊓ K)) z
  obtain ⟨q,hq,partition⟩ := residual_partition W K A ha z
  let a (j : Cube u) := A (q j) + z
  let B := univ.filter fun j : Cube u => accepts Y K τ (a j) ≠ 1
  refine ⟨B,fun x hx => mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · let j := tr (inc U) x
    have eq : A x + z + a j ∈ perp K := by
      have e : x + q j ∈ perp U := by
        rw [perp,LinearMap.mem_ker,map_add,hq]
        exact add_self_cube j
      rw [show U = K.map (tr A) from rfl,perp_map,Submodule.mem_comap,map_add] at e
      unfold a
      rwa [add_add_add_comm,add_self_cube,add_zero]
    exact fun e => hx ((accepts_depends Y K τ eq).trans e)
  have card : 2 * τ * 2^u ≤ (C.card : ℝ) := keep
  have pos : 0 < (C.card : ℝ) := lt_of_lt_of_le (by positivity) card
  have small (j) (hj : j ∈ B) :
      (2:ℝ)^u * (cell C (perp K) (a j)).card ≤ C.card / (2:ℝ) := by
    have h : ((cell Y (perp K) (a j)).card : ℝ) < τ := by
      by_contra! e
      exact (mem_filter.mp hj).2 (ite_eq_left e)
    have sub : cell C (perp K) (a j) ⊆ cell Y (perp K) (a j) := fun x hx =>
      mem_cell.mpr ⟨(mem_cell.mp (mem_cell.mp hx).1).1,(mem_cell.mp hx).2⟩
    have le := (Nat.cast_le.mpr (card_le_card sub)).trans h.le
    linarith only [card,mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (2:ℝ)^u)]
  have gain := cell_gain C (perp K) a (fun x hx => partition x (mem_cell.mp hx).2) pos B small
  have dim1 : (dim (perp (W ⊓ K)) : ℝ) - dim (perp K) = u := by
    rw [sub_eq_iff_eq_add']; exact_mod_cast (residual_dim W K A ha).symm
  have dim2 : (dim (W ⊔ K) : ℝ) - dim W = u := by
    have hu : dim (perp K) + u = dim (perp (W ⊓ K)) := residual_dim W K A ha
    have e : dim (W ⊔ K) = u + dim W := by
      have := dim_perp K; have := dim_perp (W ⊓ K); have := dim_mod W K; omega
    rw [sub_eq_iff_eq_add]; exact_mod_cast e
  have compat := compatible_gain Y (show W ⊓ K ≤ K from inf_le_right) z
  dsimp only at compat
  rw [dim1] at compat
  rw [dim2] at stable
  have total := (gain.trans compat).trans stable
  rw [div_le_iff₀ (by positivity)] at total
  change 2 * τ * (B.card : ℝ) ≤ 5 * c * u
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^u by positivity)
  linarith only [total,mul_le_mul_of_nonneg_right card (Nat.cast_nonneg (α := ℝ) B.card)]

/-- One induction step for the cumulative budget. The next normal space
may be enlarged again for free by the succeeding retraction. -/
theorem stabilize_budget (Y : Finset (Cube n)) (W : Space n) (paid : ℕ) (c : ℝ)
    (inv : c * paid ≤ potential Y W - potential Y ⊥) :
    ∃ J : Space n, W ≤ J ∧
      (∀ H : Space n, J ≤ H → c * ((paid + (dim J - dim W) : ℕ) : ℝ) ≤
        potential Y H - potential Y ⊥) ∧
      ∀ K, potential Y K - potential Y (J ⊓ K) ≤ c * ((dim (J ⊔ K) : ℝ) - dim J) := by
  obtain ⟨J,le,step,stable⟩ := stabilize Y W c
  refine ⟨J,le,fun H h => ?_,stable⟩
  rw [Nat.cast_add,Nat.cast_sub (Submodule.finrank_mono le),mul_add]
  linarith only [inv,step,potential_mono Y h]

/-- The total charged dimension is at most L/32. The penalty uses N
rather than |Y|; this only increases the price of a dimension. -/
theorem dimension_budget (Y : Finset (Cube n)) (W : Space n) (paid : ℕ)
    {L : ℝ} (hL : 0 < L) (hy : 0 < (Y.card : ℝ))
    (inv : (32 * (Real.logb 2 (2 ^ n / Y.card) + 1) / L * 2 ^ n) * paid ≤
      potential Y W - potential Y ⊥) : (paid : ℝ) ≤ L / 32 := by
  let R := Real.logb 2 (2 ^ n / Y.card)
  have size : (Y.card : ℝ) ≤ 2^n := by
    have e := card_le_univ Y
    rw [show Fintype.card (Cube n) = 2^n by simp [ZMod.card]] at e
    exact_mod_cast e
  have nn : 0 ≤ R := Real.logb_nonneg (by norm_num) ((le_div_iff₀ hy).mpr (by simpa using size))
  rw [potential_start Y hy] at inv
  have cap : 32 * (R + 1) / L * 2^n * paid ≤ (R + 1) * 2^n := by
    have e := mul_le_mul_of_nonneg_right size nn
    change _ ≤ potential Y W - -((Y.card : ℝ) * R) at inv
    exact inv.trans (by linarith only [potential_nonpos Y W,e,show (0:ℝ) ≤ 2^n by positivity])
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hL] at cap
  apply le_of_mul_le_mul_left _ (show 0 < (R+1)*2^n by positivity)
  linarith only [cap]

end
end AffineCoverRank.Flats
