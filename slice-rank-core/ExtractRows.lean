module

public import AllPatterns

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {I V F L J Z : Type} [Field F] [Field L] [Fintype V] [Fintype J] [Fintype Z]
  {A : Finset I} {t : ℕ}

/-- Recover one scalar coefficient of a putative dependence. The quotient is over L,
whereas the dependence and the dual rows use the smaller field B. -/
theorem extract_row {X : Type} (P : Table I V L →ₗ[L] (X → L)) (G : System A V L t) (H : Table I V L)
    (out : P H ∉ G.space.map P) (h : F →+* L) (B : Subfield L)
    (base : ∀ x, h x ∈ B) (D : L →+ L) (comm : ∀ b ∈ B, ∀ x, D (b * x) = b * D x)
    (T : J → V → Table I V L) (c : J → L) (f : V → L)
    (mem : ∀ v, (∑ j, c j • T j v) - f v • H ∈ G.space)
    (r : Z → V → F) (z : Z) (dual : ∀ w, ∑ v, h (r w v) * D (f v) = if z = w then 1 else 0)
    (a : Z → L) (inside : ∀ w, a w ∈ B)
    (zero : ∀ j, ∑ w, a w • P (∑ v, h (r w v) • T j v) = 0) : a z = 0 := by
  let M := G.space.map P
  let R (w : Z) (j : J) := P (∑ v, h (r w v) • T j v)
  let u (w : Z) := ∑ v, h (r w v) * f v
  have row (w : Z) : (∑ j, c j • R w j) - u w • P H ∈ M := by
    have e := Submodule.mem_map_of_mem (f := P) (G.space.sum_mem (t := Finset.univ) fun v _ =>
      G.space.smul_mem (h (r w v)) (mem v))
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, map_sub,
      map_sum, map_smul] at e
    simp only [R, u, map_sum, map_smul, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
    simpa only [mul_comm (c _) (h _)] using e
  have hsum := M.sum_mem (t := Finset.univ) fun w _ => M.smul_mem (a w) (row w)
  have hz : ∑ w, a w • (∑ j, c j • R w j) = 0 := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by
      simpa only [R, Finset.smul_sum, smul_comm (c j), smul_zero] using
        congrArg (c j • ·) (zero j)
  rw [show (∑ w, a w • ((∑ j, c j • R w j) - u w • P H)) =
      -(∑ w, a w * u w) • P H by
        simp only [smul_sub, Finset.sum_sub_distrib, hz, zero_sub, smul_smul,
          Finset.sum_smul, neg_smul]] at hsum
  have eq : ∑ w, a w * u w = 0 := by
    by_contra ne
    have hn := neg_ne_zero.mpr ne
    exact out (by simpa only [inv_smul_smul₀ hn] using M.smul_mem (-(∑ w, a w * u w))⁻¹ hsum)
  have eval (w : Z) : D (u w) = if z = w then 1 else 0 := by
    simp only [u, map_sum, comm _ (base _), dual]
  have de := congrArg D eq
  rw [map_sum, map_zero] at de
  simpa only [comm _ (inside _), eval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using de

#print axioms extract_row
end SliceCore.Block
