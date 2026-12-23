import FlatGeometry
import Covers

namespace AffineCoverRank.Flats
open Finset

variable {n l c : ℕ}

/-- Pull back the equations of a flat, one for each basis vector of its perpendicular. -/
private lemma flat_literals (A : Cube l →ₗ[ZMod 2] Cube n) (b : Cube n) (U : Space n)
    (a : Cube n) : ∃ d : ℕ → ZMod 2, ∃ v : ℕ → Cube l, ∀ y : Cube l,
    (∏ j ∈ range (dim (perp U)), (d j + ∑ t, v j t * y t)) ≠ 0 ↔ A y + b + a ∈ U := by
  let V := perp U
  let u : ℕ → Cube n := fun j =>
    if h : j < dim V then inc V (Pi.single ⟨j, h⟩ 1) else 0
  refine ⟨fun j => 1 + dot (u j) (b + a), fun j => tr A (u j), fun y => ?_⟩
  calc
    _ ↔ ∀ j ∈ range (dim V), dot (A y + b + a) (u j) = 0 := by
      rw [prod_ne_zero_iff]
      refine forall_congr' fun j => forall_congr' fun _ => ?_
      change 1 + dot (u j) (b + a) + dot (tr A (u j)) y ≠ 0 ↔ _
      rw [dot_tr, add_assoc, add_comm (dot (u j) (b + a)), ← dot_add_right,
        ← add_assoc (A y), dot_comm]
      exact (by decide : ∀ t : ZMod 2, 1 + t ≠ 0 ↔ t = 0) _
    _ ↔ tr (inc V) (A y + b + a) = 0 := by
      constructor
      · intro h
        funext i
        simpa only [u, dite_eq_left i.isLt] using! h i (mem_range.mpr i.isLt)
      · intro h j hj
        have hj' := mem_range.mp hj
        simp only [u, dite_eq_left hj']
        exact congrFun h ⟨j, hj'⟩
    _ ↔ _ := by
      change A y + b + a ∈ perp (perp U) ↔ _
      rw [perp_perp]

/-- If every sampled point has a flat of codimension at most `c` that singles it out,
there are at most as many points as squarefree monomials of degree at most `c`. -/
theorem private_flats (A : Cube l →ₗ[ZMod 2] Cube n) (b : Cube n) (J : Finset (Cube l))
    (D : Cube l → Space n) (a : Cube l → Cube n) (cap : ∀ y ∈ J, dim (perp (D y)) ≤ c)
    (diag : ∀ y ∈ J, A y + b + a y ∈ D y)
    (off : ∀ y ∈ J, ∀ y' ∈ J, y ≠ y' → A y' + b + a y ∉ D y) :
    J.card ≤ ∑ j ∈ range (c + 1), l.choose j := by
  choose d v hv using fun z : Cube l => flat_literals A b (D z) (a z)
  let e := (Fintype.equivFin J).symm
  let y := fun i => (e i).val
  rw [← Fintype.card_coe J, ← Fintype.card_fin (Fintype.card J)]
  refine first_hit_count (fun i => dim (perp (D (y i)))) (fun i => cap _ (e i).property)
    (fun i => d (y i)) (fun i => v (y i)) y ?_ ?_
  · exact fun i => (hv _ _).mpr (diag _ (e i).property)
  · intro i j hij
    have hne : y i ≠ y j := fun h => hij.ne (e.injective (Subtype.ext h))
    exact by_contra fun h => off _ (e i).property _ (e j).property hne ((hv _ _).mp h)

end AffineCoverRank.Flats
