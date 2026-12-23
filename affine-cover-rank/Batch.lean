import EquationControl
import ShiftCount
import ProjectPrice

/-! Deterministic treatment of an entire batch of failed-answer equations. -/
namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {d n M : ℕ}

lemma solutions (v : Fin n → Cube d) (x z : Cube d) :
    readings v x = readings v z ↔ x + z ∈ perp (Submodule.span (ZMod 2) (Set.range v)) := by
  rw [mem_perp]
  constructor
  · intro e u hu
    obtain ⟨t,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hu
    rw [dot_comm,dual_readings,map_add,e,add_self_cube,dot_zero]
  · intro h
    funext i
    have e := h (v i) (Submodule.subset_span (Set.mem_range_self i))
    rw [dot_comm,dot_add_right] at e
    exact (show ∀ a b : ZMod 2, a+b=0 → a=b by decide) _ _ e

/-- Either stop at the original price of an inconsistent system, or obtain
an affine retraction fixing every solution and valid for every remaining test.
In the second case the equations cannot span a large subspace. -/
theorem batch (h : Cube d → ℝ) (T : Fin n → Cube d → ℝ) (v : Fin n → Cube d) (b : Cube n)
    (hit : ∀ i x, dot (v i) x ≠ b i → T i x = 1) (price : ∀ i, sp (h*T i) ≤ M) :
    sp h ≤ 2*n*M ∨
      (2 ^ dim (Submodule.span (ZMod 2) (Set.range v)) < 2 * sp h ∧
       ∃ (P : Cube d →ₗ[ZMod 2] Cube d) (z : Cube d),
         (∀ x, readings v (P (x+z)+z) = b) ∧
         (∀ x, readings v x = b → P (x+z)+z = x) ∧
         ∀ F : Cube d → ℝ, sp (h * (fun x => F (P (x+z) + z))) ≤
           sp (h*F) + sp F * (2*n*M)) := by
  by_cases stop : sp h ≤ 2*n*M
  · exact Or.inl stop
  let W := Submodule.span (ZMod 2) (Set.range v)
  have narrow : 2 ^ dim W < 2 * sp h :=
    lt_of_not_ge fun wide => stop (long_stop h W _ (span_error h T v b hit price) wide)
  have ok : ∃ z, readings v z = b := by
    by_contra bad
    exact stop (inconsistent_stop h T v b hit price bad)
  obtain ⟨z,hz⟩ := ok
  obtain ⟨P,pr,fix,cost⟩ := projected_tests h W z _ (consistent_error h T v b hit price z hz)
  refine Or.inr ⟨narrow,P,z,?_,?_,cost⟩
  · intro x
    rw [← hz,solutions,add_assoc,add_self_cube,add_zero]
    change P (x+z) ∈ perp W
    rw [← pr]
    exact ⟨_,rfl⟩
  · intro x hx
    have hxz := (solutions v x z).mp (hx.trans hz.symm)
    rw [fix _ hxz,add_assoc,add_self_cube,add_zero]

end
end AffineCoverRank.Flats
