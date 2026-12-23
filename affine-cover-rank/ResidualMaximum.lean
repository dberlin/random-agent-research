import FlatGeometry

namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Coordinates in the interval above `H`: dimension in the quotient and
mean dimension of the intersection in that quotient. -/
def quotientDim (H L : Space n) : ℝ := ((dim L - dim H : ℕ) : ℝ)

def meanIntersection (H : Space n) (W : ι → Space n) (p : ι → ℝ) (L : Space n) : ℝ :=
  ∑ i, p i * quotientDim H ((H ⊔ W i) ⊓ L)

theorem residual_maximum (H : Space n) (W : ι → Space n) (p : ι → ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧
      (∀ L : Space n, H ≤ L → meanIntersection H W p L ≤ c * quotientDim H L) ∧
      (c = 0 ∨ ∃ L : Space n, H < L ∧ meanIntersection H W p L = c * quotientDim H L) := by
  classical
  let score := fun L => meanIntersection H W p L / quotientDim H L
  obtain ⟨A,hA,top⟩ := exists_max_image (univ.filter fun L : Space n => H ≤ L) score
    ⟨H,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have bottom : score H = 0 := by simp [score,quotientDim]
  have pos (L : Space n) (h : H < L) : 0 < quotientDim H L :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt h))
  refine ⟨score A, bottom.symm.le.trans (top H (mem_filter.mpr ⟨mem_univ _,le_rfl⟩)),?_,?_⟩
  · intro L hL
    rcases hL.eq_or_lt with eq|lt
    · rw [← eq]
      simp [meanIntersection,quotientDim]
    exact (div_le_iff₀ (pos L lt)).mp (top L (mem_filter.mpr ⟨mem_univ _,lt.le⟩))
  · rcases (mem_filter.mp hA).2.eq_or_lt with eq|lt
    · exact Or.inl (by rw [← eq,bottom])
    exact Or.inr ⟨A,lt,(div_mul_cancel₀ _ (pos A lt).ne').symm⟩

end
end AffineCoverRank.Flats
