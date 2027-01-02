module

public import RegularMass
public import EqualityExamples

@[expose] public section

namespace SphericalCovering

open Module Real

variable {n : ℕ} {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ambient dimension, not sphere dimension. -/
noncomputable def capParameter (n : ℕ) (r : ℝ) := (n : ℝ) * cos r ^ 2

/-- Up to relabelling and isometry. Equivalences include the cardinality
condition and rule out counting a duplicated centre as an equality case. -/
def Extremal (n : ℕ) (v : ι → E) (r : ℝ) : Prop :=
  (cos r = (n : ℝ)⁻¹ ∧ ∃ e : Fin (n+1) ≃ ι, SimplexGram (v ∘ e)) ∨
  (cos r ^ 2 = (n : ℝ)⁻¹ ∧ ∃ e : Fin n × Bool ≃ ι, CrossPolytopeGram (v ∘ e))

theorem capParameter_bounds (hn : 0 < n) {r : ℝ} (hr : r ∈ Set.Ioo 0 (π/2)) :
    0 < capParameter n r ∧ capParameter n r < n := by
  have hcos := Real.cos_pos_of_mem_Ioo (show r ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [hr.1, Real.pi_pos], hr.2⟩)
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hr.2.le hr.1
  rw [Real.cos_zero] at hlt
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨mul_pos hn' (sq_pos_of_pos hcos), mul_lt_of_lt_one_right hn' (by nlinarith)⟩

private theorem relabel_cover {α : Type*} {v : ι → E} {r : ℝ}
    (e : α ≃ ι) (h : UnitCapCover (v ∘ e) r) : UnitCapCover v r := by
  constructor
  · intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact h.1 j
  · intro u hu
    obtain ⟨j, hj⟩ := h.2 u hu
    exact ⟨e j, hj⟩

/-- Direct sufficiency: neither the comparison bound nor a prior equality
classification is used for the two extremizers. -/
theorem Extremal.attains [Fintype ι] {v : ι → E} {r : ℝ}
    (he : Extremal n v r) (hn : 3 ≤ n) (hd : finrank ℝ E = n)
    (hr : r ∈ Set.Ioo 0 (π/2)) :
    UnitCapCover v r ∧ regularPrice n (capParameter n r) = Fintype.card ι := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp := Real.pi_pos
  have harc := Real.arccos_cos hr.1.le (show r ≤ π by linarith [hr.2])
  rcases he with ⟨hc, e, hg⟩ | ⟨hc, e, hg⟩
  · have hk : capParameter n r = 1 / n := by
      unfold capParameter
      rw [hc]
      field_simp
    rw [hk, regularPrice_one_div hn, ← Fintype.card_congr e, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one]
    rw [hc] at harc
    exact ⟨relabel_cover e ((hg.cover_iff hn0 hd _).mpr harc.le), rfl⟩
  · have hk : capParameter n r = 1 := by
      rw [capParameter, hc, mul_inv_cancel₀ hn'.ne']
    have hcos := Real.cos_pos_of_mem_Ioo (show r ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨by linarith [hr.1], hr.2⟩)
    have heq : cos r = (Real.sqrt n)⁻¹ := by
      rw [← Real.sqrt_inv, ← hc, Real.sqrt_sq hcos.le]
    rw [heq] at harc
    refine ⟨relabel_cover e ((hg.cover_iff hn0 hd _).mpr harc.le), ?_⟩
    rw [hk, regularPrice_one hn, ← Fintype.card_congr e]
    simp [mul_comm]

end SphericalCovering
