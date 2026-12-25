module
public import WeightedDifference

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Delay
open Finset
open scoped InnerProductSpace

/-- Expand each room in an orthonormal basis, charging each scalar coordinate
the weight of its original input index. -/
theorem scalarize {N : ℕ} {Ω : Type} {t : Ω → Fin N → ℝ} {g : Promise Ω}
    {w : Fin N → ℝ} {W : ℝ} (h : Difference t g w W) :
    ∃ (I : Type) (_ : Fintype I) (π : I → Fin N) (U V : Ω → I → ℝ),
      (∀ x, g x = some false → ∑ i, w (π i) * (U x i)^2 ≤ W) ∧
      (∀ y, g y = some true → ∑ i, w (π i) * (V y i)^2 ≤ W) ∧
      ∀ x, g x = some false → ∀ y, g y = some true →
        ∑ i, (t x (π i) - t y (π i)) * (U x i * V y i) = 1 := by
  obtain ⟨G, U, V, hu, hv, eq⟩ := h
  let I := Σ i : Fin N, Fin (Module.finrank ℝ (G i).E)
  let b (i : Fin N) := stdOrthonormalBasis ℝ (G i).E
  let coord (X : ∀ i, (G i).E) (s : I) := ⟪X s.1, b s.1 s.2⟫_ℝ
  have expand (a : Fin N → ℝ) (X Y : ∀ i, (G i).E) :
      ∑ s : I, a s.1 * (coord X s * coord Y s) =
        ∑ i, a i * ⟪X i, Y i⟫_ℝ := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [coord]
    rw [← mul_sum]
    apply congrArg (a i * ·)
    refine Eq.trans ?_ ((b i).sum_inner_mul_inner (X i) (Y i))
    exact sum_congr rfl fun j _ =>
      congrArg (⟪X i, b i j⟫_ℝ * ·) (real_inner_comm (b i j) (Y i))
  have cost (X : ∀ i, (G i).E) :
      ∑ s : I, w s.1 * (coord X s)^2 = ∑ i, w i * ‖X i‖^2 := by
    simpa only [← sq, real_inner_self_eq_norm_sq] using expand w X X
  refine ⟨I, inferInstance, Sigma.fst, fun x => coord (U x), fun y => coord (V y), ?_, ?_, ?_⟩
  · exact fun x hx => (cost (U x)).trans_le (hu x hx)
  · exact fun y hy => (cost (V y)).trans_le (hv y hy)
  · exact fun x hx y hy =>
      (expand (fun i => t x i - t y i) (U x) (V y)).trans (eq x hx y hy)

#check scalarize
#print axioms scalarize

end PartialComposition.Weighted.Delay
