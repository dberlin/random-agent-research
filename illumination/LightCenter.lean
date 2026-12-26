module

public import Mathlib

/-! A common reference point for two normalized strips. -/

@[expose] public section

namespace Illumination

private theorem zeroWeights {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ u * a + v * b = 0 := by
  have hz : (0 : ℝ) ∈ segment ℝ a b := by
    rw [segment_eq_Icc (ha.trans hb)]
    exact ⟨ha, hb⟩
  exact hz

/-- If two affine coordinates on a convex set have range `[-1,1]`, their zero
levels meet in the set. The meeting point need not be interior. -/
theorem commonReferencePoint {d : ℕ} {K : Set (Fin d → ℝ)} (hK : Convex ℝ K)
    {A B : (Fin d → ℝ) → ℝ}
    (hA : ∀ x ∈ K, ∀ y ∈ K, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      A (u • x + v • y) = u * A x + v * A y)
    (hB : ∀ x ∈ K, ∀ y ∈ K, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      B (u • x + v • y) = u * B x + v * B y)
    (hAb : ∀ x ∈ K, |A x| ≤ 1) (hBb : ∀ x ∈ K, |B x| ≤ 1)
    (hAm : ∃ x ∈ K, A x = -1) (hAp : ∃ x ∈ K, A x = 1)
    (hBm : ∃ x ∈ K, B x = -1) (hBp : ∃ x ∈ K, B x = 1) :
    ∃ p ∈ K, A p = 0 ∧ B p = 0 := by
  -- Cross the diagonal while keeping the sum in a prescribed half-line.
  have cross {s : Set ℝ} (hs : Convex ℝ s) {x y : Fin d → ℝ} (hx : x ∈ K) (hy : y ∈ K)
      (hl : A x ≤ B x) (hr : B y ≤ A y) (hsx : A x + B x ∈ s) (hsy : A y + B y ∈ s) :
      ∃ p ∈ K, A p = B p ∧ A p + B p ∈ s := by
    obtain ⟨u, v, hu, hv, huv, he⟩ := zeroWeights (sub_nonpos.mpr hl) (sub_nonneg.mpr hr)
    refine ⟨_, hK hx hy hu hv huv, ?_⟩
    rw [hA x hx y hy u v hu hv huv, hB x hx y hy u v hu hv huv]
    constructor
    · linarith only [he]
    · convert hs hsx hsy hu hv huv using 1
      simp only [smul_eq_mul]
      ring
  obtain ⟨a, ha, ea⟩ := hAm
  obtain ⟨b, hb, eb⟩ := hBm
  obtain ⟨c, hc, ec⟩ := hBp
  obtain ⟨e, he, ee⟩ := hAp
  obtain ⟨x, hx, ex, sx⟩ := cross (convex_Iic (0 : ℝ)) ha hb
    (by rw [ea]; exact (abs_le.mp (hBb a ha)).1)
    (by rw [eb]; exact (abs_le.mp (hAb b hb)).1)
    (by rw [Set.mem_Iic, ea]; linarith [(abs_le.mp (hBb a ha)).2])
    (by rw [Set.mem_Iic, eb]; linarith [(abs_le.mp (hAb b hb)).2])
  obtain ⟨y, hy, ey, sy⟩ := cross (convex_Ici (0 : ℝ)) hc he
    (by rw [ec]; exact (abs_le.mp (hAb c hc)).2)
    (by rw [ee]; exact (abs_le.mp (hBb e he)).2)
    (by rw [Set.mem_Ici, ec]; linarith [(abs_le.mp (hAb c hc)).1])
    (by rw [Set.mem_Ici, ee]; linarith [(abs_le.mp (hBb e he)).1])
  -- The segment between the two diagonal points passes through the origin.
  rw [Set.mem_Iic] at sx
  rw [Set.mem_Ici] at sy
  obtain ⟨u, v, hu, hv, huv, hz⟩ := zeroWeights (a := A x) (b := A y)
    (by linarith only [ex, sx]) (by linarith only [ey, sy])
  refine ⟨_, hK hx hy hu hv huv, ?_⟩
  rw [hA x hx y hy u v hu hv huv, hB x hx y hy u v hu hv huv, ← ex, ← ey]
  exact ⟨hz, hz⟩

end Illumination
