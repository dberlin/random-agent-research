module

public import ChartEarlySignedWideMesh

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Family
open ChartGaussian ChartConcentration ChartAssembly DirectRows Set

/-- Prices and ordinary-curve certificates use the same ordered endpoint list.
A prefix suffices when only a smaller cap window is needed. -/
def Prices (s : ℕ → Sheet) (n : ℕ) :=
  (List.range n).all fun i => decide (0 < (s i).den.lo) &&
    mesh.all fun z => bands.all fun a => passesAt (s i) a z

lemma panel_of_prices {s : ℕ → Sheet} {n i : ℕ} (h : Prices s n = true) (hi : i < n) :
    panel (s i) mesh = true := by
  have hp := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa only [panel,cover,Bool.true_and] using hp

noncomputable section

lemma locate {edge : ℕ → ℚ} {n : ℕ} {u : ℝ} (hl : (edge 0:ℝ) < u) (hu : u ≤ edge n) :
    ∃ i < n, u ∈ Icc (edge i:ℝ) (edge (i+1):ℝ) := by
  induction n with
  | zero => exact (hl.not_ge hu).elim
  | succ n ih =>
    rcases le_total (edge n:ℝ) u with h|h
    · exact ⟨n,by omega,h,hu⟩
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,by omega,he⟩

variable {r : ℝ}

lemma range (a : Initial 41 r) (h : Raised.Trunk19) (hK : 2401/400 ≤ capParameter 41 r)
    {s : ℕ → Sheet} {n : ℕ} {edge : ℕ → ℚ} (hl : edge 0 = 6057/1000)
    (hp : Prices s n = true) (hs : ∀ i < n, ∀ u ∈ Icc (edge i:ℝ) (edge (i+1):ℝ), Regular u (s i))
    (hc : ∀ u ∈ Icc (capParameter 41 r) 6.307, Caps r u)
    (ha : ∀ u ∈ Icc (capParameter 41 r) (capParameter 41 r+41*a.gap),
      u ≤ 6.307 ∧ u ≤ edge n ∧ ∀ ρ χ : ℝ, 0 ≤ ρ → ρ^2 ≤ 39 → Radii a u ρ χ) :
    Inputs 41 r := by
  apply assemble a
  intro u hu
  obtain ⟨ht,he,hr⟩ := ha u hu
  refine ⟨?_,hr⟩
  rcases le_or_gt u (6.057:ℝ) with h₀|h₀
  · exact opening a h hK ⟨hu.1,h₀⟩
  obtain ⟨i,hi,hui⟩ := locate (edge := edge) (by rw [hl]; norm_num; linarith) he
  exact extended a h hK ⟨hu.1,ht⟩ (hc u ⟨hu.1,ht⟩) (hs i hi u hui) (panel_of_prices hp hi)

end
end SphericalCovering.ChartEarly.Signed.Family
