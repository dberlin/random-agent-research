module
public import WeightedWitness
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped InnerProductSpace

def harmonic (u v : ℝ) := u * v / (u + v)

theorem harmonic_self (u : ℝ) : harmonic u u = u / 2 := by
  by_cases h : u = 0
  · simp [h, harmonic]
  rw [harmonic, ← two_mul]
  field_simp

/-- At a zero pivot the new coordinate vanishes and the old positive rows
are unchanged, so the same Schur identity works without discarding zeros. -/
private theorem harmonic_step {r u v : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (√(2*r) * (u / (u+r))) * (√(2*r) * (v / (v+r))) +
      (u-r) / (u+r) * ((v-r) / (v+r) * harmonic u v) = harmonic u v := by
  rcases hu.eq_or_lt with h | hu
  · simp [← h, harmonic]
  rcases hv.eq_or_lt with h | hv
  · simp [← h, harmonic]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), harmonic]
  field_simp
  ring

theorem harmonic_gram {I : Type} [Fintype I] (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ H : Room, ∃ F : I → H.E, ∀ i j, ⟪F i, F j⟫_ℝ = harmonic (a i) (a j) := by
  classical
  have gram (s : Finset I) : ∃ H : Room, ∃ F : I → H.E,
      ∀ i ∈ s, ∀ j ∈ s, ⟪F i, F j⟫_ℝ = harmonic (a i) (a j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨{ E := ℝ }, 0, by simp⟩
    | @insert k s _ ih =>
      obtain ⟨H, F, hF⟩ := ih
      let c (i : I) := √(2*a k) * (a i / (a i + a k))
      let d (i : I) := (a i - a k) / (a i + a k)
      refine ⟨{ E := WithLp 2 (ℝ × H.E) }, fun i => WithLp.toLp 2 (c i, d i • F i), ?_⟩
      intro i hi j hj
      change ⟪c i, c j⟫_ℝ + ⟪d i • F i, d j • F j⟫_ℝ = _
      rw [Real.inner_apply, real_inner_smul_left, real_inner_smul_right]
      refine Eq.trans ?_ (harmonic_step (ha k) (ha i) (ha j))
      rcases mem_insert.mp hi with rfl | hi
      · simp [c, d]
      rcases mem_insert.mp hj with rfl | hj
      · simp [c, d]
      rw [hF i hi j hj]
  obtain ⟨H, F, hF⟩ := gram univ
  exact ⟨H, F, fun i j => hF i (mem_univ i) j (mem_univ j)⟩

#check harmonic_self
#print axioms harmonic_self
#check harmonic_gram
#print axioms harmonic_gram
end PartialComposition.Weighted
