module

public import PachLightTrim

/-! The same row can lie in several active center balls. Choose the
cheapest active envelope for this draw. A row not in any center has
zero determinant-law weight; it may use its own point as center. -/

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset MeasureTheory Matrix Metric
open scoped ENNReal
variable {d : ℕ} {i : Fin d} {Ω I : Type*} [Fintype Ω] [Fintype I]
local notation "E" => EuclideanSpace ℝ (Fin d)

lemma pick_center {X : E} (A : I → E) (cost : E → ℝ) (ν : I → ℝ) {r : ℝ} (hr : 0 < r)
    (support : ∀ l, 0 < ν l → ‖X-A l‖ ≤ r) :
    ∃ Y : E, ‖X-Y‖ ≤ r ∧ ∀ l, 0 < ν l → cost Y ≤ cost (A l) := by
  classical
  let S := univ.filter fun l => 0 < ν l
  by_cases h : S.Nonempty
  · obtain ⟨l,hl,low⟩ := exists_min_image S (fun l => cost (A l)) h
    exact ⟨A l,support l (mem_filter.mp hl).2,fun m hm => low m (mem_filter.mpr ⟨mem_univ _,hm⟩)⟩
  exact ⟨X,by simpa using hr.le,fun l hl => (h ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩).elim⟩

def preCost (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (v : Ω → Fin d → ℝ)
    (p : Ω → ℝ) (Q : Set (ShiftSpace i)) (a b α : ℝ) (A : Set E) :=
  volume.real (lightEvent D i v p Q A a b α)

structure Selected (D : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (v : Ω → Fin d → ℝ)
    (p : Ω → ℝ) (Q : Set (ShiftSpace i)) (a b α t H : ℝ) (A : I → Set E) (ν : I → ℝ) where
  μ : Measure (ShiftSpace i)
  prob : IsProbabilityMeasure μ
  body : Set E
  measurable : MeasurableSet body
  support : ∀ᵐ z ∂μ, z ∈ Q ∧ lightDir D i z ∈ body
  mean : ‖∫ z, z ∂μ‖ ≤ t
  charge : ∀ l, 0 < ν l → μ.real (lightEvent D i v p Q body a b α) ≤ H*preCost D i v p Q a b α (A l)

lemma choose_law {X : E} (A : I → E) (T : E → Set E) (ν : I → ℝ) {r H t : ℝ} (hr : 0 < r)
    (support : ∀ l, 0 < ν l → ‖X-A l‖ ≤ r) (hm : ∀ Y, MeasurableSet (T Y))
    (D : Matrix (Fin d) (Fin d) ℝ) (v : Ω → Fin d → ℝ) (p : Ω → ℝ) (a b α : ℝ)
    {Q : Set (ShiftSpace i)} (hq : IsCompact Q) (hn : 0 ≤ H)
    (laws : ∀ Y, ‖X-Y‖ ≤ r → ∃ μ : Measure (ShiftSpace i), IsProbabilityMeasure μ ∧
      (∀ᵐ z ∂μ, z ∈ Q ∧ lightDir D i z ∈ T Y) ∧ ‖∫ z, z ∂μ‖ ≤ t ∧ μ ≤ ENNReal.ofReal H • volume) :
    Nonempty (Selected D i v p Q a b α t H (fun l => T (A l)) ν) := by
  obtain ⟨Y,hy,cheap⟩ := pick_center A (fun Y => preCost D i v p Q a b α (T Y)) ν hr support
  obtain ⟨μ,hp,hs,mean,density⟩ := laws Y hy
  refine ⟨⟨μ,hp,T Y,hm Y,hs,mean,fun l hl => ?_⟩⟩
  let L := lightEvent D i v p Q (T Y) a b α
  have fin : volume L ≠ ∞ := measure_ne_top_of_subset (show L ⊆ Q from fun _ h => h.1) hq.measure_lt_top.ne
  have bound := ENNReal.toReal_mono
    (show (ENNReal.ofReal H • (volume : Measure (ShiftSpace i))) L ≠ ∞ by
      rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) (density L)
  rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hn] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (cheap l hl) hn)

end PachSelection.Refine
