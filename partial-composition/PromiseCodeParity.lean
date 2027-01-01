module

public import PromiseCodeTarget

import all WeightedParity
import all WeightedBlock

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Majority
open scoped Classical
namespace Inner

variable {m k H N D : ℕ} {η : ℝ}

/-- Uniform parity-fiber conditioning preserves the hint variables while
dividing the remaining degree by the parity block size. -/
lemma fibres (m : ℕ) (p : 0 < k) :
    ∃ μ : Cube (Fin m) → Cube (Source m k) → ℝ,
      (∀ z x, 0 ≤ μ z x) ∧ (∀ z, ∑ x, μ z x = 1) ∧
      (∀ z x, μ z x ≠ 0 → outputs x = z) ∧
      ∀ {d : ℕ} (f : Cube (Source m k) → ℝ), Deg bit d f →
        Deg bit (d/k) (fun z => ∑ x, μ z x * f x) := by
  let w := fun _ : Fin m => k
  let c := (Fintype.card (Cube (Source m k)):ℝ)⁻¹
  have cp : 0 < c := by unfold c; positivity
  refine ⟨fun z x => c * Weighted.kernel w z x,
    fun z x => mul_nonneg cp.le (Weighted.kernel_nonneg w z x),?_,?_,?_⟩
  · intro z
    rw [← mul_sum,Weighted.kernel_mass w (fun _ => p)]
    exact inv_mul_cancel₀ (by positivity : (Fintype.card (Cube (Source m k)):ℝ) ≠ 0)
  · intro z x e
    exact Weighted.kernel_support w (right_ne_zero_of_mul e)
  intro d f hf
  simp only [mul_assoc,← mul_sum]
  exact Weighted.uniform_degree p ((Weighted.kernel_budget w hf).smul c)

structure Conditioned (m H N D d : ℕ) (η : ℝ) where
  eval : Cube (Fin m) → Bank m H N → ℝ
  low : ∀ v, Deg bit d (fun z => eval z v)
  hint : ∀ {I Ω : Type} {t : I → Ω → ℝ} (z : Cube (Fin m)) (v : Ω → Bank m H N),
    (∀ b i, Deg t 1 (fun u => bit i (v u b))) → Deg t D (fun u => eval z (v u))
  approx : ∀ z v b, Accept η z v b → |eval z v - sgn b| ≤ 1/3

theorem condition (p : 0 < k) {f : Cube (Input m k H N) → ℝ}
    (h : Close (ordinary _) (target m k H N η) (1/3) D f) :
    Nonempty (Conditioned m H N D (D/k) η) := by
  obtain ⟨μ,nn,mass,supp,low⟩ := fibres m p
  refine ⟨⟨fun z v => ∑ x, μ z x * f (pack x v),?_,?_,?_⟩⟩
  · intro v
    apply low
    have d := h.1.subst (a:=1) (y:=bit) (fun x => pack x v) (by
      rintro (i|⟨b,i⟩)
      · exact Deg.var i
      exact Deg.constant (bit i (v b)))
    simpa only [Nat.mul_one] using d
  · intro I Ω t z v deg
    apply Deg.sum univ (fun x u => μ z x * f (pack x (v u)))
    intro x _
    have d := h.1.subst (a:=1) (y:=t) (fun u => pack x (v u)) (by
      rintro (i|⟨b,i⟩)
      · exact Deg.constant (bit i x)
      exact deg b i)
    rw [Nat.mul_one] at d
    exact d.smul _
  · intro z v b hv
    have diff : (∑ x, μ z x * f (pack x v))-sgn b =
        ∑ x, μ z x * (f (pack x v)-sgn b) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,mass,one_mul]
    rw [diff]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ x, μ z x * (1/3) := by
        apply sum_le_sum
        intro x _
        by_cases e : μ z x = 0
        · simp [e]
        rw [abs_mul,abs_of_nonneg (nn z x)]
        exact mul_le_mul_of_nonneg_left (h.2 _ _ (accept hv (supp z x e))) (nn z x)
      _ = _ := by rw [← sum_mul,mass,one_mul]

end Inner

end PartialComposition.Unbounded.PromiseCode
