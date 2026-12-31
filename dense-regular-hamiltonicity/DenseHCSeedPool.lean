module

public import DenseHCDecode

@[expose] public section

namespace DenseHC.Factor.Pool
open Approx Sample Finset
open scoped Classical

variable {V I : Type} [Fintype V] {p : Labels V I} {B : DGraph V} {c δ z η : ℝ}

theorem outliers (zp : 0 < z) (bound : δ ≤ z * η)
    (good : distance B (Walk.agrees p) ≤ δ * (Nat.card V : ℝ)^2) :
    size (fun i => z * Nat.card V < err B p i) ≤ η * Nat.card V := by
  by_cases n : Nat.card V = 0
  · have le := size_le (fun i => z * Nat.card V < err B p i)
    simpa only [n,Nat.cast_zero,mul_zero] using le
  have np : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.pos_of_ne_zero n
  apply le_of_mul_le_mul_left _ (mul_pos zp np)
  refine (many (w := err B p) (fun _ => size_nonneg _) (fun _ h => h.le)).trans ?_
  rw [error_sum]
  linarith only [good,mul_le_mul_of_nonneg_right bound (sq_nonneg (Nat.card V : ℝ))]

variable [Nonempty V] [Fintype I] [Nonempty I] {r : ℕ} {q : ℝ} {t : V → Fin r → V}

/-- The exceptional set is chosen only in the analysis. It works for all
subsequent layers although the aligning permutation may change at each vote. -/
theorem initial (large : Sized p c) (cp : 0 < c) (sam : Rows t c η q)
    (masks : size (fun i => z * Nat.card V < err B p i) ≤ η * Nat.card V) (small : z ≤ c/4)
    {ρ ξ : ℝ} (rp : 0 < ρ) (few : (Nat.card I + (1 : ℝ)) * q ≤ ρ / 2)
    (tiny : (r : ℝ) * z ≤ ρ/2 * ξ) (zp : 0 < z) :
    ∃ E : V → Prop, size E ≤ ξ * Nat.card V ∧ ∃ σ : V → Equiv.Perm I,
      ∀ v, ¬ E v → size (fun i => template B (t i) c v ≠ σ i (p.col v)) ≤ ρ * Nat.card V := by
  let miss := fun a i => ¬ ∃ j, p.X a (t i j)
  let bad := fun i => (∃ a, miss a i) ∨ (∃ j, z * Nat.card V < err B p (t i j))
  have np := denominator V
  have bound : size bad ≤ ρ / 2 * Nat.card V := by
    have one (a : I) : size (miss a) ≤ q * Nat.card V := sam.hit (p.X a)
      (by linarith only [large.1 a,mul_pos cp np])
    have all := sum_le_sum (s := univ) fun a _ => one a
    rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at all
    have le := (size_union_family (P := fun i => ∃ a, miss a i) miss (fun _ h => h)).trans all
    have avoid := sam.avoid _ masks
    refine (size_union_le (fun i (h : bad i) => h)).trans ?_
    linarith only [le,avoid,mul_le_mul_of_nonneg_right few np.le]
  have orientable (i : V) : ∃ π : Equiv.Perm I, ¬ bad i →
      errors (template B (t i) c) (π ∘ p.col) ≤ r * (z * Nat.card V) := by
    by_cases e : bad i
    · exact ⟨Equiv.refl _,fun no => (no e).elim⟩
    have onto : Function.Surjective (p.row ∘ t i) := by
      intro a; exact Classical.byContradiction fun no => e (Or.inl ⟨a,no⟩)
    have clean : ∀ j, err B p (t i j) ≤ z * Nat.card V :=
      fun j => le_of_not_gt fun h => e (Or.inr ⟨j,h⟩)
    obtain ⟨π,le⟩ := template_error cp large onto small clean
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at le
    exact ⟨π,fun _ => le⟩
  choose σ ok using orientable
  let wrong := fun i v => ¬ bad i ∧ template B (t i) c v ≠ σ i (p.col v)
  let E := fun v => ρ / 2 * Nat.card V < size (fun i => wrong i v)
  have each (i : V) : size (wrong i) ≤ r * (z * Nat.card V) := by
    by_cases e : bad i
    · rw [size_sum]; simp [wrong,e,ind]; positivity
    · exact (size_mono (fun _ h => h.2)).trans (ok i e)
  have count := sum_le_sum (s := univ) fun i _ => each i
  rw [count_comm wrong,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at count
  refine ⟨E,?_,σ,?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos (half_pos rp) np)
    refine (many (w := fun v => size (fun i => wrong i v)) (fun _ => size_nonneg _)
      (fun _ h => le_of_lt h)).trans (count.trans ?_)
    linarith only [mul_le_mul_of_nonneg_right tiny (sq_nonneg (Nat.card V : ℝ))]
  · intro v hv
    have good : size (fun i => wrong i v) ≤ ρ / 2 * Nat.card V := le_of_not_gt hv
    have cover : size (fun i => template B (t i) c v ≠ σ i (p.col v)) ≤
        size bad + size (fun i => wrong i v) :=
      size_union_le fun _ h => or_iff_not_imp_left.mpr fun e => ⟨e,h⟩
    linarith only [cover,bound,good]

end DenseHC.Factor.Pool
