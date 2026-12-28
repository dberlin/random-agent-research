module

public import MaryTransfer
public import MaryWitness

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace MarySensitivity

variable {ι : Type} [Fintype ι] [LinearOrder ι] {A : ι → Type} [∀ i, Fintype (A i)]
  {B : Type} (f : (∀ i, A i) → B) (c : ι → ℝ)

section Comparison

variable {q : ι → ℕ} [∀ i, NeZero (q i)] (S : Finset ι) (p : ∀ i, Bool × ZMod (q i) → A i)

/-- One-step domination on a cut. The injection in the letter index is what
prevents paying a multiplicity factor when descending from the doubled graph. -/
lemma dirac_row (hp : ∀ i ∈ S, ∀ s, Function.Injective fun r => p i (s, r))
    (u : Copies q → ℂ) (g : EuclideanSpace ℝ (∀ i, A i))
    (hg : ∀ x, 0 ≤ g x) (hu : ∀ w, ‖u w‖ ≤ g (project p w)) (v : Copies q)
    (hcut : ∀ w, f (project p w) = f (project p v) → u w = 0) :
    ‖dirac c S u v‖ ≤ graphMap f c g (project p v) := by
  let W (i : ι) (y : ∀ i, A i) := (if Edge f i (project p v) y then |c i| else 0) * g y
  have hW (i : ι) (y : ∀ i, A i) : 0 ≤ W i y :=
    mul_nonneg (ite_nonneg (abs_nonneg _) le_rfl) (hg _)
  have hsum : graphMap f c g (project p v) = ∑ i, ∑ y, W i y := by
    simp only [graphMap_apply, adjacency, Matrix.of_apply, sum_mul, W]
    rw [sum_comm]
  rw [hsum, dirac_apply]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => sum_nonneg fun y _ => hW i y))
  apply sum_le_sum
  intro i hi
  rw [step_apply]
  refine (norm_sum_le _ _).trans ?_
  let e (r : ZMod (q i)) := project p (move v i r)
  have he : Function.Injective e := by
    intro r s h
    have hh := congrFun h i
    simp only [e, project, move_self] at hh
    exact hp i hi _ hh
  refine sum_le_sum_of_injOn e he.injOn (subset_univ _) ?_ (fun y _ _ => hW i y)
  intro r _
  rw [norm_mul, norm_mul, phase_norm, one_mul, factor_norm]
  by_cases h : f (e r) = f (project p v)
  · rw [hcut _ h, norm_zero, mul_zero]
    exact hW i _
  · have he' : Edge f i (project p v) (e r) := by
      refine ⟨h, fun j hj => ?_⟩
      change p j (move v i r j) = p j (v j)
      rw [move_other v hj]
    unfold W
    rw [ite_eq_left he']
    exact mul_le_mul_of_nonneg_left (hu _) (abs_nonneg _)

end Comparison

variable (t : ∀ i, A i → ℝ) (ht : ∀ i, Function.Injective (t i))
  (hm : ∀ i, 2 ≤ Fintype.card (A i))

include ht hm in
/-- Theorem 1(1), indicator version. The right side uses the adjacency of `f`
on the original product, not that of its indicator, a slice, or a lift. -/
theorem weighted_indicator (b : B) {μ : Exponent A} (hc : coeff t (level f b) μ ≠ 0) :
    ∑ i ∈ active μ, c i ^ 2 * (Fintype.card (A i) - 1 : ℕ) ≤ spectral f c ^ 2 := by
  let q (i : ι) := Fintype.card (A i) - 1
  let : ∀ i, NeZero (q i) := fun i => ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt (hm i))⟩
  obtain ⟨p, hp, hs⟩ := signed_witness (q := q) t ht μ (level f b) hc (fun _ => rfl)
  obtain ⟨u, hn, hu, hd⟩ := signed_kernel (dirac c (active μ)) (grade (active μ))
    (fun v => f (project p v) = b) (grade_sign _) (dirac_odd c _) hs
  exact transfer f c (project p) (dirac c (active μ)) (∑ i ∈ active μ, c i ^ 2 * q i)
    (dirac_sq c _) (dirac_row f c _ p hp) b u hn hu hd

include ht hm in
/-- Theorem 1(1), for every nonzero monomial of `f`, with `r` giving the
real values of the output letters. No sign restriction is put on `c`. -/
theorem weighted [Fintype B] (r : B → ℝ) {μ : Exponent A} (hc : coeff t (r ∘ f) μ ≠ 0) :
    ∑ i ∈ active μ, c i ^ 2 * (Fintype.card (A i) - 1 : ℕ) ≤ spectral f c ^ 2 := by
  obtain ⟨b, hb⟩ := exists_level t f r hc
  exact weighted_indicator f c t ht hm b hb

end MarySensitivity
