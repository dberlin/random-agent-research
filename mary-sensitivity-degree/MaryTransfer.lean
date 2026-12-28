module

public import MaryGraph
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace MarySensitivity

variable {V : Type} [Fintype V]

/-- Restrict the input of a linear map to `P` and project the output onto `Q`. -/
lemma cut_kernel (D : (V → ℂ) →ₗ[ℂ] (V → ℂ)) (P Q : V → Prop)
    [DecidablePred P] [DecidablePred Q]
    (h : Fintype.card {v // Q v} < Fintype.card {v // P v}) :
    ∃ u : V → ℂ, u ≠ 0 ∧ (∀ v, ¬P v → u v = 0) ∧ (∀ v, Q v → D u v = 0) := by
  let extP : ({v // P v} → ℂ) →ₗ[ℂ] (V → ℂ) :=
    { toFun := fun z v => if hv : P v then z ⟨v, hv⟩ else 0
      map_add' := by
        intro x y
        funext v
        by_cases hv : P v <;> simp [hv]
      map_smul' := by
        intro a x
        funext v
        by_cases hv : P v <;> simp [hv] }
  let resQ : (V → ℂ) →ₗ[ℂ] ({v // Q v} → ℂ) :=
    { toFun := fun z v => z v.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let T := resQ.comp (D.comp extP)
  have hk : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simpa only [Module.finrank_fintype_fun_eq_card] using h)
  obtain ⟨z, hz, hn⟩ := (LinearMap.ker T).ne_bot_iff.mp hk
  refine ⟨extP z, ?_, ?_, fun v hv => congrFun (LinearMap.mem_ker.mp hz) ⟨v, hv⟩⟩
  · intro he
    apply hn
    funext v
    simpa [extP, v.property] using congrFun he v.val
  · intro v hv
    exact dite_eq_right hv

/-- An imbalance in one output class forces a nonzero vector whose image lies
entirely outside that class. No orientation of the imbalance is assumed. -/
lemma signed_kernel (D : (V → ℂ) →ₗ[ℂ] (V → ℂ)) (σ : V → ℝ) (P : V → Prop)
    (hs : ∀ v, σ v = 1 ∨ σ v = -1)
    (hodd : ∀ u : V → ℂ, ∀ v, (∀ w, σ w = -σ v → u w = 0) → D u v = 0)
    (hne : ∑ v, σ v * (if P v then 1 else 0) ≠ 0) :
    ∃ u : V → ℂ, u ≠ 0 ∧ (∀ v, ¬P v → u v = 0) ∧ (∀ v, P v → D u v = 0) := by
  let C (s : ℝ) := {v : V // P v ∧ σ v = s}
  have hc : Fintype.card (C 1) ≠ Fintype.card (C (-1)) := by
    intro he
    have heq (v : V) : σ v * (if P v then 1 else 0) =
        (if P v ∧ σ v = 1 then (1 : ℝ) else 0) - (if P v ∧ σ v = -1 then 1 else 0) := by
      rcases hs v with hv | hv <;> by_cases hp : P v <;> norm_num [hp, hv]
    apply hne
    simp_rw [heq]
    rw [sum_sub_distrib, sub_eq_zero]
    simp only [C, Fintype.card_subtype] at he
    simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] using congrArg (Nat.cast : ℕ → ℝ) he
  have aux (a b : ℝ) (hab : ∀ v, σ v = a ∨ σ v = b) (ha : a ≠ -a)
      (hlt : Fintype.card (C b) < Fintype.card (C a)) :
      ∃ u : V → ℂ, u ≠ 0 ∧ (∀ v, ¬P v → u v = 0) ∧ (∀ v, P v → D u v = 0) := by
    obtain ⟨u, hn, hu, hd⟩ := cut_kernel D (fun v => P v ∧ σ v = a)
      (fun v => P v ∧ σ v = b) hlt
    refine ⟨u, hn, fun v hv => hu v fun h => hv h.1, ?_⟩
    intro v hv
    rcases hab v with he | he
    · apply hodd u v
      intro w hw
      apply hu w
      intro hh
      exact ha (hh.2.symm.trans (hw.trans (congrArg Neg.neg he)))
    · exact hd v ⟨hv, he⟩
  rcases lt_or_gt_of_ne hc with h | h
  · exact aux (-1) 1 (fun v => (hs v).symm) (by norm_num) h
  · exact aux 1 (-1) hs (by norm_num) h

/-- Maximal modulus in each fiber, extended by zero on an empty fiber. -/
lemma fiber_envelope {X : Type} (π : V → X) (u : V → ℂ) (hn : u ≠ 0) :
    ∃ g : X → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ v, ‖u v‖ ≤ g (π v)) ∧
      ∀ x, g x = 0 ∨ ∃ v, π v = x ∧ g x = ‖u v‖ := by
  obtain ⟨v₀, _⟩ := Function.ne_iff.mp hn
  have hV : (univ : Finset V).Nonempty := ⟨v₀, mem_univ _⟩
  let r (x : X) (v : V) := if π v = x then ‖u v‖ else 0
  refine ⟨fun x => univ.sup' hV (r x), ?_, ?_, ?_⟩
  · intro x
    exact le_sup'_of_le (r x) (mem_univ v₀) (ite_nonneg (norm_nonneg _) le_rfl)
  · intro v
    exact le_sup'_of_le (r (π v)) (mem_univ v) (by simp [r])
  · intro x
    obtain ⟨v, _, he⟩ := exists_mem_eq_sup' hV (r x)
    by_cases h : π v = x
    · exact Or.inr ⟨v, h, he.trans (ite_eq_left h)⟩
    · exact Or.inl (he.trans (ite_eq_right h))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
  {B : Type} (f : (∀ i, A i) → B) (c : ι → ℝ)

lemma graph_nonneg (g : EuclideanSpace ℝ (∀ i, A i)) (hg : ∀ x, 0 ≤ g x) (x : ∀ i, A i) :
    0 ≤ graphMap f c g x := by
  rw [graphMap_apply]
  exact sum_nonneg fun y _ => mul_nonneg (adjacency_nonneg f c x y) (hg y)

/-- Partial matchings allow the use of fiber maxima. Apply the comparison twice,
using `D² = M I` instead of converting the lifted operator to a Hilbert norm. -/
theorem transfer (π : V → (∀ i, A i)) (D : (V → ℂ) →ₗ[ℂ] (V → ℂ)) (M : ℝ)
    (hsq : ∀ u v, D (D u) v = (M : ℂ) * u v)
    (hrow : ∀ (u : V → ℂ) (g : EuclideanSpace ℝ (∀ i, A i)),
      (∀ x, 0 ≤ g x) → (∀ v, ‖u v‖ ≤ g (π v)) → ∀ v,
      (∀ w, f (π w) = f (π v) → u w = 0) → ‖D u v‖ ≤ graphMap f c g (π v))
    (b : B) (u : V → ℂ) (hn : u ≠ 0) (hu : ∀ v, f (π v) ≠ b → u v = 0)
    (hd : ∀ v, f (π v) = b → D u v = 0) : M ≤ spectral f c ^ 2 := by
  obtain ⟨r, hr, hr₁, hr₂⟩ := fiber_envelope π u hn
  let g : EuclideanSpace ℝ (∀ i, A i) := WithLp.toLp 2 r
  let T := graphMap f c
  have hg : ∀ x, 0 ≤ g x := hr
  have hg₁ : ∀ x, 0 ≤ T g x := graph_nonneg f c g hg
  have hg₂ : ∀ x, 0 ≤ T (T g) x := graph_nonneg f c (T g) hg₁
  have h₁ (v : V) : ‖D u v‖ ≤ T g (π v) := by
    by_cases hv : f (π v) = b
    · rw [hd v hv, norm_zero]
      exact hg₁ _
    · exact hrow u g hg hr₁ v fun w hw => hu w (hw ▸ hv)
  have h₂ (v : V) : |M| * ‖u v‖ ≤ T (T g) (π v) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, ← hsq]
    by_cases hv : f (π v) = b
    · exact hrow (D u) (T g) hg₁ h₁ v fun w hw => hd w (hw.trans hv)
    · rw [hsq, hu v hv, mul_zero, norm_zero]
      exact hg₂ _
  have hbound : ‖M • g‖ ≤ ‖T (T g)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    apply sum_le_sum
    intro x _
    apply sq_le_sq.mpr
    change |M * r x| ≤ |T (T g) x|
    rw [abs_mul, abs_of_nonneg (hr x), abs_of_nonneg (hg₂ x)]
    rcases hr₂ x with h | ⟨v, rfl, h⟩
    · rw [h, mul_zero]
      exact hg₂ _
    · rw [h]
      exact h₂ v
  have hgpos : 0 < ‖g‖ := by
    apply norm_pos_iff.mpr
    intro he
    apply hn
    funext v
    apply norm_le_zero_iff.mp
    have hh : ‖u v‖ ≤ g (π v) := hr₁ v
    rw [he] at hh
    exact hh
  apply le_of_mul_le_mul_right _ hgpos
  calc
    M * ‖g‖ ≤ ‖M • g‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hgpos.le
    _ ≤ ‖T (T g)‖ := hbound
    _ ≤ ‖T‖ * ‖T g‖ := T.le_opNorm _
    _ ≤ ‖T‖ * (‖T‖ * ‖g‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ = spectral f c ^ 2 * ‖g‖ := by rw [sq, mul_assoc]; rfl

end MarySensitivity
