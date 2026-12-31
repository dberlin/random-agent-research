module

public import TermTransfer
public import ProductLawConverse

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Seed
open Finset ProductLaw
open scoped Classical
variable {I J : Type} {m : ℕ}

def paint (A : J ↪ Finset (Fin m)) (σ : Cube (Fin m)) : Cube J :=
  fun i => decide (walsh (A i) σ = 1)

lemma color_sign (A : J ↪ Finset (Fin m)) (σ : Cube (Fin m)) (i : J) :
    sgn (paint A σ i) = walsh (A i) σ := by
  rcases eq_or_eq_neg_of_abs_eq (show |walsh (A i) σ| = |(1:ℝ)| by
    rw [abs_walsh,abs_one]) with e|e <;> norm_num [paint,sgn,e]

def coin (_σ : Cube (Fin m)) := (Fintype.card (Cube (Fin m)):ℝ)⁻¹

lemma coin_nonneg (σ : Cube (Fin m)) : 0 ≤ coin σ := by unfold coin; positivity

lemma coin_total (m : ℕ) : (∑ σ : Cube (Fin m), coin σ) = 1 := by
  rw [show coin (m:=m) = fun _ => (Fintype.card (Cube (Fin m)):ℝ)⁻¹ from rfl,
    sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (show (Fintype.card (Cube (Fin m)):ℝ) ≠ 0 by positivity)

private lemma walsh_sum {X : Type} [Fintype X] (s t : Finset X) (c : Fintype (Cube X)) :
    ((@Fintype.card (Cube X) c : ℝ)⁻¹ * ∑ x ∈ @Finset.univ _ c, walsh s x * walsh t x) =
      if s = t then 1 else 0 := by
  have same (d : Fintype (Cube X)) :
      ((@Fintype.card (Cube X) c : ℝ)⁻¹ * ∑ x ∈ @Finset.univ _ c, walsh s x * walsh t x) =
      ((@Fintype.card (Cube X) d : ℝ)⁻¹ * ∑ x ∈ @Finset.univ _ d, walsh s x * walsh t x) := by
    rw [Subsingleton.elim c d]
  refine Eq.trans (b:=unifAvg (fun x => walsh s x * walsh t x)) ?_ ?_
  · rw [unifAvg,smul_eq_mul]
    exact same _
  · by_cases h : s = t
    · rw [ite_eq_left h]
      exact (walsh_orthog s t).trans (ite_eq_left h)
    rw [ite_eq_right h]
    exact (walsh_orthog s t).trans (ite_eq_right h)

lemma colors (A : J ↪ Finset (Fin m)) (i j : J) :
    ∑ σ, coin σ * (sgn (paint A σ i)*sgn (paint A σ j)) = if i = j then 1 else 0 := by
  simp only [coin,color_sign,← Finset.mul_sum]
  rw [walsh_sum]
  by_cases h : i = j
  · subst j; simp
  rw [ite_eq_right (A.injective.ne h),ite_eq_right h]

variable [Fintype I] [Fintype J]

/-- Only the restricted color family needs to admit bounded approximants. -/
theorem masked {T : Cube I → Finset J} {w d : ℕ}
    (terms : ∀ i, Deg (ordinary I).coord w (mask T i)) (A : J ↪ Finset (Fin m)) (s : Cube J)
    (low : ∀ σ, bdeg (colored T s (paint A σ)) ≤ d) :
    ∃ q, Deg (ordinary I).coord (w+2*d) q ∧ (∀ x, 0 ≤ q x) ∧ (∀ x, q x ≤ 1) ∧
      (∀ x, T x = ∅ → q x = 0) ∧ ∀ x, (hits (T x) s).card = 1 → 1/9 ≤ q x := by
  choose p hp using fun σ => optimal (ordinary I) (colored T s (paint A σ))
  let c := fun i x => ∑ σ, coin σ * (sgn (paint A σ i) * p σ x)
  let q := fun x => ∑ i, mask T i x * (c i x)^2
  have nn (x i) : 0 ≤ mask T i x * (c i x)^2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    unfold mask; split <;> norm_num
  refine ⟨q,?_,fun x => sum_nonneg fun i _ => nn x i,?_,?_,?_⟩
  · refine Deg.sum _ (fun i x => mask T i x*(c i x)^2) fun i _ => (terms i).mul ?_
    have e : Deg (ordinary I).coord d (c i) :=
      Deg.sum univ (fun σ x => coin σ * (sgn (paint A σ i) * p σ x)) fun σ _ =>
        (((hp σ).1.mono (low σ)).smul _).smul _
    exact e.pow 2
  · intro x
    exact color_energy coin (fun σ => p σ x) (fun i σ => sgn (paint A σ i)) (fun i => mask T i x)
      coin_nonneg (coin_total m) (fun σ => (hp σ).2.1 _) (fun i => by unfold mask; split <;> norm_num)
      (colors A)
  · intro x hx
    simp [q,mask,hx]
  · intro x hx
    obtain ⟨i,hi⟩ := card_eq_one.mp hx
    have hit : i ∈ T x := (mem_filter.mp (show i ∈ hits (T x) s by rw [hi]; simp)).1
    refine le_trans ?_ (single_le_sum (f:=fun j => mask T j x*(c j x)^2)
      (fun j _ => nn x j) (mem_univ i))
    rw [mask,ite_eq_left hit,one_mul]
    exact isolated_color coin (fun σ => p σ x) (fun σ => sgn (paint A σ i)) coin_nonneg (coin_total m)
      (fun σ => (hp σ).2.2 x _ (colored_unique hi (paint A σ)))

end PartialComposition.Isolation.Seed
