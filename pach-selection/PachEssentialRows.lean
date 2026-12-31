module

public import PachSphericalSupport
public import PachGramVariation

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Finset MeasureTheory
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- A positive region with no redundant defining inequality. -/
def Essential (u : ι → κ → ℝ) : Prop := 0 < chance univ u ∧ ∀ i, chance univ u < deletion u i

variable {u : ι → κ → ℝ}

lemma Essential.separate (h : Essential u) (i : ι) :
    ∃ x, u i ⬝ᵥ x ≤ 0 ∧ ∀ j, j ≠ i → 0 < u j ⬝ᵥ x := by
  by_contra! hn
  apply (h.2 i).ne
  unfold chance deletion chance
  apply integral_congr_ae
  filter_upwards with x
  unfold mask
  rw [← mul_prod_erase univ _ (mem_univ i)]
  by_cases hi : 0 < u i ⬝ᵥ x
  · rw [ite_eq_left hi,one_mul]
  obtain ⟨j,hj,hx⟩ := hn x (le_of_not_gt hi)
  rw [prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) (ite_eq_right (not_lt.mpr hx)),mul_zero]

omit [DecidableEq ι] in
lemma relation_dot {a : ι → ℝ} (ha : (∑ i, a i • u i) = 0) (x : κ → ℝ) :
    ∑ i, a i*(u i ⬝ᵥ x) = 0 := by
  have h := congrArg (fun y : κ → ℝ => y ⬝ᵥ x) ha
  simpa only [sum_dotProduct,smul_dotProduct,smul_eq_mul,zero_dotProduct] using h

omit [DecidableEq ι] in
private lemma negative_sum {f : ι → ℝ} (hle : ∀ j, f j ≤ 0) (i : ι) (hi : f i < 0) :
    ∑ j, f j < 0 := by
  have h : 0 < ∑ j, -f j := sum_pos' (fun j _ => neg_nonneg.mpr (hle j))
    ⟨i,mem_univ _,neg_pos.mpr hi⟩
  rwa [sum_neg_distrib,neg_pos] at h

lemma Essential.positive_coefficient (h : Essential u) {a : ι → ℝ}
    (ha : (∑ i, a i • u i) = 0) (hn : a ≠ 0) : ∃ i, 0 < a i := by
  by_contra! hle
  obtain ⟨x,hx⟩ := (chance_positive u).mp h.1
  have hne : ∃ i, a i ≠ 0 := by by_contra! he; exact hn (funext he)
  obtain ⟨i,hi⟩ := hne
  have hs : (∑ j, a j*(u j ⬝ᵥ x)) < 0 := negative_sum
    (fun j => mul_nonpos_of_nonpos_of_nonneg (hle j) (hx j).le) i
    (mul_neg_of_neg_of_pos ((hle i).lt_of_ne hi) (hx i))
  exact hs.ne (relation_dot ha x)

omit [DecidableEq ι] [Fintype κ] in
lemma relation_neg {a : ι → ℝ} (ha : (∑ i, a i • u i) = 0) : (∑ i, (-a) i • u i) = 0 := by
  simp only [Pi.neg_apply,neg_smul,sum_neg_distrib,ha,neg_zero]

lemma Essential.another_positive (h : Essential u) {a : ι → ℝ}
    (ha : (∑ i, a i • u i) = 0) (i : ι) (hi : 0 < a i) :
    ∃ j, j ≠ i ∧ 0 < a j := by
  have hn : a ≠ 0 := fun he => hi.ne' (congrFun he i)
  obtain ⟨k,hk⟩ := h.positive_coefficient (relation_neg ha) (neg_ne_zero.mpr hn)
  have hk' : a k < 0 := neg_pos.mp hk
  have hki : k ≠ i := fun he => (he ▸ hk' : a i < 0).not_ge hi.le
  obtain ⟨x,hx,hx'⟩ := h.separate i
  by_contra! hle
  have hnonpos (j : ι) : a j*(u j ⬝ᵥ x) ≤ 0 := by
    by_cases he : j = i
    · subst j; exact mul_nonpos_of_nonneg_of_nonpos hi.le hx
    exact mul_nonpos_of_nonpos_of_nonneg (hle j he) (hx' j he).le
  have hs : (∑ j, a j*(u j ⬝ᵥ x)) < 0 := negative_sum hnonpos k
    (mul_neg_of_neg_of_pos hk' (hx' k hki))
  exact hs.ne (relation_dot ha x)

/-- In dimension four every nonzero relation has exactly two strict
coefficients of each sign. In particular every three rows are independent. -/
theorem Essential.two_two {u : Fin 4 → κ → ℝ} (h : Essential u) {a : Fin 4 → ℝ}
    (ha : (∑ i, a i • u i) = 0) (hn : a ≠ 0) :
    (univ.filter fun i => 0 < a i).card = 2 ∧ (univ.filter fun i => a i < 0).card = 2 ∧
      ∀ i, a i ≠ 0 := by
  let P := univ.filter fun i => 0 < a i
  let N := univ.filter fun i => a i < 0
  have htwo (b : Fin 4 → ℝ) (hb : (∑ i, b i • u i) = 0) (hne : b ≠ 0) :
      1 < (univ.filter fun i => 0 < b i).card := by
    obtain ⟨i,hi⟩ := h.positive_coefficient hb hne
    obtain ⟨j,hj,hj'⟩ := h.another_positive hb i hi
    exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj'⟩,i,mem_filter.mpr ⟨mem_univ _,hi⟩,hj⟩
  have hP : 1 < P.card := htwo a ha hn
  have hN : 1 < N.card := by simpa [N] using htwo (-a) (relation_neg ha) (neg_ne_zero.mpr hn)
  have hd : Disjoint P N := disjoint_left.mpr fun _ hp hn' =>
    (mem_filter.mp hp).2.not_ge (mem_filter.mp hn').2.le
  have hcard : (P ∪ N).card ≤ 4 := card_le_univ _
  rw [card_union_of_disjoint hd] at hcard
  have he : P ∪ N = univ := eq_univ_of_card _ (by rw [card_union_of_disjoint hd,Fintype.card_fin]; omega)
  change P.card = 2 ∧ N.card = 2 ∧ _
  refine ⟨by omega,by omega,fun i => ?_⟩
  have hi : i ∈ P ∪ N := he.symm ▸ mem_univ i
  exact (mem_union.mp hi).elim (fun hp => (mem_filter.mp hp).2.ne') (fun hn' => (mem_filter.mp hn').2.ne)

end PachSelection.Spherical
