module

public import PachRefineExpand
public import PachRefineCover
public import PachRefineMinor
public import PachProject

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix WithLp Module
variable {d : ℕ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def fixed (v : Fin d → Vec d) (S : Finset (Fin d)) (i : Fin d) : Mat d :=
  if i ∈ S then vecMulVec (v i) (v i) else 1

lemma fixed_psd (v : Fin d → Vec d) (S : Finset (Fin d)) (i : Fin d) : (fixed v S i).PosSemidef := by
  unfold fixed
  split
  · exact outer_psd _
  exact PosSemidef.one

lemma projector_mass (W : Submodule ℝ (Space d)) (u : Fin d → Vec d)
    (id : (1 : Mat d) = ∑ j, vecMulVec (u j) (u j)) :
    (∑ j, ‖W.starProjection (toLp 2 (u j))‖^2) = (finrank ℝ W : ℝ) := by
  have proj := subspaceProjector_isStarProjection W
  have h := projection_mixed_moment (w := fun _ => (1:ℝ)) (x := u) (B := 1)
    (by simpa only [one_smul] using id) proj (subspaceProjector W)
  simp only [real_inner_self_eq_norm_sq,one_mul,proj.isIdempotentElem.eq,mul_one,trace_subspaceProjector] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun j _ => by rw [← toEuclideanCLM_subspaceProjector]; rfl

lemma free_add (v : Fin d → Vec d) (S : Finset (Fin d)) {i} (fresh : i ∉ S) (u : Fin d → Vec d)
    (id : (1 : Mat d) = ∑ j, vecMulVec (u j) (u j)) :
    (∑ j, (rowGram (Function.update v i (u j)) (insert i S)).det) =
      (d-S.card : ℕ)*(rowGram v S).det := by
  let f := fun k => toLp 2 (v k)
  let W := sp f S
  have one (j) : (rowGram (Function.update v i (u j)) (insert i S)).det =
      ‖Wᗮ.starProjection (toLp 2 (u j))‖^2 * (rowGram v S).det := by
    let g := fun k => toLp 2 (Function.update v i (u j) k)
    have old : (fun k : S => g k.val) = fun k : S => f k.val := by
      funext k
      exact congrArg (toLp 2) (Function.update_of_ne (show k.val ≠ i from fun e => fresh (e ▸ k.property)) _ _)
    have span : sp g S = W := congrArg (fun z : S → Space d => Submodule.span ℝ (Set.range z)) old
    have det : gramOn g S = gramOn f S := congrArg (Matrix.gram ℝ) old
    rw [rowGram_eq_gramOn,rowGram_eq_gramOn,det_gramOn_insert _ fresh]
    change ‖(sp g S)ᗮ.starProjection (g i)‖^2 * (gramOn g S).det = _
    rw [span,det,show g i = toLp 2 (u j) by simp [g]]
  simp_rw [one]
  rw [← sum_mul,projector_mass _ u id]
  by_cases h : (rowGram v S).det = 0
  · rw [h,mul_zero,mul_zero]
  rw [rowGram_eq_gramOn] at h
  have dim : finrank ℝ W = S.card :=
    (finrank_span_eq_card (Matrix.linearIndependent_of_det_gram_ne_zero h)).trans (Fintype.card_coe S)
  have count := W.finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
  rw [show finrank ℝ Wᗮ = d-S.card by omega]

/-- Ordered free positions give a factorial, not a binomial coefficient. -/
theorem mixed_fixed (S : Finset (Fin d)) (v : Fin d → Vec d) :
    mixed (fixed v S) = ((d-S.card).factorial:ℝ)*(rowGram v S).det := by
  suffices ∀ n : ℕ, ∀ S : Finset (Fin d), d-S.card = n → ∀ v : Fin d → Vec d,
      mixed (fixed v S) = (n.factorial:ℝ)*(rowGram v S).det from this _ S rfl v
  intro n
  induction n with
  | zero =>
    intro S h v
    have card := card_le_univ S
    rw [Fintype.card_fin] at card
    have eq : S = univ := by
      apply eq_univ_of_card
      rw [Fintype.card_fin]
      omega
    subst S
    rw [show fixed v univ = fun i => vecMulVec (v i) (v i) by funext i; simp [fixed],mixed,
      Nat.factorial_zero,Nat.cast_one,one_mul]
    exact (momentPencil_rankOne (Matrix.of v)).trans (rowGram_univ_det (Matrix.of v)).symm
  | succ n ih =>
    intro S h v
    obtain ⟨i,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (univ : Finset (Fin d)).card by rw [card_univ,Fintype.card_fin]; omega)
    obtain ⟨V,factorV⟩ := factor (A := fun _ : Fin d => (1:Mat d)) (fun _ => PosSemidef.one)
    let u := V i
    have id : (1:Mat d) = ∑ j, vecMulVec (u j) (u j) := factorV i
    have eq (j) : Function.update (fixed v S) i (vecMulVec (u j) (u j)) =
        fixed (Function.update v i (u j)) (insert i S) := by
      funext k
      by_cases e : k = i <;> simp [fixed,e]
    have count : d-(insert i S).card = n := by rw [card_insert_of_notMem fresh]; omega
    rw [linear_one _ (fixed_psd v S) i (fun j => vecMulVec (u j) (u j))
      (fun j => outer_psd (u j)) (by simpa [fixed,fresh] using id)]
    simp_rw [eq,ih _ count]
    rw [← mul_sum,free_add v S fresh u id,h,Nat.factorial_succ,Nat.cast_mul]
    ring

end PachSelection.Refine
