module

public import SpectralThinning
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section
noncomputable section
namespace RationalWalsh
open Finset JumpCharge Module
open scoped BigOperators RealInnerProductSpace symmDiff

variable {I E : Type*} {X : I → Type*}

/-- Degree on a product: sums of functions of at most `d` coordinates. -/
inductive Degree [Add E] (d : ℕ) : ((∀ i, X i) → E) → Prop where
  | localize (S : Finset I) (hs : S.card ≤ d) {f : (∀ i, X i) → E}
      (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : Degree d f
  | add {f g} (hf : Degree d f) (hg : Degree d g) : Degree d (fun x => f x + g x)

theorem Degree.const [Add E] (d : ℕ) (a : E) : Degree (X := X) d (fun _ => a) :=
  .localize ∅ (by simp) (by intros; rfl)

theorem Degree.sum [AddCommMonoid E] {J : Type*} (s : Finset J) {d : ℕ}
    {f : J → (∀ i, X i) → E} (h : ∀ j ∈ s, Degree d (f j)) :
    Degree d (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _ _
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact .add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Degree.comp [Add E] {Y : I → Type*} {f : (∀ i, X i) → E} {d : ℕ}
    (h : Degree d f) (u : ∀ i, Y i → X i) : Degree d (fun y => f (fun i => u i (y i))) := by
  induction h with
  | localize S hs hf => exact .localize S hs fun x y he => hf _ _ fun i hi => congrArg (u i) (he i hi)
  | add _ _ ih ig => exact .add ih ig

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Degree.scale {f : (∀ i, X i) → E} {d : ℕ} (h : Degree d f) (c : ℝ) :
    Degree d (fun x => c • f x) := by
  induction h with
  | localize S hs hf => exact .localize S hs fun x y he => congrArg (c • ·) (hf x y he)
  | add _ _ ih ig => simp only [smul_add]; exact .add ih ig

theorem Degree.mulVec {f : (∀ i, X i) → ℝ} {g : (∀ i, X i) → E} {d e : ℕ}
    (h : Degree d f) (k : Degree e g) : Degree (d+e) (fun x => f x • g x) := by
  induction h with
  | add _ _ ih ig => simp only [add_smul]; exact .add ih ig
  | localize S hs hf =>
    induction k with
    | add _ _ ih ig => simp only [smul_add]; exact .add ih ig
    | localize T ht hg =>
      classical
      exact .localize (S ∪ T) ((card_union_le ..).trans (Nat.add_le_add hs ht)) fun x y he =>
        congrArg₂ (· • ·) (hf x y fun i hi => he i (mem_union_left _ hi))
          (hg x y fun i hi => he i (mem_union_right _ hi))

theorem walsh_degree (S : Finset I) {d : ℕ} (hS : S.card ≤ d) : Degree d (walsh S) := by
  apply Degree.localize S hS
  intro x y he
  exact prod_congr rfl fun i hi => by rw [he i hi]

section Cube
variable [DecidableEq I] [Fintype I]

def coeff (f : Cube I → E) (S : Finset I) :=
  (Fintype.card (Cube I) : ℝ)⁻¹ • ∑ z, walsh S z • f z

theorem coeff_add (f g : Cube I → E) (S : Finset I) :
    coeff (fun z => f z + g z) S = coeff f S + coeff g S := by
  simp only [coeff, smul_add, sum_add_distrib]

theorem coeff_smul (f : Cube I → E) (c : ℝ) (S : Finset I) :
    coeff (fun z => c • f z) S = c • coeff f S := by
  simp only [coeff, smul_sum, smul_comm c]

theorem coeff_zero_of_invariant {f : Cube I → E} {i : I} {S : Finset I} (hi : i ∈ S)
    (hf : ∀ z, f (toggle i z) = f z) : coeff f S = 0 := by
  have he := Equiv.sum_comp (Function.Involutive.toPerm (toggle i) (toggle_toggle i))
    (fun z => walsh S z • f z)
  change (∑ z, walsh S (toggle i z) • f (toggle i z)) = _ at he
  simp only [SpectralThinning.walsh_toggle, ite_eq_left hi, hf, neg_smul, sum_neg_distrib] at he
  have hz : (∑ z, walsh S z • f z) = 0 := by
    apply (smul_eq_zero.mp (show (2 : ℝ) • (∑ z, walsh S z • f z) = 0 by
      rw [two_smul, ← neg_eq_iff_add_eq_zero, he])).resolve_left (by norm_num)
  rw [coeff, hz, smul_zero]

theorem Degree.vanish {f : Cube I → E} {d : ℕ} (h : Degree d f) {S : Finset I}
    (hs : d < S.card) : coeff f S = 0 := by
  induction h with
  | add _ _ ih ig => rw [coeff_add, ih, ig, add_zero]
  | localize T ht hf =>
    obtain ⟨i, hi, ht'⟩ := not_subset.mp (show ¬ S ⊆ T from fun h => hs.not_ge ((card_le_card h).trans ht))
    apply coeff_zero_of_invariant hi
    intro z
    apply hf
    intro j hj
    have : j ≠ i := by rintro rfl; contradiction
    simp [toggle, this]

private theorem delta (x y : Cube I) :
    ∑ S, walsh S x * walsh S y = if x = y then (Fintype.card (Cube I) : ℝ) else 0 := by
  let g (z : Cube I) (i : I) := if z i then (-1 : ℝ) else 1
  have he := prod_one_add (f := fun i => g x i * g y i) univ
  rw [powerset_univ] at he
  simp only [prod_mul_distrib] at he
  change (∑ S : Finset I, (∏ i ∈ S, g x i) * ∏ i ∈ S, g y i) = _
  rw [← he]
  split
  · subst y
    have ht (i : I) : 1 + g x i * g x i = 2 := by unfold g; split <;> norm_num
    simp [ht, Cube]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    unfold g
    cases hx : x i <;> cases hy : y i <;> simp_all

theorem inversion (f : Cube I → E) (x : Cube I) : (∑ S, walsh S x • coeff f S) = f x := by
  simp only [coeff, smul_sum, smul_smul]
  rw [sum_comm]
  have he (y : Cube I) : (∑ S, (walsh S x * ((Fintype.card (Cube I) : ℝ)⁻¹ * walsh S y)) • f y) =
      if x = y then f y else 0 := by
    rw [← sum_smul]
    simp only [mul_left_comm (walsh _ x), ← mul_sum, delta]
    split <;> simp
  simp only [he, sum_ite_eq, mem_univ, ite_true]

theorem parseval (f : Cube I → E) : (∑ S, ‖coeff f S‖ ^ 2) = 𝔼 z, ‖f z‖ ^ 2 := by
  conv_rhs => arg 2; ext z; rw [← inversion f z]
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, expect_sum_comm, ← expect_mul,
    SpectralThinning.walsh_pair, ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, ite_true]

omit [Fintype I] in
theorem walsh_mul (S T : Finset I) (z : Cube I) : walsh S z * walsh T z = walsh (S ∆ T) z := by
  have hu : Disjoint (S \ T) (T \ S) := sdiff_disjoint.mono_right sdiff_subset
  have hsq : walsh (S ∩ T) z * walsh (S ∩ T) z = 1 := by
    unfold walsh
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => by split <;> norm_num
  have h (U V : Finset I) : walsh U z = walsh (U \ V) z * walsh (U ∩ V) z := by
    unfold walsh
    rw [← prod_union (sdiff_disjoint.mono_right inter_subset_right), sdiff_union_inter]
  rw [h S T, h T S, inter_comm T S, mul_mul_mul_comm, hsq, mul_one]
  exact (prod_union hu).symm

theorem translate (g : Cube I → E) (R S : Finset I) :
    coeff (fun z => walsh R z • g z) S = coeff g (S ∆ R) := by
  simp only [coeff, smul_smul, walsh_mul]
end Cube

section Rank
variable {L K J : Type*} [Fintype L] [Fintype K] [DecidableEq L]

/-- Trace estimate on a block with a known injectively parametrized null space. -/
theorem contraction (s : Finset J) (A : J → EuclideanSpace ℝ L →ₗ[ℝ] E)
    (N : EuclideanSpace ℝ K →ₗ[ℝ] EuclideanSpace ℝ L) (hn : Function.Injective N)
    (hz : ∀ x j, j ∈ s → A j (N x) = 0) {C : ℝ}
    (ha : ∀ x, (∑ j ∈ s, ‖A j x‖ ^ 2) ≤ C * ‖x‖ ^ 2) :
    (∑ i : L, ∑ j ∈ s, ‖A j (EuclideanSpace.single i 1)‖ ^ 2) ≤
      C * ((Fintype.card L : ℝ) - Fintype.card K) := by
  let U := LinearMap.range N
  let V := Uᗮ
  let b := stdOrthonormalBasis ℝ V
  have trace : (∑ i : L, ‖V.orthogonalProjectionOnto (EuclideanSpace.single i 1)‖ ^ 2) =
      (finrank ℝ V : ℝ) := by
    simp_rw [← b.sum_sq_inner_right, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      EuclideanSpace.inner_single_right]
    rw [sum_comm]
    have he (i : Fin (finrank ℝ V)) : ‖(b i : EuclideanSpace ℝ L)‖ = 1 := b.orthonormal.norm_eq_one i
    simp [← EuclideanSpace.real_norm_sq_eq, he]
  have dim : finrank ℝ U + finrank ℝ V = Fintype.card L := by
    rw [← finrank_euclideanSpace (𝕜 := ℝ) (ι := L)]
    exact U.finrank_add_finrank_orthogonal
  have hdim : finrank ℝ U = Fintype.card K := by
    rw [← finrank_euclideanSpace (𝕜 := ℝ) (ι := K)]
    exact LinearMap.finrank_range_of_inj hn
  have de : (finrank ℝ V : ℝ) = (Fintype.card L : ℝ) - Fintype.card K := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, ← hdim, add_comm, dim]
  rw [← de, ← trace, mul_sum]
  apply sum_le_sum
  intro i _
  let x : EuclideanSpace ℝ L := EuclideanSpace.single i 1
  have hv : x - V.starProjection x ∈ U := by
    simpa only [V, Submodule.orthogonal_orthogonal] using
      Submodule.sub_starProjection_mem_orthogonal (K := V) x
  obtain ⟨y, hy⟩ := hv
  refine le_trans (le_of_eq ?_) (ha (V.starProjection x))
  apply sum_congr rfl
  intro j hj
  have h := hz y j hj
  rw [hy, map_sub, sub_eq_zero] at h
  rw [show A j (EuclideanSpace.single i 1) = _ from h]
end Rank
end RationalWalsh
