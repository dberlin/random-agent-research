module

public import ArcGlobal

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Finset Real Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)

def edgeLoss (i j k : Fin (n+2)) :=
  arcsin (T.weights.x i j) + arcsin (T.weights.x i k) + arcsin (T.weights.x j k) - 3*arcsin (s n)

lemma loss_formula (hn : 3 ≤ n) {i j k : Fin (n+2)} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    T.edgeLoss i j k = 4*π*(benchmark hn - T.internalAngle {i,j,k}) := by
  have hc : ({i,j,k} : Finset (Fin (n+2))).card = 3 := by simp [hij,hik,hjk]
  obtain ⟨U,hU⟩ := regular_exists n
  have reg {a b} (ne : a ≠ b) : U.weights.x a b = s n := by
    have e := (U.gram a b).trans (U.normals_of_regular hU a b)
    simpa only [regular,covariance,ite_eq_right ne,neg_inj] using e
  have f (V : FacetSimplex n) := V.direction_triple (by omega) hij hik.symm hjk.symm
  have h₁ := f U
  have h₂ := f T
  rw [U.directionAngle_eq _ (by omega),U.regular_attains hU,← benchmark_eq hn hc,
    reg hij,reg hik,reg hjk] at h₁
  rw [T.directionAngle_eq _ (by omega)] at h₂
  unfold edgeLoss
  linarith only [h₁,h₂]

lemma worst_loss (hn : 3 ≤ n) :
    IsGreatest {e : ℝ | ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ T.edgeLoss i j k = e}
      (T.tripleDeficit hn) := by
  constructor
  · obtain ⟨I,hI,he⟩ := T.minimum_attained hn
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hI
    refine ⟨i,j,k,hij,hik,hjk,?_⟩
    rw [T.loss_formula hn hij hik hjk,he,tripleDeficit]
  · rintro _ ⟨i,j,k,hij,hik,hjk,rfl⟩
    have hc : ({i,j,k} : Finset (Fin (n+2))).card = 3 := by simp [hij,hik,hjk]
    rw [T.loss_formula hn hij hik hjk,tripleDeficit]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (T.minimum_le hn hc) _) (by positivity)

lemma priced_pair (hn : 3 ≤ n) {i j : Fin (n+2)} (hij : i ≠ j) {y : ℝ}
    (hy : 0 ≤ y) (hxy : 0 ≤ T.weights.x i j+y)
    (he : (1-(T.weights.w i+T.weights.w j))*(2*y) = (T.weights.w i+T.weights.w j)*(1-T.weights.x i j))
    (hg : 3*s n ≤ T.weights.x i j+2*y) :
    T.weights.x i j+2*y-3*s n ≤ T.tripleDeficit hn := by
  obtain ⟨hr,k,hki,hkj,hk⟩ := T.weights.third_weighted (by omega) hij
  rw [← he,mul_div_cancel_left₀ _ (sub_pos.mpr hr).ne'] at hk
  refine (arc_triple_gap (T.normal_range (by omega) hij).2 (T.normal_range (by omega) hki.symm).2
    (T.normal_range (by omega) hkj.symm).2 hy hxy hk (by unfold s; positivity) hg).trans ?_
  exact (T.worst_loss hn).2 ⟨i,j,k,hij,hki.symm,hkj.symm,rfl⟩

end PachSelection.FacetSimplex
