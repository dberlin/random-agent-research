module

public import PachLocalFactor
public import PachLocalDirection
public import PachAngleMinimum

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Orthant Filter Topology Finset Real
variable {n : ℕ} {I : Finset (Fin (n+2))}
local notation "ι" => Fin (n+2)

lemma regular_positive (hc : I.card < n+2) : Positive I (regular n) := by
  obtain ⟨U,hU⟩ := FacetSimplex.regular_exists n
  rw [show regular n = U.weights.covariance by funext p q; rw [U.gram,U.normals_of_regular hU]]
  exact U.gram_positive _ hc

lemma regular_conditional (i j : ι) (hij : i ≠ j) (p q : ↥(rest I i j)) :
    conditional (regular n) i j p.val q.val = (if p = q then 1 else -s n) -
      ((-s n - (-s n)*(-s n))*(-s n) + (-s n - (-s n)*(-s n))*(-s n))/(1-(-s n)^2) := by
  obtain ⟨hpj,hp⟩ := mem_erase.mp p.property
  obtain ⟨hqj,hq⟩ := mem_erase.mp q.property
  have hpi := (mem_erase.mp hp).1
  have hqi := (mem_erase.mp hq).1
  by_cases h : p = q
  · subst q; simp [conditional,correction,pairDet,regular,hij,hpi,hpj]
  · have hpq : p.val ≠ q.val := fun e => h (Subtype.ext e)
    simp only [conditional,correction,pairDet,regular,ite_true,ite_eq_right hij,ite_eq_right hpi,
      ite_eq_right hpj,ite_eq_right hqi,ite_eq_right hqj,ite_eq_right hpq,ite_eq_right h,one_mul]

lemma regular_factor_eq {i j a b : ι} (hi : i ∈ I) (hj : j ∈ I) (ha : a ∈ I) (hb : b ∈ I)
    (hij : i ≠ j) (hab : a ≠ b) : factor I (regular n) i j = factor I (regular n) a b := by
  have hc : (rest I i j).card = (rest I a b).card := by
    rw [rest,rest,card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩),card_erase_of_mem hi,
      card_erase_of_mem (mem_erase.mpr ⟨hab.symm,hb⟩),card_erase_of_mem ha]
  let e : ↥(rest I i j) ≃ ↥(rest I a b) := Fintype.equivOfCardEq (by simpa using hc)
  have he : probability (rest I i j) (conditional (regular n) i j) =
      probability (rest I a b) (conditional (regular n) a b) := by
    apply probability_reindex e
    intro p q
    rw [regular_conditional i j hij p q,regular_conditional a b hab (e p) (e q)]
    simp only [e.injective.eq_iff]
  have hd : pairDet (regular n) i j = pairDet (regular n) a b := by simp [pairDet,regular,hij,hab]
  rw [factor,factor,ite_eq_right hij,ite_eq_right hab,hd,ratio,ratio,he,hc]

theorem regular_factor (hc : I.card < n+2) (hq : 2 ≤ I.card) :
    ∃ b : ℝ, 0 < b ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → factor I (regular n) i j = b := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hq
  exact ⟨_,factor_pos (regular_positive hc) hi hj,
    fun _ ha _ hb hab => regular_factor_eq ha hb hi hj hab hij⟩

lemma segment_regular_limit {F : ℕ → FacetWeights n} {t : ℕ → ℝ}
    (hf : Tendsto (fun k => (F k).distance) atTop (𝓝 0)) (ht : ∀ k, t k ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun k => segment (F k).covariance (regular n) (t k)) atTop (𝓝 (regular n)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have he (k : ℕ) : |segment (F k).covariance (regular n) (t k) i j-regular n i j| ≤ (F k).distance := by
    rw [show segment (F k).covariance (regular n) (t k) i j-regular n i j =
      -(1-t k)*(regular n i j-(F k).covariance i j) by unfold Orthant.segment; ring,
      (F k).gap_eq,abs_mul,abs_neg,abs_of_pos (sub_pos.mpr (ht k).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (ht k).1.le)).trans
      (entry_frobenius (F k).H i j)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (hf.neg.const_add (regular n i j)))
    (by simpa using hf.const_add (regular n i j))
  · intro k; linarith only [(abs_le.mp (he k)).1]
  · intro k; linarith only [(abs_le.mp (he k)).2]

end PachSelection.FacetWeights
