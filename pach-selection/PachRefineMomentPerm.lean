module

public import PachRefineMomentBalance

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset
variable {d : ℕ} {D : Mat d} {c : ℝ}

structure PermLaw (D : Mat d) (c : ℝ) (p : Equiv.Perm (Fin d) → ℝ) : Prop where
  nn : ∀ σ, 0 ≤ p σ
  mass : ∑ σ, p σ = 1
  dom : ∀ i (f : Vec d), (∀ j, 0 ≤ f j) → c*(∑ σ, p σ*f (σ i)) ≤ ∑ j, D i j*f j

lemma Deficient.trim (h : Deficient D c) :
    ∃ p : Equiv.Perm (Fin d) → ℝ, (∀ σ, 0 ≤ p σ) ∧ c ≤ ∑ σ, p σ ∧
      ∀ i (f : Vec d), (∀ j, 0 ≤ f j) → ∑ σ, p σ*f (σ i) ≤ ∑ j, D i j*f j := by
  obtain ⟨B,hb,le⟩ := h.balance
  obtain ⟨w,nn,mass,repr⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hb
  let fee i j := (B i j-D i j)/B i j
  have bn i j := (h.nn i j).trans (le i j)
  have fn i j : 0 ≤ fee i j := div_nonneg (sub_nonneg.mpr (le i j)) (bn i j)
  have eq i j : B i j*fee i j = B i j-D i j := by
    unfold fee
    by_cases z : B i j = 0
    · rw [z,le_antisymm ((le i j).trans_eq z) (h.nn i j),zero_mul,sub_zero]
    exact mul_div_cancel₀ _ z
  have spent : (∑ σ, w σ * ∑ i, fee i (σ i)) ≤ 1-c := by
    simp only [Finset.mul_sum]
    rw [sum_comm]
    simp_rw [fun i => permutation_sum repr i (fee i),eq,sum_sub_distrib,
      (mem_doublyStochastic_iff_sum.mp hb).2.1]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact h.total
  let keep (σ : Equiv.Perm (Fin d)) := max 0 (1-∑ i, fee i (σ i))
  refine ⟨fun σ => w σ*keep σ,fun σ => mul_nonneg (nn σ) (le_max_left _ _),?_,?_⟩
  · have bound := sum_le_sum (s := univ) fun σ _ => mul_le_mul_of_nonneg_left
      (show 1-(∑ i, fee i (σ i)) ≤ keep σ from le_max_right _ _) (nn σ)
    simp only [mul_sub,mul_one,sum_sub_distrib,mass] at bound
    exact (by linarith only [spent] : c ≤ 1-∑ σ, w σ*∑ i, fee i (σ i)).trans bound
  intro i f fp
  have factor j : 0 ≤ 1-fee i j := by
    by_cases z : B i j = 0
    · simp [fee,z]
    rw [sub_nonneg]
    exact (div_le_one (lt_of_le_of_ne (bn i j) (Ne.symm z))).mpr (sub_le_self _ (h.nn i j))
  have bound (σ : Equiv.Perm (Fin d)) : keep σ ≤ 1-fee i (σ i) :=
    max_le (factor _) (sub_le_sub_left (single_le_sum (fun k _ => fn k (σ k)) (mem_univ i)) _)
  calc
    _ ≤ ∑ σ, w σ*((1-fee i (σ i))*f (σ i)) := by
      refine sum_le_sum fun σ _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bound σ) (nn σ)) (fp _)
    _ = _ := by
      rw [permutation_sum repr i (fun j => (1-fee i j)*f j)]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_assoc,mul_sub,mul_one,eq,sub_sub_cancel]

lemma Deficient.permutation (h : Deficient D c) (cp : 0 < c) : ∃ p, PermLaw D c p := by
  obtain ⟨p,nn,total,dom⟩ := h.trim
  let m := ∑ σ, p σ
  have mp : 0 < m := cp.trans_le total
  refine ⟨fun σ => p σ/m,fun σ => div_nonneg (nn σ) mp.le,?_,?_⟩
  · rw [← Finset.sum_div,div_self mp.ne']
  intro i f fp
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  have sn : 0 ≤ ∑ σ, p σ*f (σ i) := sum_nonneg fun σ _ => mul_nonneg (nn _) (fp _)
  refine (mul_le_mul_of_nonneg_right total (div_nonneg sn mp.le)).trans ?_
  rw [mul_div_cancel₀ _ mp.ne']
  exact dom i f fp

end PachSelection.Refine
