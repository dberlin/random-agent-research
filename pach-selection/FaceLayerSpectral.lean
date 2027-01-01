module

public import FaceLayerRows

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Layer
open Real Finset
variable {ι : Type} {X : ι → ι → ℝ} {C : ℝ}

lemma layer_merge {a b c t e E H G : ℝ} {m : ℕ} (he : 0 ≤ e) (hE : e+(c+t)^2 = E)
    (ht : 0 ≤ t) (h : a ≤ b+2*t*H) (hr : H ≤ √C*√G*√((m:ℝ)+1))
    (hb : b ≤ 2*√C*√G*(√e*√(budget m)-(c+t)*√(m:ℝ))) :
    a ≤ 2*√C*√G*(√E*√(budget (m+1))-c*√((m:ℝ)+1)) := by
  have hu := budget_merge (x := c+t) m he
  rw [hE] at hu
  linarith only [h,hb,mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*t by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*√C*√G by positivity)]

/-- The global energy `G` is fixed through all levels.  The offset `c`
keeps the original coordinate values in the residual energy on every level. -/
lemma peeled {G : ℝ} (hs : ∀ i j, X i j = X j i) (hp : ∀ i j, 0 ≤ X i j) (hc : 0 ≤ C)
    (I : Finset ι) (hr : ∀ J ⊆ I, energy J (row X J) ≤ C*J.card)
    (v : ι → ℝ) (hv : ∀ i ∈ I, 0 ≤ v i) (c : ℝ) (h₀ : 0 ≤ c)
    (hg : energy I (fun i => v i+c) ≤ G) :
    form X I v ≤ 2*√C*√G*(√(energy I (fun i => v i+c))*√(budget I.card)-c*√(I.card:ℝ)) := by
  classical
  induction I using Finset.strongInductionOn generalizing v c with
  | _ I ih =>
    rcases eq_empty_or_nonempty I with he|he
    · simp [he,form,energy]
    obtain ⟨k,hk,hmin⟩ := exists_min_image I v he
    let J := I.erase k
    let u := fun i => v i-v k
    let w := fun i => v i+c
    have hJ : J ⊆ I := erase_subset k I
    have hj : J ⊂ I := erase_ssubset hk
    have hcard : I.card = J.card+1 := (card_erase_add_one hk).symm
    have he' : energy J w+(c+v k)^2 = energy I w := by
      rw [add_comm c,energy,energy]
      exact sum_erase_add _ _ hk
    have hj' : energy J w ≤ G := (le_add_of_nonneg_right (sq_nonneg _)).trans (he'.le.trans hg)
    have hu : ∀ i ∈ J, 0 ≤ u i := fun i hi => sub_nonneg.mpr (hmin _ (hJ hi))
    have hw : (fun i => u i+(c+v k)) = w := funext fun i => by unfold u w; ring
    have hb := ih J hj (fun K hK => hr K (hK.trans hJ)) u hu (c+v k)
      (add_nonneg h₀ (hv k hk)) (by rw [hw]; exact hj')
    rw [hw] at hb
    have h := layer_cost (I := I) hs hp v (v k)
    rw [← erase_form X I u (k := k) (sub_self _)] at h
    have ht := rows_upper hc (hr I (Subset.refl _)) hv (w := w) (fun _ _ => le_add_of_nonneg_right h₀)
    have hh := ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    rw [hcard,Nat.cast_add,Nat.cast_one] at hh ⊢
    exact layer_merge (energy_nonneg J w) he' (hv k hk) h hh hb

lemma positive_form (hs : ∀ i j, X i j = X j i) (hp : ∀ i j, 0 ≤ X i j) (hc : 0 ≤ C)
    (I : Finset ι) (hr : ∀ J ⊆ I, energy J (row X J) ≤ C*J.card)
    (v : ι → ℝ) (hv : ∀ i ∈ I, 0 ≤ v i) :
    form X I v ≤ 2*√C*√(budget I.card)*energy I v := by
  have hh := peeled (G := energy I v) hs hp hc I hr v hv 0 le_rfl (by simp)
  simp only [add_zero,zero_mul,sub_zero] at hh
  exact hh.trans_eq (by
    calc
      _ = 2*√C*√(budget I.card)*(√(energy I v))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (energy_nonneg _ _)])

theorem spectral (hs : ∀ i j, X i j = X j i) (hp : ∀ i j, 0 ≤ X i j) (hc : 0 ≤ C)
    (I : Finset ι) (hr : ∀ J ⊆ I, energy J (row X J) ≤ C*J.card)
    (v : ι → ℝ) :
    |form X I v| ≤ 2*√C*√(budget I.card)*energy I v := by
  have hh := positive_form hs hp hc I hr (fun i => |v i|) (fun _ _ => abs_nonneg _)
  simp only [energy,sq_abs] at hh
  refine le_trans ?_ hh
  unfold form
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (hp i j)]

end PachSelection.GramLift.Layer
