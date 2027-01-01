module

public import FaceSignedBlocks
public import FaceSignSelection

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant
variable {n q : ℕ} {m : ℝ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma small_area_bounds (hw : ∀ i, F.w i ≤ m) (hq : 4 ≤ q) (he : (q:ℝ)*m ≤ 0.001) :
    0 < m ∧ s n ≤ 1.1*m ∧ ∀ i, |F.y i| ≤ 1.2*m := by
  have hm := (F.pos 0).trans_le (hw 0)
  have hu : (1:ℝ) ≤ ((n:ℝ)+2)*m := by
    have h := sum_le_sum (s := univ) (fun i _ => hw i)
    rw [F.mass,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
    push_cast at h; exact h
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hs : s n ≤ 1.1*m := by
    rw [s,div_le_iff₀ (by positivity)]
    linarith only [hu,he,mul_le_mul_of_nonneg_right hq' hm.le]
  have h₀ : 0 ≤ s n := by unfold s; positivity
  have hs' : 1+s n ≤ 1.2 := by
    linarith only [hs,he,mul_le_mul_of_nonneg_right hq' hm.le]
  refine ⟨hm,hs,fun i => ?_⟩
  have h₁ : 1/((n:ℝ)+2) ≤ m := by rw [div_le_iff₀ (by positivity),mul_comm]; exact hu
  have h₂ : 0 ≤ 1/((n:ℝ)+2) := by positivity
  have ha : |F.w i - 1/((n:ℝ)+2)| ≤ m := abs_le.mpr
    ⟨by linarith only [F.pos i,h₁],by linarith only [hw i,h₂]⟩
  rw [y,abs_mul,abs_of_nonneg (by linarith only [h₀] : 0 ≤ 1+s n)]
  exact mul_le_mul hs' ha (abs_nonneg _) (by norm_num)

lemma centered_entry_bound (hw : ∀ i, F.w i ≤ m) (hq : 4 ≤ q) (he : (q:ℝ)*m ≤ 0.001)
    (i j : ι) : |F.centeredEdge (1+5*(q*m)) i j-F.signedEntry i j| ≤ 3.6*m := by
  obtain ⟨hm,hs,hy⟩ := F.small_area_bounds hw hq he
  by_cases hij : i = j
  · simp only [centeredEdge,signedEntry,hij,ite_true,sub_self,abs_zero]; positivity
  rw [centeredEdge,signedEntry,ite_eq_right hij,ite_eq_right hij,H,ite_eq_right hij,
    show F.x i j-s n-(1+5*(q*m))*(F.y i+F.y j)-F.x i j =
      -(s n+(1+5*(q*m))*(F.y i+F.y j)) by ring,abs_neg]
  have hg : 0 ≤ s n := by unfold s; positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+5*(q*m))]
  have hk := (abs_add_le (F.y i) (F.y j)).trans (add_le_add (hy i) (hy j))
  linarith only [hs,mul_le_mul (show 1+5*(q*m) ≤ 1.005 by linarith only [he]) hk
    (abs_nonneg _) (by norm_num),hm]

lemma centered_rayleigh (hw : ∀ i, F.w i ≤ m) (hq : 4 ≤ q) (he : (q:ℝ)*m ≤ 0.001)
    {I : Finset ι} (hi : I.card = q) (v : ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, v i * F.signedEntry i j * v j) - 0.0036*(∑ i ∈ I, v i ^ 2) ≤
      ∑ i ∈ I, ∑ j ∈ I, v i * F.centeredEdge (1+5*(q*m)) i j * v j := by
  have hm := (F.pos 0).trans_le (hw 0)
  let d (i j : ι) := F.centeredEdge (1+5*(q*m)) i j - F.signedEntry i j
  have h (i j : ι) : v i*F.signedEntry i j*v j - 1.8*m*(v i^2+v j^2) ≤
      v i*F.centeredEdge (1+5*(q*m)) i j*v j := by
    have hh : |d i j| ≤ 3.6*m := F.centered_entry_bound hw hq he i j
    have hk : -(v i*v j*d i j) ≤ |v i*v j| * (3.6*m) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    have h₁ : |v i*v j| ≤ (v i^2+v j^2)/2 := by
      rw [abs_le]; constructor <;> linarith only [sq_nonneg (v i+v j),sq_nonneg (v i-v j)]
    unfold d at hk
    linarith only [hk,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 3.6*m)]
  have hsum := sum_le_sum (s := I) fun i _ => sum_le_sum (s := I) fun j _ => h i j
  refine le_trans ?_ hsum
  simp only [sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,hi]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ ∑ i ∈ I, v i ^ 2 by positivity)]

def signCov (b : ℝ) (i j : ι) := (if i = j then (1:ℝ) else 0) + 200*F.centeredEdge b i j

lemma sign_cov_pos (hw : ∀ i, F.w i ≤ m) (hq : 4 ≤ q) (he : (q:ℝ)*m ≤ 0.001)
    {I : Finset ι} (hi : I.card = q)
    (hl : ∀ v : ι → ℝ, -0.0012*(∑ i ∈ I, v i^2) ≤ ∑ i ∈ I, ∑ j ∈ I, v i*F.signedEntry i j*v j) :
    Positive I (F.signCov (1+5*(q*m))) := by
  constructor
  · intro i _ j _
    simp only [signCov,centeredEdge,eq_comm (a := i) (b := j),F.H_symm i j,add_comm (F.y i) (F.y j)]
  · intro v hv
    obtain ⟨i,hiv,hv⟩ := hv
    have hpos : 0 < ∑ i ∈ I, v i ^ 2 := sum_pos' (fun _ _ => sq_nonneg _) ⟨i,hiv,sq_pos_of_ne_zero hv⟩
    have heq (b : ℝ) : (∑ i ∈ I, ∑ j ∈ I, v i*F.signCov b i j*v j) =
        (∑ i ∈ I, v i ^ 2) + 200*(∑ i ∈ I, ∑ j ∈ I, v i*F.centeredEdge b i j*v j) := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i hi' => ?_
      have hd : (∑ j ∈ I, if i = j then v i^2 else 0) = v i^2 := by simp [hi']
      rw [mul_sum,← hd,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold signCov; split_ifs with h
      · subst j; ring
      · ring
    rw [heq]
    linarith only [F.centered_rayleigh hw hq he hi v,hl v,hpos]

end PachSelection.FacetWeights
