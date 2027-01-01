module

public import FaceClippedBaseline

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights.Clipped
open Finset
variable {n q : ℕ} {F : FacetWeights n} (C : Clipped F q)
local notation "ι" => Fin (n+2)

def form (F : FacetWeights n) (v w : ι → ℝ) := ∑ i, ∑ j, v i*F.signedEntry i j*w j

def step (z : ι → ℝ) (i : ι) := if i ∈ C.light then z i-C.a i else 0

def delta (z : ι → ℝ) := ∑ i ∈ C.light, C.a i*(z i-C.a i)

def variation (z : ι → ℝ) := 2*C.delta z+form F (C.step z) (C.step z)

def score (z : ι → ℝ) := C.variation z+C.delta z

def saving (z : ι → ℝ) := form F (C.a+C.step z) (C.a+C.step z)-∑ i ∈ C.heavy, (C.a i^2-1)

lemma eigen_form (v : ι → ℝ) : form F v C.a = ∑ i, v i*C.a i := by
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,← mul_sum,C.eigen]

lemma form_symm (F : FacetWeights n) (v w : ι → ℝ) : form F v w = form F w v := by
  unfold form
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [F.signed_symm]; ring

lemma form_add (F : FacetWeights n) (v w : ι → ℝ) :
    form F (v+w) (v+w) = form F v v+2*form F w v+form F w w := by
  have h := form_symm F v w
  unfold form at h ⊢
  simp only [Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  linarith only [h]

lemma step_form (z : ι → ℝ) : form F (C.step z) C.a = C.delta z := by
  rw [C.eigen_form,← C.split_sum]
  have he : ∑ i ∈ C.heavy, C.step z i*C.a i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [step,light,hi]
  rw [he,zero_add,delta]
  exact sum_congr rfl fun i hi => by rw [step,ite_eq_left hi,mul_comm]

theorem saving_identity (z : ι → ℝ) : C.saving z = C.base+C.variation z := by
  rw [saving,form_add,C.step_form,C.eigen_form,← C.split_sum,base,variation]
  simp only [← sq,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  ring

lemma variation_start : C.variation C.a = 0 := by simp [variation,delta,form,step]

lemma half_score (z : ι → ℝ) :
    C.score (fun i => (z i+C.a i)/2) = C.score z/4+3*C.delta z/4 := by
  let y := fun i => (z i+C.a i)/2
  have hs (i : ι) : C.step y i = C.step z i/2 := by
    unfold y step; split <;> ring
  have hd : C.delta y = C.delta z/2 := by
    rw [delta,delta,Finset.sum_div]
    exact sum_congr rfl fun i _ => by unfold y; ring
  have he : form F (C.step y) (C.step y) = form F (C.step z) (C.step z)/4 := by
    rw [form,form,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    exact sum_congr rfl fun j _ => by rw [hs,hs]; ring
  change C.score y = _
  rw [score,score,variation,variation,hd,he]; ring

end PachSelection.FacetWeights.Clipped
