module

public import PachClusterRows

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Cluster
open Finset MeasureTheory Orthant ProbabilityTheory
variable {m : ℕ}

def test (x : ℝ) := if 0 < x then (1:ℝ) else 0

def middle (d : ℝ) (x : Fin (m+2) → ℝ) := ∏ i : Fin m, test (x (Fin.succ 0)+d*x i.succ.succ)

lemma full (d t : ℝ) (x : Fin (m+2) → ℝ) :
    mask univ (rows m d t) x = test (t*x 0+(1-t)*x (Fin.succ 0)) *
      (test (-t*x 0+(1-t)*x (Fin.succ 0)) * middle d x) := by
  simp only [mask,Fin.prod_univ_succ,first_eval,second_eval,middle_eval,middle,test]

lemma erase_first (d t : ℝ) (x : Fin (m+2) → ℝ) :
    mask (univ.erase 0) (rows m d t) x = test (-t*x 0+(1-t)*x (Fin.succ 0)) * middle d x := by
  simp only [mask_erase,Fin.prod_univ_succ,second_eval,middle_eval,middle,test]
  simp

lemma erase_second (d t : ℝ) (x : Fin (m+2) → ℝ) :
    mask (univ.erase (Fin.succ 0)) (rows m d t) x =
      test (t*x 0+(1-t)*x (Fin.succ 0)) * middle d x := by
  have sep : (0 : Fin (m+2)) ≠ Fin.succ 0 := by
    intro e
    have := congrArg Fin.val e
    simp at this
  rw [mask_erase, Fin.prod_univ_succ, Fin.prod_univ_succ,
    ite_eq_right sep, ite_eq_left rfl, one_mul, first_eval]
  refine congrArg (fun a => test (t*x 0+(1-t)*x (Fin.succ 0)) * a) ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have skip : i.succ.succ ≠ Fin.succ 0 := by
    intro e
    have := congrArg Fin.val e
    simp at this
  rw [ite_eq_right skip, middle_eval, test]

lemma reflected (m : ℕ) (d t : ℝ) :
    deletion (rows m d t) 0 = deletion (rows m d t) (Fin.succ 0) := by
  let f (z : ℝ) := ∫ y, mask (univ.erase (Fin.succ 0)) (rows m d t) (Fin.cons z y) ∂iid (Fin (m+1))
  have hi := mask_integrable (univ.erase (Fin.succ 0)) (rows m d t)
  have hg : standard.map (fun x : ℝ => -x) = standard := by simp [standard,gaussianReal_map_neg]
  have hf : Measurable f := by
    have : IsProbabilityMeasure (iid (Fin (m+1))) := by unfold iid; infer_instance
    have hm : Measurable (fun p : ℝ × (Fin (m+1) → ℝ) => (Fin.cons p.1 p.2 : Fin (m+2) → ℝ)) := by
      apply Measurable.of_eval
      intro i
      cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ] <;> fun_prop
    exact ((mask_measurable (univ.erase (Fin.succ 0)) (rows m d t)).comp hm).stronglyMeasurable.integral_prod_right'.measurable
  unfold deletion chance
  rw [integrate_first (mask_integrable _ _),integrate_first hi]
  change _ = ∫ z, f z ∂standard
  calc
    _ = ∫ z, f (-z) ∂standard := by
      apply integral_congr_ae
      filter_upwards with z
      unfold f
      apply integral_congr_ae
      filter_upwards with y
      simp only [erase_first,erase_second,middle,Fin.cons_zero,Fin.cons_succ,neg_mul,mul_neg]
    _ = _ := by
      rw [← integral_map (by fun_prop : AEMeasurable (fun x : ℝ => -x) standard)
        hf.aestronglyMeasurable,hg]

lemma opposed (m : ℕ) (d : ℝ) : chance univ (rows m d 1) = 0 := by
  have he (x : Fin (m+2) → ℝ) : mask univ (rows m d 1) x = 0 := by
    rw [full]
    simp only [test,sub_self,zero_mul,add_zero,one_mul,neg_mul]
    split_ifs <;> linarith
  simp [chance,he]

lemma initial (m : ℕ) : chance univ (rows m 0 0) = 1/2 := by
  let g (i : Fin (m+2)) (z : ℝ) := if i = Fin.succ 0 then test z else 1
  have he (x : Fin (m+2) → ℝ) : mask univ (rows m 0 0) x = ∏ i, g i (x i) := by
    unfold g
    rw [full,Fintype.prod_ite_eq' _ (fun i => test (x i))]
    by_cases h : 0 < x 1 <;> simp [middle,test,h]
  have ht : (∫ z, test z ∂standard) = 1/2 := by
    simpa [test,factor,success_zero] using conditional_success 0 1 0 zero_lt_one
  have hi (i : Fin (m+2)) : (∫ z, g i z ∂standard) = if i = Fin.succ 0 then 1/2 else (1:ℝ) := by
    by_cases h : i = Fin.succ 0
    · simp only [g,ite_eq_left h,ht]
    · simp only [g,ite_eq_right h]
      simp
  simp only [chance,he,iid,integral_fintype_prod_eq_prod g,hi]
  exact Fintype.prod_ite_eq' _ (fun _ => (1/2 : ℝ))

end PachSelection.Spherical.Cluster
