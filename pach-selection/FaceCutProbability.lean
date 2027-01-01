module

public import FaceCutFrame

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Finset Spherical Orthant Matrix MeasureTheory Real

lemma chance_on {ι κ τ : Type} [DecidableEq ι] [Fintype κ] [Fintype τ] (I : Finset ι)
    {u : ι → κ → ℝ} {v : ι → τ → ℝ}
    (h : ∀ i ∈ I, ∀ j ∈ I, u i ⬝ᵥ u j = v i ⬝ᵥ v j) : chance I u = chance I v := by
  have restrict {α : Type} [Fintype α] (w : ι → α → ℝ) :
      chance I w = chance I (fun i => if i ∈ I then w i else 0) := by
    unfold chance
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      prod_congr rfl fun i hi => by simp only [ite_eq_left hi])
  rw [restrict u,restrict v]
  apply chance_congr
  funext i j
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · simp only [Spherical.gram,ite_eq_left hi,ite_eq_left hj,h i hi j hj]
  all_goals simp [Spherical.gram,hi,hj]

variable {n : ℕ} {T : FacetSimplex n}
local notation "ι" => Fin (n+2)
variable {I : Finset (Fin (n+2))} (F : T.CutFrame I)

lemma angle_of_rows {κ : Type} [Fintype κ] {v : ι → κ → ℝ}
    (hc : I.card < n+2) (h : ∀ i ∈ I, ∀ j ∈ I, v i ⬝ᵥ v j = T.u i ⬝ᵥ T.u j) :
    T.weights.angle I = chance I v := by
  have he : Spherical.gram T.u = T.weights.covariance := funext fun i => funext fun j => (T.gram i j).symm
  exact (chance_eq I (T.gram_positive I hc) he).symm.trans (chance_on I h).symm

lemma CutFrame.outside (hI : I.card = 3) (hn : 4 < n+2) (z : ThreeVec)
    (hz : ∀ i ∈ I, 0 < F.rows i ⬝ᵥ z) :
    ∃ j ∉ I, ∃ v : ThreeVec, v ⬝ᵥ z < 0 ∧ v ⬝ᵥ v < 1 ∧
      ∀ i ∈ I, F.rows i ⬝ᵥ v = T.u i ⬝ᵥ T.u j := by
  obtain ⟨a,ha⟩ := F.span z
  have hp (i : ι) (hi : i ∈ I) : 0 < T.u i ⬝ᵥ T.cutLift I a := by
    rw [F.pairing ha i hi]; exact hz i hi
  obtain ⟨j,hj,h⟩ := T.outside_centroid (card_pos.mp (by omega)) hp
  obtain ⟨v,hv⟩ := F.solve (fun i => T.u i ⬝ᵥ T.u j)
  refine ⟨j,hj,v,?_,F.residual hI hn hj hv,hv⟩
  have he : v ⬝ᵥ z = T.u j ⬝ᵥ T.cutLift I a := by
    rw [← ha,cutLift,dotProduct_sum,dotProduct_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [dotProduct_smul,dotProduct_smul,dotProduct_comm v,hv i hi,dotProduct_comm (T.u i)]
  exact he.trans_lt h

def independentCut (I : Finset ι) (r : ι → ThreeVec) (v : ThreeVec) (d : ℝ) :=
  ∫ t, ∫ x, (if 0 < d*t+v ⬝ᵥ x then (1:ℝ) else 0)*mask I r x ∂iid (Fin 3) ∂standard

lemma cons_dot (d e : ℝ) (v w : ThreeVec) :
    (Fin.cons d v : Fin 4 → ℝ) ⬝ᵥ Fin.cons e w = d*e+v ⬝ᵥ w := by
  simp only [dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

lemma CutFrame.angle_insert (hI : I.card = 3) (hn : 4 < n+2) {j : ι} (hj : j ∉ I)
    {v : ThreeVec} (hv : ∀ i ∈ I, F.rows i ⬝ᵥ v = T.u i ⬝ᵥ T.u j) :
    T.weights.angle (insert j I) = independentCut I F.rows v (√(1-v ⬝ᵥ v)) := by
  let d := √(1-v ⬝ᵥ v)
  let r (i : ι) : Fin 4 → ℝ := if i = j then Fin.cons d v else Fin.cons 0 (F.rows i)
  have hj' : r j = Fin.cons d v := ite_eq_left rfl
  have hr (i : ι) (hi : i ∈ I) : r i = Fin.cons 0 (F.rows i) :=
    ite_eq_right (show i ≠ j from fun he => hj (he ▸ hi))
  have he (i : ι) (hi : i ∈ insert j I) (k : ι) (hk : k ∈ insert j I) :
      r i ⬝ᵥ r k = T.u i ⬝ᵥ T.u k := by
    rcases mem_insert.mp hi with hij|hi' <;> rcases mem_insert.mp hk with hkj|hk'
    · subst i; subst k
      rw [hj',cons_dot,T.unit,← sq,show d^2 = _ from Real.sq_sqrt (sub_nonneg.mpr (F.residual hI hn hj hv).le)]
      ring
    · subst i
      rw [hj',hr k hk',cons_dot,mul_zero,zero_add,dotProduct_comm v,hv k hk',dotProduct_comm (T.u k)]
    · subst k
      rw [hj',hr i hi',cons_dot,zero_mul,zero_add,hv i hi']
    rw [hr i hi',hr k hk',cons_dot,zero_mul,zero_add,F.gram i hi' k hk']
  rw [angle_of_rows (by rw [card_insert_of_notMem hj,hI]; exact hn) he,chance,
    integrate_first (mask_integrable (insert j I) r)]
  unfold independentCut
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change mask (insert j I) r (Fin.cons t x) = (if 0 < d*t+v ⬝ᵥ x then 1 else 0)*mask I F.rows x
  rw [mask,prod_insert hj,hj',cons_dot]
  congr 1
  exact prod_congr rfl fun i hi => by rw [hr i hi,cons_dot,zero_mul,zero_add]

end PachSelection.FacetSimplex
