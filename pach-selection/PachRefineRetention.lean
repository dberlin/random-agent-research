module

public import PachRefineData
public import PachRetained

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Finset Real WithLp Metric
open scoped Pointwise
variable {d : ℕ} {K : Fin d → Set (EuclideanSpace ℝ (Fin d))} {x : ℝ}

lemma pick_row (A : Mat d) (i : Fin d) (a : ℝ)
    (hi : toLp 2 (A i) ∈ K i + closedBall 0 (exp (-x))) :
    (∃ y ∈ K i, |A.det| ≤ (1 + exp (-a*x)) * |(A.updateRow i y.ofLp).det|) ∨
    (∃ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ 1 ∧
      |A.det| ≤ (1 + exp (-a*x)) * exp ((a-1)*x) * |(A.updateRow i z.ofLp).det|) := by
  obtain ⟨y,hy,w,hw,sum⟩ := hi
  rw [mem_closedBall,dist_zero_right] at hw
  let z := exp x • w
  have hz : ‖z‖ ≤ 1 := by
    rw [show z = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans (by rw [← exp_add,add_neg_cancel,exp_zero])
  have he : y.ofLp + exp (-x) • z.ofLp = A i := by
    have hz' : exp (-x) • z = w := by
      rw [show z = _ from rfl,← mul_smul,← exp_add,neg_add_cancel,exp_zero,one_smul]
    rw [← hz'] at sum
    exact congrArg ofLp sum
  have det : A.det = (A.updateRow i y.ofLp).det + exp (-x) * (A.updateRow i z.ofLp).det := by
    rw [← det_updateRow_smul,← det_updateRow_add,he,updateRow_eq_self]
  have h := (congrArg abs det).trans_le (abs_add_le _ _)
  rw [abs_mul,abs_of_pos (exp_pos _),show exp (-x) = exp (-a*x)*exp ((a-1)*x) by
    rw [← exp_add]; congr 1; ring] at h
  rcases le_total (exp ((a-1)*x)*|(A.updateRow i z.ofLp).det|) |(A.updateRow i y.ofLp).det| with lo|hi
  · exact Or.inl ⟨y,hy,by linarith only [h,mul_le_mul_of_nonneg_left lo (exp_pos (-a*x)).le]⟩
  exact Or.inr ⟨z,hz,by linarith only [h,hi]⟩

lemma pick_minor (X : Mat d) (a : ℝ)
    (hX : ∀ i, toLp 2 (X i) ∈ K i + closedBall 0 (exp (-x))) (S : Finset (Fin d)) :
    ∃ (I : Finset (Fin d)) (A : Mat d), I ⊆ S ∧
      (∀ i ∈ I, toLp 2 (A i) ∈ K i) ∧ (∀ i ∈ S \ I, ‖toLp 2 (A i)‖ ≤ 1) ∧
      (∀ i ∉ S, A i = X i) ∧ |X.det| ≤
        (1 + exp (-a*x)) ^ S.card * exp ((a-1)*x) ^ (S.card - I.card) * |A.det| := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,X,by simp⟩
  | @insert i S fresh ih =>
    obtain ⟨I,A,hi,hk,hu,he,hdet⟩ := ih
    have hi' : i ∉ I := fun h => fresh (hi h)
    have hrow := hX i
    rw [← he i fresh] at hrow
    rcases pick_row A i a hrow with ⟨y,hy,h⟩ | ⟨z,hz,h⟩
    · refine ⟨insert i I,A.updateRow i y.ofLp,insert_subset_insert i hi,?_,?_,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · rwa [updateRow_self,toLp_ofLp]
        rw [updateRow_ne (show j ≠ i from fun e => hi' (e ▸ hj))]
        exact hk j hj
      · intro j hj
        obtain ⟨hj,hnot⟩ := mem_sdiff.mp hj
        have hne : j ≠ i := fun e => hnot (mem_insert.mpr (Or.inl e))
        rw [updateRow_ne hne]
        exact hu j (mem_sdiff.mpr ⟨(mem_insert.mp hj).resolve_left hne,fun h => hnot (mem_insert_of_mem h)⟩)
      · intro j hj
        rw [mem_insert,not_or] at hj
        exact (updateRow_ne hj.1).trans (he j hj.2)
      rw [card_insert_of_notMem fresh,card_insert_of_notMem hi',Nat.add_sub_add_right,pow_succ]
      exact hdet.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by ring)))
    refine ⟨I,A.updateRow i z.ofLp,hi.trans (subset_insert _ _),?_,?_,?_,?_⟩
    · intro j hj
      rw [updateRow_ne (show j ≠ i from fun e => hi' (e ▸ hj))]
      exact hk j hj
    · intro j hj
      obtain ⟨hj,hnot⟩ := mem_sdiff.mp hj
      rcases mem_insert.mp hj with rfl | hj
      · rwa [updateRow_self,toLp_ofLp]
      rw [updateRow_ne (show j ≠ i from fun e => fresh (e ▸ hj))]
      exact hu j (mem_sdiff.mpr ⟨hj,hnot⟩)
    · intro j hj
      rw [mem_insert,not_or] at hj
      exact (updateRow_ne hj.1).trans (he j hj.2)
    have hcard := card_le_card hi
    rw [card_insert_of_notMem fresh,show S.card+1-I.card = S.card-I.card+1 by omega,pow_succ,pow_succ]
    exact hdet.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by ring)))

end PachSelection.Refine
