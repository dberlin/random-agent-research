module

public import ExteriorConeDivide
public import ExteriorConeWeight
public import ExteriorRemaining

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set ConeTransfer

variable {s : Strip} {n : ℕ} {K t T x : ℝ}

/-- Keep the choice of the endpoint of the beta interval inside the
minimum. Its argument changes sign even in a single parameter box. -/
def middleWeight (s : Strip) (n : ℕ) (K x : ℝ) :=
  let d := √K*((K-1)/(1-1/(n:ℝ))-K*x*angularN n x)
  let m := angularM n x
  m+s.b.ap*max 0 (L s n K*angularG₀ n x - 1.01*m +
    min (s.b.beta*d) ((rightRow s).betaMax*d))

theorem middleWeight_le (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (h : Bounds s n K)
    (hx : x ∈ SignedTangent.band n) :
    middleWeight s n K x ≤ angularM n x*(1+s.b.ap*rayExcess n K (centerPrice s n K) t x) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hm := mass_pos_ray hn hx
  have h0 : (0:ℝ) ∈ SignedTangent.band n := by
    have := sqrt_pos.mpr (show 0 < (n:ℝ) by linarith)
    exact ⟨by linarith,this⟩
  have hp := mass_pos_ray hn h0
  have hl : 0 < L s n K := lt_of_lt_of_le (by cases s <;> norm_num [tailL]) (scale_lower hs)
  have hc : 0 < centerPrice s n K := div_pos hl (by positivity)
  have hc' : centerPrice s n K*(2*angularM n 0) = L s n K := div_mul_cancel₀ _ (by positivity)
  have hf := Diagonal.tangent_exact (c := centerPrice s n K) hn hx
  rw [hc'] at hf
  obtain ⟨hf₀,hβ⟩ := root_interval hs ht ht₀ he h (FieldCost.verified s _ _)
  have hD : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith : 0 < (n:ℝ))).mpr (by linarith))
  have hz : SignedTangent.H n x*angularM n x = 1/(1-1/(n:ℝ)) := by
    rw [eq_div_iff hD.ne']
    linarith only [angular_h_mass hn hx]
  let d := √K*((K-1)/(1-1/(n:ℝ))-K*x*angularN n x)
  have hd : angularM n x*(K*(√K*SignedTangent.L n x)-√K*SignedTangent.H n x) = d := by
    rw [excess_formula hn hx]
    unfold d
    field_simp at hz ⊢
    linear_combination (K-1)*√K*hz
  have hb : min (s.b.beta*d) ((rightRow s).betaMax*d) ≤ tangentBeta n K (centerPrice s n K) t*d := by
    rcases le_total 0 d with hd₀|hd₀
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hβ.1 hd₀)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hβ.2 hd₀)
  have ha : 0 ≤ s.b.ap := by cases s <;> norm_num [Strip.b]
  rw [mul_add,mul_one,mul_left_comm (angularM n x) s.b.ap]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (max_le ?_ ?_) ha) _
  · exact mul_nonneg hm.le (rayExcess_nonneg hn (by linarith [hs.2.1]) ht he hc hx)
  · unfold rayExcess
    linarith only [hf,mul_le_mul_of_nonneg_left hf₀.2 hm.le,hb,
      congrArg (fun z => tangentBeta n K (centerPrice s n K) t*z) hd]

/-- Only off-axis tests are evaluated. At coincidence both exact factors
are multiplied by the transverse displacement, which is zero. -/
def MiddleCheck (hs : s.Covers n K) (t T x : ℝ) : Prop :=
  let a := axis n K T
  let D := Divide.first n a x
  let D₂ := Divide.second n a x
  let A := Divide.basePrice hs t T (diffAt a (diffAt a (angularG₀ n)) x) D₂ -
    √K * Divide.linearPrice hs t T D
  let J := Divide.baseAux hs t T D + s.b.theta * √K * Divide.column hs t T (Diagonal.moment n x)
  let W := middleWeight s n K x
  0 ≤ A ∧ 0 ≤ W ∧ (√K*angularN n x)^2 ≤ s.b.av*A*W ∧ J^2 ≤ s.b.aj*A*W

theorem middle (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (h : Bounds s n K)
    (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (left s) (rightCut s))
    (hc : x ≠ axis n K T → MiddleCheck hs t T x) :
    ∃ A W B, Middle hs t T x A W B := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hb : x ∈ SignedTangent.band n := by
    have hs' : |x| ≤ 4 := abs_le.mpr ⟨le_trans (by cases s <;> norm_num [left]) hx.1,
      hx.2.trans (by cases s <;> norm_num [rightCut])⟩
    exact abs_lt.mp (hs'.trans_lt ((Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 4)).mpr
      (by linarith [hs.1])))
  by_cases hne : x = axis n K T
  · subst x
    obtain ⟨hp,_,hj⟩ := diagonal hs hT t
    have hprice : angularM n (axis n K T) *
        (actual hs t).cost n K (centerPrice s n K) T (axis n K T) =
        price hs t T (axis n K T) := price_exact hs t T hb
    have haux : angularM n (axis n K T) * (actual hs t).aux s n K T (axis n K T) =
        aux hs t T (axis n K T) := corrected_aux_exact hs hb
    have hz : price hs t T (axis n K T) = 0 := hprice.symm.trans (by rw [hp,mul_zero])
    have hj' := haux.symm.trans (show _ = (0:ℝ) by rw [hj,mul_zero])
    have hm := mass_pos_ray hn hb
    have hk := zero_lt_one.trans hs.2.1
    have hv : 0 < s.b.av := by cases s <;> norm_num [Strip.b]
    have hJ : 0 ≤ s.b.aj := by cases s <;> norm_num [Strip.b]
    have hw : angularM n (axis n K T) ≤ angularM n (axis n K T)*
        (1+s.b.ap*rayExcess n K (centerPrice s n K) t (axis n K T)) := by
      have ha : 0 ≤ s.b.ap := by cases s <;> norm_num [Strip.b]
      have h₀ : (0:ℝ) ∈ SignedTangent.band n := by
        have := sqrt_pos.mpr (show 0 < (n:ℝ) by linarith)
        exact ⟨by linarith,this⟩
      have hf := mass_pos_ray hn h₀
      have hL : 0 < L s n K := lt_of_lt_of_le (by cases s <;> norm_num [tailL]) (scale_lower hs)
      have hc' : 0 < centerPrice s n K := div_pos hL (by positivity)
      exact le_mul_of_one_le_right hm.le (le_add_of_nonneg_right
        (mul_nonneg ha (rayExcess_nonneg hn hk ht he hc' hb)))
    refine ⟨(√K*angularN n (axis n K T))^2/(s.b.av*angularM n (axis n K T)),_,0,
      ?_,hw,?_,by positivity,hm.le,?_,?_⟩
    · simp [hz]
    · simp [hj']
    · exact le_of_eq (by field_simp)
    · rw [zero_pow (by decide : 2 ≠ 0)]; positivity
  · obtain ⟨ha,hw,hv,hj⟩ := hc hne
    obtain ⟨hA,hB⟩ := factors_moments hs hT hb hne t
    exact ⟨_,_,_,middle_of_divided hs hT hb hA.ge (congrArg (fun y => y^2) hB).le
      (middleWeight_le hs ht ht₀ he h hb) ha hw hv hj⟩

end SphericalCovering.AngularLoss.Exterior.C16.Cone
