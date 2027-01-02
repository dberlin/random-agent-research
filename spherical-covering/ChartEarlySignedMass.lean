module

public import ChartEarlySignedAnchors
public import ChartMiddleRegularMass

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Raised
open ChartGaussian ChartGaussian.Moments ChartGaussian.Moments.Mass
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.JetBall
open ChartMiddle.Cost ChartMiddle.Regular ChartEarly.Sharp Real

variable {j m : ℕ}

def squared (j m : ℕ) (p : ℚ) := (2*p/(knot j).1)^m * ((knot j).1/((knot j).1+(knot j).2))

def root (q : ℚ) : ℚ := (Nat.sqrt (q.num.natAbs*2^160/q.den) : ℚ)/2^80

def weight (j m : ℕ) : Box :=
  ⟨root (squared j m piLo),root (squared j m piHi)+1/2^80⟩

def weights (j : ℕ) := [33,35,37,39,41].all fun m =>
  decide ((weight j m).lo^2 ≤ squared j m piLo ∧
    squared j m piHi ≤ (weight j m).hi^2 ∧ 0 ≤ (weight j m).hi)

set_option maxHeartbeats 4000000 in
private lemma weight_ok (hj : 1 ≤ j) (hu : j ≤ 19) : weights j = true := by
  interval_cases j <;> decide +kernel

def seed (j m : ℕ) : Box := product (ratSpan (mass j m)) (weight j m)

noncomputable section

def unitFactor (j m : ℕ) := (√((↑(knot j).1:ℝ)+(knot j).2)^m)⁻¹ / Mass.factor m (corr j)

private lemma corr_eq (j : ℕ) : (corr j:ℝ) = (knot j).2/((↑(knot j).1:ℝ)+(knot j).2) := by
  rw [corr,Rat.cast_div,Rat.cast_add]

private lemma complement (hj : 1 ≤ j) (hu : j ≤ 19) :
    0 < 1-(corr j:ℝ) ∧ 1-(corr j:ℝ) = (knot j).1/((↑(knot j).1:ℝ)+(knot j).2) := by
  have hm := Rat.cast_pos (K := ℝ) |>.mpr (knot_pos hj hu).1
  have ha := Rat.cast_pos (K := ℝ) |>.mpr (knot_pos hj hu).2
  have he : 1-(corr j:ℝ) = (knot j).1/((↑(knot j).1:ℝ)+(knot j).2) := by
    rw [corr_eq]; field_simp; ring
  exact ⟨he.symm ▸ (by positivity : (0:ℝ) < (knot j).1/((↑(knot j).1:ℝ)+(knot j).2)),he⟩

private lemma unit_pos (hj : 1 ≤ j) (hu : j ≤ 19) (m : ℕ) : 0 < unitFactor j m := by
  have hm := Rat.cast_pos (K := ℝ) |>.mpr (knot_pos hj hu).1
  have ha := Rat.cast_pos (K := ℝ) |>.mpr (knot_pos hj hu).2
  have hc := (complement hj hu).1
  unfold unitFactor Mass.factor; positivity

private lemma unit_sq (hj : 1 ≤ j) (hu : j ≤ 19) (m : ℕ) :
    unitFactor j m ^ 2 = (2*π/(↑(knot j).1:ℝ))^m * ((knot j).1/((↑(knot j).1:ℝ)+(knot j).2)) := by
  have hm := Rat.cast_pos (K := ℝ) |>.mpr (knot_pos hj hu).1
  have ha := Rat.cast_pos (K := ℝ) |>.mpr (knot_pos hj hu).2
  obtain ⟨hc,he⟩ := complement hj hu
  rw [unitFactor,Mass.factor,div_pow,inv_pow,div_pow,mul_pow,pow_right_comm _ m 2,
    pow_right_comm _ m 2,pow_right_comm _ m 2,sq_sqrt hc.le,sq_sqrt (by positivity),sq_sqrt (by positivity),he]
  simp only [div_pow]; field_simp

private lemma weight_at (hj : 1 ≤ j) (hu : j ≤ 19) (hm : Active 41 m) (hl : 33 ≤ m) :
    At (weight j m) (unitFactor j m) := by
  have h₀ := Rat.cast_pos (K := ℝ) |>.mpr (knot_pos hj hu).1
  have h₁ := Rat.cast_pos (K := ℝ) |>.mpr (knot_pos hj hu).2
  obtain ⟨hL,hU,hP⟩ := of_decide_eq_true (List.all_eq_true.mp (weight_ok hj hu) m
    (by simp; unfold Active at hm; omega))
  have hL' := Rat.cast_le (K := ℝ) |>.mpr hL
  have hU' := Rat.cast_le (K := ℝ) |>.mpr hU
  have hπ : 0 < (piLo:ℝ) := by norm_num [piLo]
  unfold squared at hL' hU'
  push_cast at hL' hU'
  refine ⟨le_of_sq_le_sq ?_ (unit_pos hj hu m).le,le_of_sq_le_sq ?_ (Rat.cast_nonneg.mpr hP)⟩
  · rw [unit_sq hj hu]
    exact hL'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pi_mem.1 (by norm_num)) h₀.le) _) (by positivity))
  · rw [unit_sq hj hu]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pi_mem.2 (by norm_num)) h₀.le) _) (by positivity)) hU'

def record (j : ℕ) (s : Starts) (m : ℕ) : Moments.Entry :=
  ⟨41,m,false,(knot j).1,(knot j).2,panel 365 104 (corr j) s,0,(seed j m).real⟩

private lemma span_le (x : JetBall) : x.span.lo ≤ x.span.hi := by
  have hx : x.Has ((x.mid:ℝ)/JetBall.scale) := by
    rw [JetBall.Has,mul_div_cancel₀ _ JetBall.pos.ne',sub_self,abs_zero]
    exact Nat.cast_nonneg _
  obtain ⟨hlo,hhi⟩ := has_iff.mp hx
  exact hlo.trans hhi

private lemma valid {s : Starts} (hj : 1 ≤ j) (hu : j ≤ 19) (hm : Active 41 m) (hl : 33 ≤ m)
    (hs : Chain 41 (panel 365 104 (corr j) s)) (he : s false m = mass j m) :
    (record j s m).Valid := by
  have h₀ := Rat.cast_pos (K := ℝ) |>.mpr (knot_pos hj hu).1
  have h₁ := Rat.cast_pos (K := ℝ) |>.mpr (knot_pos hj hu).2
  refine ⟨hs,hm,by norm_num [record],add_pos h₀ h₁,by simp [record,panel,corr_eq],?_⟩
  have hpos := unit_pos hj hu m
  have hle := span_le (mass j m)
  have hw := weight_at hj hu hm hl
  have hleft : At (ratSpan (mass j m)) (mass j m).span.lo := by rw [At,span_eq]; exact ⟨le_rfl,hle⟩
  have hright : At (ratSpan (mass j m)) (mass j m).span.hi := by rw [At,span_eq]; exact ⟨hle,le_rfl⟩
  dsimp only [record,Panel.MassCheck,Taylor.Fits]
  rw [eval_zero,he,show (panel 365 104 (corr j) s).c + (panel 365 104 (corr j) s).r*0 = (corr j:ℝ)
    by simp [panel]]
  change (seed j m).real.lo ≤ (mass j m).span.lower (unitFactor j m) + (mass j m).span.lower 0 ∧
    -((mass j m).span.lower (-(unitFactor j m)) + (mass j m).span.lower (-0)) ≤ (seed j m).real.hi
  simp only [TestData.Enclosure.lower,ite_eq_left hpos.le,ite_self,
    ite_eq_right (not_le.mpr (neg_neg_of_pos hpos)),neg_zero,mul_zero,add_zero,mul_neg,neg_neg]
  exact ⟨(hleft.product hw).1,(hright.product hw).2⟩

def Nodes (F : Base) := ∀ j, 1 ≤ j → j ≤ 19 → ∀ m, Active 41 m → 33 ≤ m →
  At (seed j m) (F (knot j).1 (knot j).2 m false)

/-- The 95 entries concern the actual, unnormalised physical knots. Only
ordinary chamber masses are required at the fixed positive knots. -/
theorem certified (h : Trunk19) (ok : Checked) : Certified Nodes := by
  classical
  let J := {j : ℕ // 1 ≤ j ∧ j ≤ 19}
  let hpanel (j : J) := panel_at h ok j.2.1 j.2.2
  let build (j : J) (m : ℕ) := record j.1 (hpanel j).choose m
  let js := (Finset.Icc 1 19).attach.toList
  let mk (j : {a // a ∈ Finset.Icc 1 19}) : J := ⟨j.1,Finset.mem_Icc.mp j.2⟩
  refine ⟨js.flatMap (fun j => [33,35,37,39,41].map (build (mk j))),?_,?_⟩
  · intro d hd
    obtain ⟨j,_,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hd
    simp at hm
    have hact : Active 41 m := by unfold Active; omega
    have hlo : 33 ≤ m := by omega
    exact valid (mk j).2.1 (mk j).2.2 hact hlo (hpanel (mk j)).choose_spec.1
      ((hpanel (mk j)).choose_spec.2 m hact hlo)
  · intro F hf j hj hu m hm hl
    let t : {a // a ∈ Finset.Icc 1 19} := ⟨j,Finset.mem_Icc.mpr ⟨hj,hu⟩⟩
    apply hf (build (mk t) m)
    exact List.mem_flatMap.mpr ⟨t,by simp [js],List.mem_map.mpr
      ⟨m,by simp; unfold Active at hm; omega,rfl⟩⟩

end
end SphericalCovering.ChartEarly.Signed.Raised
