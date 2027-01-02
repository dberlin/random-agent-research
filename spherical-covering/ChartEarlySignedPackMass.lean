module

public import ChartEarlySignedPack
import all ChartEarlySignedMass

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Pack
open ChartGaussian ChartGaussian.Moments ChartGaussian.Moments.Mass
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.JetBall
open ChartMiddle.Cost ChartMiddle.Regular Real

variable {d : Pack} {j m : ℕ}

def squared (d : Pack) (j m : ℕ) (p : ℚ) := (2*p/(d.knot j).1)^m * ((d.knot j).1/((d.knot j).1+(d.knot j).2))

def weight (d : Pack) (j m : ℕ) : Box :=
  ⟨Raised.root (d.squared j m piLo),Raised.root (d.squared j m piHi)+1/2^80⟩

def weights (d : Pack) (j : ℕ) := [33,35,37,39,41].all fun m =>
  decide ((d.weight j m).lo^2 ≤ d.squared j m piLo ∧
    d.squared j m piHi ≤ (d.weight j m).hi^2 ∧ 0 ≤ (d.weight j m).hi)

def seed (d : Pack) (j m : ℕ) : Box := product (ratSpan (d.mass j m)) (d.weight j m)

noncomputable section

def unitFactor (d : Pack) (j m : ℕ) := (√((↑(d.knot j).1:ℝ)+(d.knot j).2)^m)⁻¹ / Mass.factor m (d.corr j)

private lemma corr_eq (d : Pack) (j : ℕ) : (d.corr j:ℝ) = (d.knot j).2/((↑(d.knot j).1:ℝ)+(d.knot j).2) := by
  rw [corr,Rat.cast_div,Rat.cast_add]

private lemma complement (hj : 1 ≤ j) (hu : j ≤ 19) :
    0 < 1-(d.corr j:ℝ) ∧ 1-(d.corr j:ℝ) = (d.knot j).1/((↑(d.knot j).1:ℝ)+(d.knot j).2) := by
  have hm := Rat.cast_pos (K := ℝ) |>.mpr (d.knot_pos hj hu).1
  have ha := Rat.cast_pos (K := ℝ) |>.mpr (d.knot_pos hj hu).2
  have he : 1-(d.corr j:ℝ) = (d.knot j).1/((↑(d.knot j).1:ℝ)+(d.knot j).2) := by
    rw [corr_eq]; field_simp; ring
  exact ⟨he.symm ▸ (by positivity : (0:ℝ) < (d.knot j).1/((↑(d.knot j).1:ℝ)+(d.knot j).2)),he⟩

private lemma unit_pos (hj : 1 ≤ j) (hu : j ≤ 19) (m : ℕ) : 0 < d.unitFactor j m := by
  have hm := Rat.cast_pos (K := ℝ) |>.mpr (d.knot_pos hj hu).1
  have ha := Rat.cast_pos (K := ℝ) |>.mpr (d.knot_pos hj hu).2
  have hc := (complement (d := d) hj hu).1
  unfold unitFactor Mass.factor; positivity

private lemma unit_sq (hj : 1 ≤ j) (hu : j ≤ 19) (m : ℕ) :
    d.unitFactor j m ^ 2 = (2*π/(↑(d.knot j).1:ℝ))^m * ((d.knot j).1/((↑(d.knot j).1:ℝ)+(d.knot j).2)) := by
  have hm := Rat.cast_pos (K := ℝ) |>.mpr (d.knot_pos hj hu).1
  have ha := Rat.cast_pos (K := ℝ) |>.mpr (d.knot_pos hj hu).2
  obtain ⟨hc,he⟩ := complement (d := d) hj hu
  rw [unitFactor,Mass.factor,div_pow,inv_pow,div_pow,mul_pow,pow_right_comm _ m 2,
    pow_right_comm _ m 2,pow_right_comm _ m 2,sq_sqrt hc.le,sq_sqrt (by positivity),sq_sqrt (by positivity),he]
  simp only [div_pow]; field_simp

private lemma weight_at (w : d.weights j = true) (hj : 1 ≤ j) (hu : j ≤ 19) (hm : Active 41 m) (hl : 33 ≤ m) :
    At (d.weight j m) (d.unitFactor j m) := by
  have h₀ := Rat.cast_pos (K := ℝ) |>.mpr (d.knot_pos hj hu).1
  have h₁ := Rat.cast_pos (K := ℝ) |>.mpr (d.knot_pos hj hu).2
  obtain ⟨hL,hU,hP⟩ := of_decide_eq_true (List.all_eq_true.mp w m
    (by simp; unfold Active at hm; omega))
  have hL' := Rat.cast_le (K := ℝ) |>.mpr hL
  have hU' := Rat.cast_le (K := ℝ) |>.mpr hU
  have hπ : 0 < (piLo:ℝ) := by norm_num [piLo]
  unfold squared at hL' hU'
  push_cast at hL' hU'
  refine ⟨le_of_sq_le_sq ?_ (unit_pos (d := d) hj hu m).le,le_of_sq_le_sq ?_ (Rat.cast_nonneg.mpr hP)⟩
  · rw [unit_sq hj hu]
    exact hL'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pi_mem.1 (by norm_num)) h₀.le) _) (by positivity))
  · rw [unit_sq hj hu]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pi_mem.2 (by norm_num)) h₀.le) _) (by positivity)) hU'

def record (d : Pack) (j : ℕ) (s : Starts) (m : ℕ) : Moments.Entry :=
  ⟨41,m,false,(d.knot j).1,(d.knot j).2,d.atPanel j s,d.t j,(d.seed j m).real⟩

private lemma valid {s : Starts} (w : d.weights j = true) (hj : 1 ≤ j) (hu : j ≤ 19)
    (hm : Active 41 m) (hl : 33 ≤ m) (hs : Chain 41 (d.atPanel j s)) (hz : |(d.t j:ℝ)| < 1)
    (hc : (d.corr j:ℝ) = (d.atPanel j s).c + (d.atPanel j s).r * d.t j)
    (he : Covers ((d.atPanel j s).eval false m (d.t j)) (d.mass j m).span) :
    (d.record j s m).Valid := by
  have h₀ := Rat.cast_pos (K := ℝ) |>.mpr (d.knot_pos hj hu).1
  have h₁ := Rat.cast_pos (K := ℝ) |>.mpr (d.knot_pos hj hu).2
  refine ⟨hs,hm,hz,add_pos h₀ h₁,(corr_eq d j).symm.trans hc,?_⟩
  have hpos := unit_pos (d := d) hj hu m
  have hle := Raised.span_le (d.mass j m)
  have hw := weight_at w hj hu hm hl
  have hleft : At (ratSpan (d.mass j m)) (d.mass j m).span.lo := by rw [At,span_eq]; exact ⟨le_rfl,hle⟩
  have hright : At (ratSpan (d.mass j m)) (d.mass j m).span.hi := by rw [At,span_eq]; exact ⟨hle,le_rfl⟩
  dsimp only [record,Panel.MassCheck,Taylor.Fits]
  rw [← hc]
  let x := (d.atPanel j s).eval false m (d.t j)
  change (d.seed j m).real.lo ≤ x.lower (d.unitFactor j m) + x.lower 0 ∧
    -(x.lower (-(d.unitFactor j m)) + x.lower (-0)) ≤ (d.seed j m).real.hi
  simp only [TestData.Enclosure.lower,ite_eq_left hpos.le,ite_self,
    ite_eq_right (not_le.mpr (neg_neg_of_pos hpos)),neg_zero,mul_zero,add_zero,mul_neg,neg_neg]
  exact ⟨(hleft.product hw).1.trans (mul_le_mul_of_nonneg_right he.1 hpos.le),
    (mul_le_mul_of_nonneg_right he.2 hpos.le).trans (hright.product hw).2⟩

def Nodes (d : Pack) (F : Base) := ∀ j, 1 ≤ j → j ≤ 19 → ∀ m, Active 41 m → 33 ≤ m →
  At (d.seed j m) (F (d.knot j).1 (d.knot j).2 m false)

theorem certified (h : Raised.Trunk19) (ok : ∀ j, 1 ≤ j → j ≤ 19 → d.check j = true)
    (w : ∀ j, 1 ≤ j → j ≤ 19 → d.weights j = true) : Certified d.Nodes := by
  classical
  let J := {j : ℕ // 1 ≤ j ∧ j ≤ 19}
  let hpanel (j : J) := d.evaluate h (ok j.1 j.2.1 j.2.2)
  let build (j : J) (m : ℕ) := d.record j.1 (hpanel j).choose m
  let js := (Finset.Icc 1 19).attach.toList
  let mk (j : {a // a ∈ Finset.Icc 1 19}) : J := ⟨j.1,Finset.mem_Icc.mp j.2⟩
  refine ⟨js.flatMap (fun j => [33,35,37,39,41].map (build (mk j))),?_,?_⟩
  · intro e he
    obtain ⟨j,_,he⟩ := List.mem_flatMap.mp he
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp he
    simp at hm
    have hact : Active 41 m := by unfold Active; omega
    have hlo : 33 ≤ m := by omega
    obtain ⟨hj,hu⟩ := (mk j).2
    obtain ⟨hs,hz,hc,he⟩ := (hpanel (mk j)).choose_spec
    exact valid (w _ hj hu) hj hu hact hlo hs hz hc (he m hact hlo)
  · intro F hf j hj hu m hm hl
    let v : {a // a ∈ Finset.Icc 1 19} := ⟨j,Finset.mem_Icc.mpr ⟨hj,hu⟩⟩
    apply hf (build (mk v) m)
    exact List.mem_flatMap.mpr ⟨v,by simp [js],List.mem_map.mpr
      ⟨m,by simp; unfold Active at hm; omega,rfl⟩⟩

end
end SphericalCovering.ChartEarly.Signed.Pack
