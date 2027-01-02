module

public import AngularFamilyJetCharge
import all AngularFamilyPower
import all AngularFamilyDot

/-! The signed value row in z = 2K−13. Its highest shift is 31, so
it uses the undifferentiated moment stream one order farther back than
the partial residual. The guide also enters without a derivative. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands IntegerMatrix Radial Finset Power

noncomputable def uPower (i a : ℕ) : ℝ :=
  entry (factor [price] 0 0 false) a * guide i - (if a = 0 then M 0 0 i else 0) +
    ∑ k ∈ range 31, ∑ j ∈ range (k+1),
      (entry (factor h k j true) a * shift (k-j) (M (k+1) (j+1)) i -
       entry (factor h k j false) a * shift (k-j+1) (M (k+1) j) i)

theorem uCoeff_eq_power (K : ℝ) (i : ℕ) :
    uCoeff K i = ∑ j ∈ range 54, uPower i j * (2*K-13)^j := by
  change uCoeff K i = reconstruct K (uPower i)
  have hm : reconstruct K (fun a => if a = 0 then M 0 0 i else 0) = M 0 0 i := by
    simp [reconstruct,ite_mul]
  have hw : Family.w 46 K 0 0 = 1 := by simp [Family.w]
  unfold uCoeff uPower
  rw [reconstruct_add,reconstruct_sub,reconstruct_factor _ _ _ _ (by decide),hw,hm,reconstruct_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [Bool.false_eq_true,↓reduceIte,one_mul]; rfl
  refine sum_congr rfl fun k hk => ?_
  rw [reconstruct_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 30 := by have := mem_range.mp hk; have := mem_range.mp hj; omega
  rw [reconstruct_sub,reconstruct_factor _ _ _ _ hj',reconstruct_factor _ _ _ _ hj']
  simp only [Bool.false_eq_true,↓reduceIte,Family46.family,mul_one]
  ring

namespace ValueDot
open Dot Dot.Acc
variable {b i k j d : ℕ} {s : Samples}

/-- The same moment samples also cover shift 31: use their validity at
index i−d rather than restricting them to the partial's local window. -/
private lemma sample_M (hs : ∀ l, s.Valid b l) {m : ℕ} (hm : m ≤ 31) (hj : j ≤ m) :
    (sample 1122 d i (s.M m j)).Has b (shift d (M m j) i) :=
  sample_has (fun _ hl => (hs (i-d)).M m hm j hj _ le_rfl (Nat.le_add_right _ _) hl)
    (fun l hl => by rw [M,ite_eq_right hl])

def pair (s : Samples) (i k j : ℕ) (u : Acc) : Acc :=
  let a := sample 1122 (k-j) i (s.M (k+1) (j+1))
  let b := sample 1122 (k-j+1) i (s.M (k+1) j)
  (u.push (factor h k j false) (opposite b)).push (factor h k j true) a

private noncomputable def term (i k j a : ℕ) :=
  entry (factor h k j true) a * shift (k-j) (M (k+1) (j+1)) i -
  entry (factor h k j false) a * shift (k-j+1) (M (k+1) j) i

private lemma pair_controls (hs : ∀ l, s.Valid b l) (hk : k ∈ range 31) (hj : j ∈ range (k+1))
    {u : Acc} {f : ℕ → ℝ} (hu : u.Controls b f) :
    (pair s i k j u).Controls b (fun a => term i k j a + f a) := by
  have hk' := mem_range.mp hk
  have hj' := mem_range.mp hj
  have hm : k+1 ≤ 31 := by omega
  have hb := sample_M (i := i) (d := k-j+1) hs hm (show j ≤ k+1 by omega)
  have ha := sample_M (i := i) (d := k-j) hs hm (show j+1 ≤ k+1 by omega)
  have h₁ := hu.push_controls (factor h k j false) (negative hb)
  simpa only [term,pair,mul_neg,sub_eq_add_neg,add_assoc] using
    h₁.push_controls (factor h k j true) ha

/-- The guide uses the same certified recurrence and final quantization
as `Moments.samples`, but without the index increment and multiplier. -/
def guideSample (b i : ℕ) : Ball := Moments.quantize b (Moments.guideAt i)

def dot (s : Samples) (b i : ℕ) : Acc :=
  let u := foldRows (fun k => foldRows (pair s i k) (k+1)) 31 empty
  let v := u.push [denominator] (opposite (sample 1122 0 i (s.M 0 0)))
  v.push (factor [price] 0 0 false) (sample 1122 0 i (guideSample b))

theorem dot_controls (hb : b ≤ 2304) (hs : ∀ l, s.Valid b l) :
    (dot s b i).Controls b (uPower i) := by
  have hu := fold_controls (fun k => foldRows (pair s i k) (k+1))
    (fun k a => ∑ j ∈ range (k+1), term i k j a) 31
    (fun k hk _ _ hv => fold_controls _ (term i k) _ (fun j hj => pair_controls hs hk hj) hv)
    (empty_controls b)
  have hm := sample_M (i := i) (d := 0) hs (by decide : 0 ≤ 31) (le_refl 0)
  have hg : (sample 1122 0 i (guideSample b)).Has b (shift 0 guide i) := by
    apply sample_has _ (fun l hl => by rw [guide,ite_eq_right hl])
    intro _ hl
    rw [guide,ite_eq_left hl]
    exact Moments.quantize_has hb (Moments.guideAt_has _)
  have he (a : ℕ) : entry [denominator] a * (-M 0 0 i) = -(if a = 0 then M 0 0 i else 0) := by
    have hd : (0:ℝ) < denominator := by exact_mod_cast denominator_pos
    cases a <;> simp [entry,hd.ne']
  have h₀ (x : ℕ → ℝ) : shift 0 x i = x i := by simp [shift]
  unfold uPower
  simpa only [dot,term,h₀,he,sub_eq_add_neg,add_assoc,add_zero] using
    (hu.push_controls [denominator] (negative hm)).push_controls (factor [price] 0 0 false) hg

def check (s : Samples) (b i : ℕ) : Bool := JetCharge.test uTable 288 b i (dot s b i)

theorem certified (hb : 288 ≤ b) (hb' : b ≤ 2304) (hs : ∀ l, s.Valid b l)
    (hc : check s b i = true) : JetCharge.Certified uTable 288 i (uPower i) :=
  JetCharge.certified hb (dot_controls hb' hs) hc

theorem charge (h : ∀ i < 1153, JetCharge.Certified uTable 288 i (uPower i)) : ValueCharge :=
  JetCharge.charge (by decide : 1153 ≤ 1153) (by decide +kernel) rfl uCoeff_eq_power h

/-- A row may choose its own working precision. The samples are obtained
from the proved moment recurrences, so there is no analytic input here. -/
theorem fits (h : ∀ i < 1153, ∃ b, 288 ≤ b ∧ b ≤ 2304 ∧ check (Moments.samples b) b i = true) :
    uTable.FitsJet taylorU := by
  apply value_fits
  apply charge
  intro i hi
  obtain ⟨b,hb,hb',hc⟩ := h i hi
  exact certified hb hb' (Moments.valid hb') hc

end ValueDot
end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
