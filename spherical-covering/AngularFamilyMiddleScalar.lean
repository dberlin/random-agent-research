module

public import AngularFamilyMiddle
public import AngularRootScalarFit
import all AngularRootScalarFit
import all AngularRootStream

/-! At the lower spatial degree used here the omitted powers of the negative
minorant require a larger allowance in the prefix than in the far tail. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid
open ChartGaussian.Moments.Mass.Taylor Scalar Expansion IntegerMatrix Exterior.Diagonal Finset
open Set (Icc)

def light (a : JetBall) := decide ((a.mid.natAbs+a.err)*150000000 ≤ JetBall.scale)

def close (dx : ℕ) (a : Stream) (p : List ℤ) : Bool :=
  let e := a.add (ticks p).neg
  decide (p.length = dx+1 ∧ dx < 1123 ∧ e.data.length ≤ 128) && fine e.tail && e.data.all light

def scalars (dx : ℕ) (n pos neg : List ℤ) :=
  close dx (packet 1) n && close dx (packet 0) pos && close dx negativePacket neg

noncomputable section
variable {a : Stream} {p n pos neg : List ℤ} {dr dx : ℕ} {x : ℝ}

private lemma light_bound {u : JetBall} (h : u.Has x) (he : light u) : |x| ≤ 1/150000000 := by
  have h₀ : (u.mid.natAbs+u.err)*150000000 ≤ JetBall.scale := of_decide_eq_true he
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr h₀
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₁
  have hb := Stream.bound h
  rw [abs_mul,abs_of_pos JetBall.pos] at hb
  apply le_of_mul_le_mul_left _ JetBall.pos
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num : (0:ℝ) < 150000000)]
  exact (mul_le_mul_of_nonneg_right hb (by norm_num)).trans h₁

private lemma scalar_eval (hp : p.length = dx+1) (hd : dx < 1123) (u y : ℝ) :
    Transform.eval dr dx (coeff₁ (2^64) p) u y = Scalar.poly (Scalar.tick p) y := by
  rw [Transform.eval,sum_eq_single_of_mem (s := range (dr+1)) 0 (by simp)]
  · simp only [coeff₁,coeff₂,List.getElem?_cons_zero,Option.getD_some,pow_zero,mul_one,
      Int.cast_pow,Int.cast_ofNat]
    change (∑ i ∈ range (dx+1), Scalar.tick p i*y^i) = ∑ i ∈ range 1123, Scalar.tick p i*y^i
    refine sum_subset (range_mono hd) fun i _ hi => ?_
    have h : p.length ≤ i := by rw [hp]; exact le_of_not_gt (mt mem_range.mpr hi)
    simp only [Scalar.tick,List.getElem?_eq_none h,Option.getD_none,Int.cast_zero,zero_div,zero_mul]
  · intro i _ hi
    simp [coeff₁,coeff₂,hi]

private lemma error {f : ℕ → ℝ} (ha : a.Has f) (hp : close dx a p) (u : ℝ)
    (hx : x ∈ Icc (-3.5:ℝ) 3.5) :
    |Scalar.poly f (x/3.5) - Transform.eval dr dx (coeff₁ (2^64) p) u (x/3.5)| ≤ 9.6e-7 := by
  let e := a.add (ticks p).neg
  simp only [close,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hlen : e.data.length ≤ 128 := hp.1.1.2.2
  have ht : fine e.tail := hp.1.2
  have he : e.Has (fun i => f i + -(Scalar.tick p i)) := ha.add (ticks_has p).neg
  have hy : |x/3.5| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3.5)]
    exact (div_le_one (by norm_num : (0:ℝ) < 3.5)).mpr (abs_le.mpr hx)
  let bound := fun i : ℕ => if i < 128 then (1:ℝ)/150000000 else 1/10^10
  have h (i : ℕ) : |f i - Scalar.tick p i| ≤ bound i := by
    rw [sub_eq_add_neg]
    have hi := he i
    unfold Stream.get at hi
    by_cases hi' : i < e.data.length
    · rw [List.getElem?_eq_getElem hi',Option.getD_some] at hi
      rw [show bound i = 1/150000000 from ite_eq_left (hi'.trans_le hlen)]
      exact light_bound hi (List.all_eq_true.mp hp.2 _ (List.getElem_mem hi'))
    rw [List.getElem?_eq_none (le_of_not_gt hi'),Option.getD_none] at hi
    exact (fine_bound hi ht).trans (by unfold bound; split <;> norm_num)
  rw [scalar_eval hp.1.1.1 hp.1.1.2.1,Scalar.poly,Scalar.poly,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ i ∈ range 1123, bound i)
    (sum_le_sum fun i _ => ?_) ?_)
  · rw [← sub_mul,abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hy)).trans (h i)
  rw [show 1123 = 128+995 by decide,sum_range_add]
  have h₁ : ∀ i ∈ range 128, bound i = 1/150000000 := fun i hi => ite_eq_left (mem_range.mp hi)
  have h₂ : ∀ i ∈ range 995, bound (128+i) = 1/10^10 := fun i _ => ite_eq_right (by omega)
  rw [sum_congr rfl h₁,sum_congr rfl h₂,sum_const,sum_const,card_range,card_range,
    nsmul_eq_mul,nsmul_eq_mul]
  norm_num

/-- The weight test is one-sided. On the common endpoint only the positive
chart is used, even though the negative rows include that Bernstein endpoint. -/
theorem scalars_sound (h : scalars dx n pos neg) (dr : ℕ) (u : ℝ) (hx : x ∈ Icc (-3.5:ℝ) 3.5)
    {b : Chart} (hb : b.Side x) :
    Transform.eval dr dx (coeff₁ (2^64) (if b = .positive then pos else neg)) u (x/3.5) -
      1e-6 ≤ minorant x ∧
    |angularN 46 x - Transform.eval dr dx (coeff₁ (2^64) n) u (x/3.5)| ≤ 1e-6 := by
  simp only [scalars,Bool.and_eq_true] at h
  have hm := (middle_tail (by decide : 0 ≤ 33) (le_refl 0) hx).1
  have hn := (middle_tail (by decide : 1 ≤ 33) (Nat.zero_le 1) hx).1
  constructor
  · unfold Chart.Side at hb
    unfold minorant
    by_cases hi : b = .positive
    · rw [ite_eq_left hi] at hb
      rw [ite_eq_left hi,ite_eq_left hb,← base]
      have ht := error (dr := dr) (packet_has (Nat.zero_le 1)) h.1.2 u hx
      rw [eval_terms] at ht
      linarith only [(abs_le.mp hm).1,(abs_le.mp ht).1]
    rw [ite_eq_right hi] at hb
    rw [ite_eq_right hi,ite_eq_right (not_le.mpr hb),← base,← retained]
    have ht := error (dr := dr) negative_has h.2 u hx
    rw [eval_negative] at ht
    have hv := mul_le_mul (abs_le.mpr hx) hn (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hv
    linarith only [(abs_le.mp hm).2,(abs_le.mp hv).2,(abs_le.mp ht).1]
  have ht := error (dr := dr) (packet_has (le_refl 1)) h.1.1 u hx
  rw [eval_terms] at ht
  rw [← retained]
  exact (abs_sub_le _ _ _).trans ((add_le_add hn ht).trans (by norm_num))

end
end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid
