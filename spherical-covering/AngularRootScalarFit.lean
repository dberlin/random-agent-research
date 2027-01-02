module

public import AngularRootScalarStream
public import AngularRootMiddleTail
public import AngularRootIntegerMatrix
public import AngularRootBoxes
import all AngularRootStream

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Scalar
open Expansion Exterior.Diagonal ChartGaussian.Moments.Mass.Taylor Finset IntegerMatrix
open Exterior.C14 (series)
open Set (Icc)

variable {p : List ℤ} {a : Stream} {x : ℝ}

def ticks (p : List ℤ) : Stream := ⟨p.map (fun z => JetBall.fraction z (2^64)),JetBall.zero⟩

def fine (a : JetBall) := decide ((a.mid.natAbs+a.err)*10^10 ≤ JetBall.scale)

/-- Test the difference in normalized coefficients, including all omitted
powers. Each tick represents an exact multiple of 2⁻⁶⁴. -/
def passes (a : Stream) (p : List ℤ) : Bool :=
  let e := a.add (ticks p).neg
  decide (p.length = 125) && fine e.tail && e.data.all fine

noncomputable section

private def tick (p : List ℤ) (i : ℕ) := ((p[i]?.getD 0:ℤ):ℝ)/2^64
private def poly (f : ℕ → ℝ) (y : ℝ) := ∑ i ∈ range 1123, f i*y^i

private lemma ticks_has (p : List ℤ) : (ticks p).Has (tick p) := by
  intro i
  simp only [Stream.get,ticks,List.getElem?_map,tick]
  cases p[i]? with
  | none => simpa only [Option.map_none,Option.getD_none,Int.cast_zero,zero_div] using JetBall.has_zero
  | some a =>
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Option.map_some,Option.getD_some] using
      JetBall.has_fraction a (by decide : 0 < 2^64)

private lemma eval_tick (hp : p.length = 125) (T y : ℝ) :
    Transform.eval 88 124 (coeff₁ (2^64) p) T y = poly (tick p) y := by
  rw [Transform.eval,sum_eq_single_of_mem (s := range (88+1)) 0 (by simp)]
  · simp only [coeff₁,coeff₂,List.getElem?_cons_zero,Option.getD_some,pow_zero,mul_one,
      Int.cast_pow,Int.cast_ofNat]
    change (∑ i ∈ range 125, tick p i*y^i) = ∑ i ∈ range 1123, tick p i*y^i
    refine sum_subset (range_mono (by decide : 125 ≤ 1123)) fun i _ hi => ?_
    have h : p.length ≤ i := by rw [hp]; exact le_of_not_gt (mt mem_range.mpr hi)
    simp only [tick,List.getElem?_eq_none h,Option.getD_none,Int.cast_zero,zero_div,zero_mul]
  · intro i _ hi
    simp [coeff₁,coeff₂,hi]

private lemma fine_bound {u : JetBall} (h : u.Has x) (he : fine u) : |x| ≤ 1/10^10 := by
  have h₀ : (u.mid.natAbs+u.err)*10^10 ≤ JetBall.scale := of_decide_eq_true he
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr h₀
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₁
  have hb := Stream.bound h
  rw [abs_mul,abs_of_pos JetBall.pos] at hb
  apply le_of_mul_le_mul_left _ JetBall.pos
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num : (0:ℝ) < 10^10)]
  exact (mul_le_mul_of_nonneg_right hb (by norm_num)).trans h₁

private lemma eval_error {f : ℕ → ℝ} (ha : a.Has f) (hp : passes a p)
    (T : ℝ) (hx : x ∈ Icc (-3.5:ℝ) 3.5) :
    |poly f (x/3.5) - Transform.eval 88 124 (coeff₁ (2^64) p) T (x/3.5)| ≤ 2e-7 := by
  let e := a.add (ticks p).neg
  have ok : (p.length = 125 ∧ fine e.tail) ∧ e.data.all fine := by
    simpa only [passes,Bool.and_eq_true,decide_eq_true_eq,e] using hp
  have h (i : ℕ) : fine (e.get i) := by
    unfold Stream.get
    cases he : e.data[i]? with
    | none => exact ok.1.2
    | some u => exact List.all_eq_true.mp ok.2 u (List.mem_of_getElem? he)
  have hy : |x/3.5| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3.5)]
    exact (div_le_one (by norm_num : (0:ℝ) < 3.5)).mpr (abs_le.mpr hx)
  rw [eval_tick ok.1.1,poly,poly,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _i ∈ range 1123, (1:ℝ)/10^10)
    (sum_le_sum fun i _ => ?_) (by rw [sum_const,card_range,nsmul_eq_mul]; norm_num))
  rw [← sub_mul,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hy)).trans
    (fine_bound ((ha.add (ticks_has p).neg) i) (h i))

private lemma series_eq (d : ℕ) (x : ℝ) :
    (∑ i ∈ range 1122, terms d i*(x/3.5)^i) = series 46 d 0 1122 x := by
  refine sum_congr rfl fun i hi => ?_
  rw [terms,ite_eq_left (mem_range.mp hi),mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num)]

private lemma eval_terms (d : ℕ) (x : ℝ) : poly (terms d) (x/3.5) = series 46 d 0 1122 x := by
  have hz : terms d 1122 = 0 := ite_eq_right (by decide : ¬1122 < 1122)
  rw [poly,sum_range_succ (n := 1122),series_eq,hz,zero_mul,add_zero]

private lemma eval_negative (x : ℝ) : poly negative (x/3.5) =
    2.67*((6-1)/(1-1/((46:ℕ):ℝ))-6*x*series 46 1 0 1122 x) - series 46 0 0 1122 x := by
  have hs : poly (fun i => if 1 ≤ i then terms 1 (i-1) else 0) (x/3.5) =
      series 46 1 0 1122 x * (x/3.5) := by
    rw [poly,sum_range_succ' (n := 1122),← series_eq,sum_mul]
    simp only [Nat.le_add_left,Nat.add_sub_cancel,↓reduceIte,pow_succ,← mul_assoc,
      show ¬1 ≤ (0:ℕ) by decide,zero_mul,add_zero]
  unfold poly at hs ⊢
  simp only [ite_mul,zero_mul] at hs
  simp only [negative,add_mul,neg_mul,sum_add_distrib,sum_neg_distrib,mul_assoc,← mul_sum,
    ite_mul,zero_mul,sum_ite_eq',mem_range,show 0 < 1123 by decide,↓reduceIte,pow_zero,mul_one]
  rw [hs,show (∑ i ∈ range 1123, terms 0 i*(x/3.5)^i) = _ from eval_terms 0 x]
  push_cast
  ring

lemma retained_fit (hp : passes (packet 1) p) (T : ℝ) (hx : x ∈ Icc (-3.5:ℝ) 3.5) :
    |angularN 46 x - Transform.eval 88 124 (coeff₁ (2^64) p) T (x/3.5)| ≤ 1e-6 := by
  have ht := (middle_tail (by decide : 1 ≤ 33) (Nat.zero_le 1) hx).1
  have h := eval_error (packet_has (le_refl 1)) hp T hx
  rw [eval_terms] at h
  rw [← retained]
  exact (abs_sub_le _ _ _).trans ((add_le_add ht h).trans (by norm_num))

lemma positive_fit (hp : passes (packet 0) p) (T : ℝ) (hx : x ∈ Icc (-3.5:ℝ) 3.5) :
    Transform.eval 88 124 (coeff₁ (2^64) p) T (x/3.5) - 1e-6 ≤ angularM 46 x := by
  have ht := (middle_tail (by decide : 0 ≤ 33) (le_refl 0) hx).1
  have h := eval_error (packet_has (Nat.zero_le 1)) hp T hx
  rw [eval_terms] at h
  rw [← base]
  linarith only [(abs_le.mp ht).1,(abs_le.mp h).1]

lemma negative_fit (hp : passes negativePacket p) (T : ℝ) (hx : x ∈ Icc (-3.5:ℝ) 3.5) :
    Transform.eval 88 124 (coeff₁ (2^64) p) T (x/3.5) - 1e-6 ≤
      2.67*((6-1)/(1-1/((46:ℕ):ℝ))-6*x*angularN 46 x)-angularM 46 x := by
  have hm := (middle_tail (by decide : 0 ≤ 33) (le_refl 0) hx).1
  have hn := (middle_tail (by decide : 1 ≤ 33) (Nat.zero_le 1) hx).1
  have hv := mul_le_mul (abs_le.mpr hx) hn (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hv
  have h := eval_error negative_has hp T hx
  rw [eval_negative] at h
  rw [← base,← retained]
  linarith only [(abs_le.mp hm).2,(abs_le.mp hv).2,(abs_le.mp h).1]

end
end SphericalCovering.AngularLoss.AngularRoot.Cell.Scalar
