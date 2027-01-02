module

public import AngularFamilyCoeffs
import all AngularRootIntegerDot

/-! Parameter powers for the signed residual. With z = 2K−13 one factor
of the mixed-moment weight is (z+11)/90. All factors use one denominator,
including those with an additional factor K−1 = (z+11)/2. The integer
rows do not depend on the radial order. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands IntegerMatrix Radial Finset

namespace Power

def denominator : ℤ := 2*den*90^30

theorem denominator_pos : 0 < denominator := by decide +kernel

/-- Multiply the first 23 dyadic numerators by (11+z)^m. A step is a
single fused row operation, rather than one convolution per entry. -/
def lift (row : List ℤ) : ℕ → List ℤ
  | 0 => row.take 23
  | m+1 => let x := lift row m; axpy 11 x (0::x)

def multiplier (k j : ℕ) (extra : Bool) : ℤ :=
  (if extra then 1 else 2) * (k.fast_choose j : ℤ) * 90^(30-j)

/-- Numerator row of `w * field`, optionally times `K−1`. The three
rows used at (k,j) are `(h,true)`, `(h,false)` and `(c,false)`. -/
def factor (p : List (List ℤ)) (k j : ℕ) (extra : Bool) : List ℤ :=
  (lift (p[k]?.getD []) (if extra then j+1 else j)).map (multiplier k j extra * ·)

noncomputable section

/-- Zero padding at and beyond the true length. -/
def entry (row : List ℤ) (a : ℕ) : ℝ := ((row[a]?.getD 0 : ℤ):ℝ) / denominator

private def poly (row : List ℤ) (z : ℝ) := ∑ a ∈ range 54, ((row[a]?.getD 0 : ℤ):ℝ)*z^a

private lemma lift_zero (row : List ℤ) (m a : ℕ) (ha : 23+m ≤ a) :
    (lift row m)[a]?.getD 0 = 0 := by
  induction m generalizing a with
  | zero =>
    rw [lift,List.getElem?_eq_none (by rw [List.length_take]; omega)]
    rfl
  | succ m ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [lift,axpy_eq,List.getElem?_cons_succ,ih _ (by omega),ih _ (by omega)]
      ring

private lemma poly_step (row : List ℤ) (z : ℝ) (h : row[53]?.getD 0 = 0) :
    poly (axpy 11 row (0::row)) z = (11+z)*poly row z := by
  have hs : poly (0::row) z = z*poly row z := by
    unfold poly
    rw [sum_range_succ' (n := 53),sum_range_succ (n := 53),h]
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Int.cast_zero,
      zero_mul,add_zero,mul_sum,pow_succ]
    exact sum_congr rfl fun _ _ => by ring
  rw [add_mul,← hs]
  simp only [poly,axpy_eq,Int.cast_add,Int.cast_mul,Int.cast_ofNat,add_mul,sum_add_distrib,
    mul_assoc,mul_sum]

private lemma poly_lift (row : List ℤ) (z : ℝ) (m : ℕ) (hm : m ≤ 31) :
    poly (lift row m) z = (11+z)^m * ∑ a ∈ range 23, ((row[a]?.getD 0 : ℤ):ℝ)*z^a := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul,poly,← sum_subset (range_mono (by decide : 23 ≤ 54))
      (f := fun a => (((lift row 0)[a]?.getD 0 : ℤ):ℝ)*z^a) (by
        intro i _ hi
        rw [lift_zero row 0 i (le_of_not_gt (mt mem_range.mpr hi)),Int.cast_zero,zero_mul])]
    refine sum_congr rfl fun i hi => ?_
    rw [lift,List.getElem?_take,ite_eq_left (mem_range.mp hi)]
  | succ m ih =>
    rw [lift,poly_step _ _ (lift_zero row m 53 (by omega)),ih (by omega),pow_succ']
    ring

private lemma normalize (K : ℝ) (k j : ℕ) (hj : j ≤ 30) (extra : Bool) :
    (multiplier k j extra : ℝ) * (11+(2*K-13))^(if extra then j+1 else j) / denominator =
    Family.w 46 K k j * (if extra then K-1 else 1) / den := by
  have hd : (0:ℝ) < den := by norm_num [den]
  have hp : (90:ℝ)^30 = 90^(30-j)*90^j := by rw [← pow_add,Nat.sub_add_cancel hj]
  have hw : (K-1)/((↑(46:ℕ):ℝ)-1) = (11+(2*K-13))/90 := by push_cast; ring
  unfold multiplier denominator Family.w
  rw [← Nat.choose_eq_fast_choose,hw,div_pow]
  cases extra <;> simp only [Bool.false_eq_true,↓reduceIte,Int.cast_mul,Int.cast_natCast,
    Int.cast_pow,Int.cast_ofNat,Int.cast_one,hp,pow_succ _ j]
  all_goals field_simp
  ring

/-- Exact power-row interface shared by all radial coefficients. -/
theorem factor_eval (p : List (List ℤ)) (K : ℝ) (k j : ℕ) (hj : j ≤ 30) (extra : Bool) :
    (∑ a ∈ range 54, entry (factor p k j extra) a * (2*K-13)^a) =
      Family.w 46 K k j * (if extra then K-1 else 1) * decode p K k := by
  have he (a : ℕ) : (factor p k j extra)[a]?.getD 0 = multiplier k j extra *
      (lift (p[k]?.getD []) (if extra then j+1 else j))[a]?.getD 0 := by
    rw [factor,List.getElem?_map]
    cases (lift (p[k]?.getD []) (if extra then j+1 else j))[a]? <;> simp
  calc
    _ = (multiplier k j extra : ℝ) / denominator *
        poly (lift (p[k]?.getD []) (if extra then j+1 else j)) (2*K-13) := by
      rw [poly,mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [entry,he,Int.cast_mul]
      ring
    _ = _ := by
      rw [poly_lift _ _ _ (by split <;> omega),← mul_assoc,div_mul_eq_mul_div,
        normalize K k j hj extra,decode,mul_sum,mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [coeff₂]
      ring

end
end Power

noncomputable section
open Power

def uxPower (i a : ℕ) : ℝ :=
  entry (factor [price] 0 0 false) a * G i - (if a = 0 then X 0 0 i else 0) +
    ∑ k ∈ range 31, ∑ j ∈ range (k+1),
      (entry (factor h k j true) a * shift (k-j) (X (k+1) (j+1)) i -
       entry (factor h k j false) a * shift (k-j+1) (X (k+1) j) i -
       entry (factor c k j false) a * shift (k-j) (M (k+1) j) i)

private def reconstruct (K : ℝ) (f : ℕ → ℝ) := ∑ a ∈ range 54, f a*(2*K-13)^a

private lemma reconstruct_sum (K : ℝ) (n : ℕ) (f : ℕ → ℕ → ℝ) :
    reconstruct K (fun a => ∑ i ∈ range n, f i a) = ∑ i ∈ range n, reconstruct K (f i) := by
  simp only [reconstruct,sum_mul]
  rw [sum_comm]

private lemma reconstruct_sub (K : ℝ) (f g : ℕ → ℝ) :
    reconstruct K (fun a => f a-g a) = reconstruct K f-reconstruct K g := by
  simp only [reconstruct,sub_mul,sum_sub_distrib]

private lemma reconstruct_add (K : ℝ) (f g : ℕ → ℝ) :
    reconstruct K (fun a => f a+g a) = reconstruct K f+reconstruct K g := by
  simp only [reconstruct,add_mul,sum_add_distrib]

private lemma reconstruct_factor (p : List (List ℤ)) (K : ℝ) (k j : ℕ) (hj : j ≤ 30)
    (extra : Bool) (v : ℝ) :
    reconstruct K (fun a => entry (factor p k j extra) a*v) =
      Family.w 46 K k j * (if extra then K-1 else 1) * decode p K k * v := by
  rw [← factor_eval p K k j hj extra,reconstruct,sum_mul]
  exact sum_congr rfl fun a _ => by ring

theorem uxCoeff_eq_power (K : ℝ) (i : ℕ) :
    uxCoeff K i = ∑ j ∈ range 54, uxPower i j * (2*K-13)^j := by
  change uxCoeff K i = reconstruct K (uxPower i)
  have hx : reconstruct K (fun a => if a = 0 then X 0 0 i else 0) = X 0 0 i := by
    simp [reconstruct,ite_mul]
  have hw : Family.w 46 K 0 0 = 1 := by simp [Family.w]
  unfold uxCoeff uxPower
  rw [reconstruct_add,reconstruct_sub,reconstruct_factor _ _ _ _ (by decide),hw,hx,reconstruct_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [Bool.false_eq_true,↓reduceIte,one_mul]; rfl
  refine sum_congr rfl fun k hk => ?_
  rw [reconstruct_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 30 := by have := mem_range.mp hk; have := mem_range.mp hj; omega
  rw [reconstruct_sub,reconstruct_sub,reconstruct_factor _ _ _ _ hj',
    reconstruct_factor _ _ _ _ hj',reconstruct_factor _ _ _ _ hj']
  simp only [Bool.false_eq_true,↓reduceIte,Family46.family,mul_one]
  ring

end
end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
