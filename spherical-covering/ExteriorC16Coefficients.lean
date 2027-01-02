module

public import ExteriorC16Data
public import ExteriorDiagonal

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Finset Real

/-! Aquila (C14)–(C16), prior to the constant corrections. The input
consists of the exact decimal literals, not floating-point approximations.
We check that every rounded significand is interior to its normal binade
and strictly inside the half-ulp rounding cell. Thus neither ties nor the
unequal spacings at a power of two require a convention here. -/

namespace Binary

/-- Exact normal binary64 value, with biased exponent and trailing fraction.
All the exponents used here are below the bias. -/
def normal (neg : Bool) (e f : ℕ) : ℚ :=
  let x := ((2:ℚ)^52+f)/2^(1075-e)
  if neg then -x else x

theorem encoding {d : ℕ} (h : Rounded d) :
    1 ≤ 1075-shift d ∧ 1075-shift d < 1023 ∧ mant d-2^52 < 2^52 ∧
    value d = normal (decide (10^19 ≤ d)) (1075-shift d) (mant d-2^52) := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h
  refine ⟨by omega,by omega,by omega,?_⟩
  have he : 1075-(1075-shift d) = shift d := by omega
  simp only [value,signed,normal,he,Nat.cast_sub h₃.le,Nat.cast_pow,Nat.cast_ofNat,
    add_sub_cancel,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

/-- Strict half-ulp inequality against the source decimal in magnitude. -/
theorem nearest {d : ℕ} (h : Rounded d) :
    |(digits d : ℚ)/denom d - (mant d : ℚ)/2^shift d| < 1/(2*2^shift d : ℚ) := by
  have ha : 0 < (denom d : ℚ) := by unfold denom; positivity
  have hb : 0 < (2:ℚ)^shift d := by positivity
  have hc : 1 ≤ 2*mant d := by have := h.2.2.1; omega
  have hl := h.2.2.2.2.1
  have hu := h.2.2.2.2.2
  have hl' : ((2:ℚ)*mant d-1)*denom d < 2*digits d*2^shift d := by
    exact_mod_cast hl
  have hu' : (2:ℚ)*digits d*2^shift d < (2*mant d+1)*denom d := by exact_mod_cast hu
  rw [abs_lt]
  constructor <;> field_simp <;> linarith only [hl',hu']

/-- Signed integer numerator at the common denominator 2^175. -/
def scaled (d : ℕ) : ℤ :=
  let a : ℤ := mant d * (2:ℤ)^(175-shift d)
  if d < 10^19 then a else -a

theorem dyadic {d : ℕ} (h : Rounded d) : value d = (scaled d : ℚ) / scale := by
  have he : 175-shift d+shift d = 175 := Nat.sub_add_cancel h.2.1
  have hp : (2:ℚ)^175 = 2^(175-shift d)*2^shift d := by rw [← pow_add,he]
  simp only [value,signed,scaled,scale,Nat.cast_pow,Nat.cast_ofNat]
  rw [hp]
  split <;> push_cast <;> field_simp

theorem charge_eq {d : ℕ} (h : Rounded d) :
    |(value d : ℝ)| = (charge d : ℝ) / scale := by
  rw [dyadic h,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,abs_div,
    abs_of_nonneg (show (0:ℝ) ≤ scale from Nat.cast_nonneg _),charge,ite_eq_left h]
  congr 1
  dsimp only [scaled]
  split <;> simp [abs_mul]

end Binary

/-- The header literal 9.9999999999999995e-07 and the decimal 1e-6
round to the same binary64 number. -/
def bias : ℚ := Binary.value 2399999999999999995

theorem bias_exact : bias = 4722366482869645/4722366482869645213696 := by decide +kernel

theorem bias_rounded : Binary.Rounded 2399999999999999995 ∧
    Binary.Rounded 600000000000000001 ∧ bias = Binary.value 600000000000000001 := by decide +kernel

def weight (s : Strip) (i j k : ℕ) := Binary.value (literal s i j k)

private theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,sum_range_succ,ih]

variable {s : Strip} {n i j k : ℕ} {K : ℝ}

private theorem unsigned (s : Strip) :
    ∑ i ∈ range (nr s), ∑ j ∈ range (nt s), ∑ k ∈ range (width s),
      Binary.charge (literal s i j k) < cap s * Binary.scale := by
  simpa only [charges,total_eq] using certified s

/-- All columns, including L and all three constant coefficients, are
actual binary64 roundings: see `Binary.encoding` and `Binary.nearest`. -/
theorem rounded (hi : i < nr s) (hj : j < nt s) (hk : k < width s) :
    Binary.Rounded (literal s i j k) := by
  have h : Binary.charge (literal s i j k) < cap s * Binary.scale := by
    refine lt_of_le_of_lt ?_ (unsigned s)
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hj))
    exact single_le_sum (f := fun l => Binary.charge (literal s i j l))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  by_contra hv
  rw [Binary.charge,ite_eq_right hv] at h
  exact (Nat.not_lt.mpr (Nat.mul_le_mul_right _ (show cap s ≤ 28 by cases s <;> decide))) h

theorem weight_dyadic (hi : i < nr s) (hj : j < nt s) (hk : k < width s) :
    weight s i j k = (Binary.scaled (literal s i j k) : ℚ) / Binary.scale :=
  Binary.dyadic (rounded hi hj hk)

theorem weight_rounding (hi : i < nr s) (hj : j < nt s) (hk : k < width s) :
    let d := literal s i j k
    |Binary.signed d ((Binary.digits d : ℚ)/Binary.denom d) - weight s i j k| <
      1/(2*2^Binary.shift d : ℚ) := by
  have h := Binary.nearest (rounded hi hj hk)
  dsimp only [weight,Binary.value,Binary.signed]
  split
  · exact h
  rw [neg_sub_neg,abs_sub_comm]
  exact h

theorem degree_le (s : Strip) : degree s ≤ 24 := by cases s <;> decide

theorem mass_le (s : Strip) : mass s ≤ 27 := by cases s <;> norm_num [mass,cap]

/-- Strict joint L¹ bound for the literal data, before evaluating any
Chebyshev mode. -/
theorem weight_bound (s : Strip) :
    ∑ i ∈ range (nr s), ∑ j ∈ range (nt s), ∑ k ∈ range (width s),
      |(weight s i j k : ℝ)| < mass s := by
  have hp : 0 < (Binary.scale : ℝ) := by unfold Binary.scale; positivity
  rw [← mul_lt_mul_iff_left₀ hp,mass]
  convert (show (↑(∑ i ∈ range (nr s), ∑ j ∈ range (nt s), ∑ k ∈ range (width s),
    Binary.charge (literal s i j k)) : ℝ) < cap s * (Binary.scale : ℝ) by
      exact_mod_cast unsigned s) using 1
  simp only [sum_mul,Nat.cast_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [weight,Binary.charge_eq (rounded (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk)),
    div_mul_cancel₀ _ hp.ne']

noncomputable section

def cheb (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | i+2 => 2*x*cheb x (i+1)-cheb x i

theorem cheb_cos (θ : ℝ) (i : ℕ) : cheb (cos θ) i = cos (i*θ) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more i h₀ h₁ =>
    rw [cheb,h₁,h₀,
      show ((i+2:ℕ):ℝ)*θ = ((i+1:ℕ):ℝ)*θ+θ by push_cast;ring,
      show (i:ℝ)*θ = ((i+1:ℕ):ℝ)*θ-θ by push_cast;ring,
      Real.cos_add,Real.cos_sub]
    ring

theorem cheb_bound {x : ℝ} (hx : |x| ≤ 1) (i : ℕ) : |cheb x i| ≤ 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rw [← Real.cos_arccos hl hu,cheb_cos]
  exact Real.abs_cos_le_one _

def xCoord (s : Strip) (r : ℝ) := match s with
  | .first => 400*(r-1)/83-1
  | .second => (200*r-282)/59-1
  | .third => 2*(100*r-200)/45-1

def yCoord (s : Strip) (t : ℝ) := match s with
  | .first => 60*t-1
  | .second => 60*t-1
  | .third => 70*t-1

/-- The closed source rectangles, not just the reciprocal integer dimensions. -/
def rectangle : Strip → ℝ → ℝ → Prop
  | .first,r,t => 1 ≤ r ∧ r ≤ 1.415 ∧ 0 ≤ t ∧ t ≤ 1/30
  | .second,r,t => 1.41 ≤ r ∧ r ≤ 2 ∧ 0 ≤ t ∧ t ≤ 1/30
  | .third,r,t => 2 ≤ r ∧ r ≤ 2.45 ∧ 0 ≤ t ∧ t ≤ 1/35

theorem rectangle_coords {r t : ℝ} (h : rectangle s r t) :
    |xCoord s r| ≤ 1 ∧ |yCoord s t| ≤ 1 := by
  cases s <;> simp only [rectangle,xCoord,yCoord,abs_le] at h ⊢ <;>
    obtain ⟨hl,hu,ht,ht'⟩ := h <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem covers_rectangle (hs : s.Covers n K) : rectangle s (√K) (1/n) := by
  obtain ⟨hn,_,hl,hu⟩ := hs
  have hp : 0 < (n : ℝ) := by linarith
  cases s <;> simp only [rectangle] <;>
    refine ⟨Real.le_sqrt_of_sq_le (le_trans ?_ hl),
      Real.sqrt_le_iff.mpr ⟨by norm_num,hu.trans ?_⟩,by positivity,
      one_div_le_one_div_of_le (by norm_num) (by linarith)⟩ <;> norm_num [Strip.b]

theorem coords (hs : s.Covers n K) :
    |xCoord s (√K)| ≤ 1 ∧ |yCoord s (1/n)| ≤ 1 :=
  rectangle_coords (covers_rectangle hs)

/-- Unshifted field at radius R and reciprocal dimension t. -/
def field (s : Strip) (r t : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (nr s), ∑ j ∈ range (nt s),
    (weight s i j k : ℝ)*cheb (xCoord s r) i*cheb (yCoord s t) j

def L (s : Strip) (n : ℕ) (K : ℝ) := field s (√K) (1/n) 0
def H (s : Strip) (n : ℕ) (K : ℝ) (k : ℕ) := field s (√K) (1/n) (1+k)
def C (s : Strip) (n : ℕ) (K : ℝ) (k : ℕ) := field s (√K) (1/n) (2+degree s+k)
def B (s : Strip) (n : ℕ) (K : ℝ) (k : ℕ) := field s (√K) (1/n) (3+2*degree s+k)

/-- Conversion from each block of stored increasing powers to the polynomial
used by `Diagonal.expansion_exact`, with no floating-point evaluation. -/
theorem polynomial (s : Strip) (r t z : ℝ) (offset : ℕ) :
    Diagonal.value (degree s) (fun k => field s r t (offset+k)) z =
    ∑ i ∈ range (nr s), ∑ j ∈ range (nt s),
      Diagonal.value (degree s) (fun k => (weight s i j (offset+k) : ℝ)) z *
        cheb (xCoord s r) i * cheb (yCoord s t) j := by
  simp only [Diagonal.value,field,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- The bound also holds on the closed t = 0 face; it only needs the
two rescaled parameters in the unit interval. -/
theorem field_bound {r t : ℝ} (hx : |xCoord s r| ≤ 1) (hy : |yCoord s t| ≤ 1) :
    ∑ k ∈ range (width s), |field s r t k| < mass s := by
  apply lt_of_le_of_lt _ (weight_bound s)
  calc
    _ ≤ ∑ k ∈ range (width s), ∑ i ∈ range (nr s), ∑ j ∈ range (nt s),
        |(weight s i j k : ℝ)| := by
      unfold field
      refine sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (cheb_bound hy j)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (cheb_bound hx i))
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

/-- Every column appears once: one scalar and three entire blocks of
degree + 1 coefficients, in the order of the original array. -/
theorem joint_bound (hs : s.Covers n K) :
    |L s n K| + (∑ k ∈ range (degree s+1), |H s n K k|) +
      (∑ k ∈ range (degree s+1), |C s n K k|) +
      (∑ k ∈ range (degree s+1), |B s n K k|) < mass s := by
  have h := field_bound (coords hs).1 (coords hs).2
  let f := fun k => |field s (√K) (1/n) k|
  have split (a b : ℕ) (ha : a = b+(degree s+1)) :
      ∑ k ∈ range a, f k = (∑ k ∈ range b, f k) +
        ∑ k ∈ range (degree s+1), f (b+k) := by rw [ha,sum_range_add]
  change ∑ k ∈ range (width s), f k < mass s at h
  rw [split (width s) (3+2*degree s) (by unfold width;omega),
    split (3+2*degree s) (2+degree s) (by omega),split (2+degree s) 1 (by omega),
    sum_range_one] at h
  exact h

theorem L_bound (hs : s.Covers n K) : |L s n K| ≤ mass s := by
  apply le_trans _ (joint_bound hs).le
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_add_of_nonneg_right (by positivity)

theorem H_bound (hs : s.Covers n K) :
    ∑ i ∈ range (degree s+1), |H s n K i| ≤ mass s := by
  apply le_trans _ (joint_bound hs).le
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem C_bound (hs : s.Covers n K) :
    ∑ i ∈ range (degree s+1), |C s n K i| ≤ mass s := by
  apply le_trans _ (joint_bound hs).le
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_add_of_nonneg_left (by positivity)

theorem B_bound (hs : s.Covers n K) :
    ∑ i ∈ range (degree s+1), |B s n K i| ≤ mass s := by
  apply le_trans _ (joint_bound hs).le
  exact le_add_of_nonneg_left (by positivity)

end

end SphericalCovering.AngularLoss.Exterior.C16
