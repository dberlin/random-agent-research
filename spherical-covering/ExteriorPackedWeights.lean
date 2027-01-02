module

public import PackedMass
import all PackedMass
import all PackedSigns

@[expose] public section
namespace SphericalCovering.PackedSigns
open Finset

/-- Horner packing puts the first row's weight at the highest power. -/
def reverseWeights (Q : ℕ) (W : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => Q * reverseWeights Q W r + W r

/-- Reverse-weight convolution, retaining only the central block of m lanes.
Reduction modulo `radix w - 1` then adds the entries of that block. -/
def weighted (w m r : ℕ) (word : ℤ) (W : ℕ → ℕ) : ℕ :=
  let Q := radix w ^ m
  ((envelope w (m*r) word * reverseWeights Q W r / Q^(r-1)) % Q) % (radix w-1)

private lemma and_cons (w a b x y : ℕ) (ha : a < radix w) (hb : b < radix w) :
    (a + radix w*x) &&& (b + radix w*y) = (a &&& b) + radix w*(x &&& y) := by
  have h (p q : ℕ) : (p &&& q) / radix w = (p / radix w) &&& (q / radix w) := by
    simpa only [Nat.shiftRight_eq_div_pow,radix] using
      (Nat.shiftRight_and_distrib (a := p) (b := q) (i := w+1))
  have hm (p q : ℕ) : (p &&& q) % radix w = (p % radix w) &&& (q % radix w) :=
    Nat.and_mod_two_pow
  have hr : 0 < radix w := Nat.two_pow_pos _
  rw [← Nat.mod_add_div ((a + radix w*x) &&& (b + radix w*y)) (radix w)]
  rw [hm,h,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb,Nat.add_mul_div_left _ _ hr,Nat.add_mul_div_left _ _ hr,
    Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,zero_add,zero_add]

private lemma natural_and (w n : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ i < n, a i < radix w) (hb : ∀ i < n, b i < radix w) :
    natural w n a &&& natural w n b = natural w n (fun i => a i &&& b i) := by
  induction n generalizing a b with
  | zero => simp [natural]
  | succ n ih =>
    have h (f : ℕ → ℕ) : natural w (n+1) f = f 0 + radix w * natural w n (fun i => f (i+1)) := by
      simp only [natural,sum_range_succ',pow_zero,one_mul,pow_succ',mul_assoc,mul_sum,add_comm]
    rw [h,h,h,and_cons w _ _ _ _ (ha 0 (by omega)) (hb 0 (by omega)),
      ih _ _ (fun i hi => ha _ (by omega)) (fun i hi => hb _ (by omega))]

private lemma natural_scale (w n : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    natural w n a * k = natural w n (fun i => a i * k) := by
  simp only [natural,sum_mul,mul_assoc]

/-- The bit mask selects exactly the low bits of nonnegative lanes. No borrow
crosses a lane when the sign bits are expanded to masks. -/
theorem envelope_eq {w n : ℕ} {f : ℕ → ℤ} (hf : ∀ i < n, |f i| < (2:ℤ)^w) :
    envelope w n (pack w n f) = natural w n (fun i => (f i).natAbs) := by
  let a := fun i => ((2:ℤ)^w + f i).toNat
  let s := fun i => if 0 ≤ f i then 1 else 0
  have hpow : (2:ℤ)^w = ((2^w:ℕ):ℤ) := by push_cast; rfl
  have hp := Nat.two_pow_pos w
  have hlt : 2^w < radix w := by rw [radix_eq]; omega
  have ha (i : ℕ) (hi : i < n) : a i < radix w := by
    have := (abs_lt.mp (hf i hi)).2
    unfold a
    rw [radix_eq]
    omega
  have hg : mask w n = natural w n (fun _ => 2^w) := by rw [mask,ones_eq,sum_mul,natural]
  have hs : natural w n a &&& mask w n = natural w n s * 2^w := by
    rw [hg,natural_and w n _ _ ha (fun _ _ => hlt),natural_scale]
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [Nat.and_two_pow]
    by_cases h : 0 ≤ f i
    · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
        (show 2^w ≤ a i by unfold a; omega) (ha i (mem_range.mp hi))]
      simp [s,h]
    · rw [Nat.testBit_lt_two_pow (show a i < 2^w by unfold a; omega)]
      simp [s,h]
  have hd : natural w n s * 2^w - ((natural w n s * 2^w) >>> w) =
      natural w n (fun i => s i * (2^w-1)) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ hp,← natural_scale,Nat.mul_sub,Nat.mul_one]
  have hmask (i : ℕ) (_ : i < n) : s i * (2^w-1) < radix w := by
    unfold s
    split <;> simp <;> omega
  have he : natural w n a &&& natural w n (fun i => s i * (2^w-1)) =
      natural w n (fun i => (f i).toNat) := by
    rw [natural_and w n _ _ ha hmask]
    refine sum_congr rfl fun i hi => ?_
    have := (abs_lt.mp (hf i (mem_range.mp hi))).2
    by_cases h : 0 ≤ f i
    · simp only [s,h,ite_true,one_mul,Nat.and_two_pow_sub_one_eq_mod]
      have heq : a i = (f i).toNat + 2^w := by unfold a; omega
      rw [heq,Nat.add_mod_right,Nat.mod_eq_of_lt (show (f i).toNat < 2^w by omega)]
    · simp [s,h,Int.toNat_eq_zero.mpr (by omega : f i ≤ 0)]
  have habs : 2*(natural w n (fun i => (f i).toNat):ℤ) - pack w n f =
      (natural w n (fun i => (f i).natAbs):ℤ) := by
    rw [natural_cast,natural_cast]
    simp only [pack,mul_sum,← sum_sub_distrib,Int.natCast_natAbs]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,← mul_sub,show 2*((f i).toNat:ℤ)-f i = |f i| by rw [abs_eq_max_neg]; omega]
  simp only [envelope,shifted w n f hf]
  rw [hs,hd,he,habs,Int.toNat_natCast]

private lemma blocks (m r : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ range (m*r), f k = ∑ i ∈ range r, ∑ j ∈ range m, f (i*m+j) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,Nat.mul_comm m r]

private lemma weights_eq (Q r : ℕ) (W : ℕ → ℕ) :
    reverseWeights Q W r = ∑ k ∈ range r, Q^k * W (r-1-k) := by
  induction r with
  | zero => simp [reverseWeights]
  | succ r ih =>
    rw [reverseWeights,ih,sum_range_succ',pow_zero,one_mul,Nat.add_sub_cancel,Nat.sub_zero,mul_sum]
    exact congrArg (· + W r) (sum_congr rfl fun k _ => by
      rw [pow_succ',mul_assoc,show r-1-k = r-(k+1) by omega])

private def shiftedWeight (r : ℕ) (W : ℕ → ℕ) (k i : ℕ) : ℕ :=
  if i ≤ k ∧ k-i < r then W (r-1-(k-i)) else 0

private lemma shift_sum (Q r : ℕ) (W : ℕ → ℕ) (i : ℕ) (hi : i < r) :
    ∑ k ∈ range (r+r), Q^k * shiftedWeight r W k i = Q^i * reverseWeights Q W r := by
  rw [show r+r = i+(r+r-i) by omega,sum_range_add]
  have hz : (∑ k ∈ range i, Q^k * shiftedWeight r W k i) = 0 := by
    exact sum_eq_zero fun k hk => by simp [shiftedWeight,not_le.mpr (mem_range.mp hk)]
  rw [hz,zero_add,weights_eq,mul_sum]
  symm
  refine (sum_congr rfl fun j hj => ?_).trans (sum_subset (range_mono (show r ≤ r+r-i by omega)) ?_)
  · simp only [shiftedWeight,Nat.le_add_right,Nat.add_sub_cancel_left,mem_range.mp hj,
      and_self,ite_true,pow_add,mul_assoc]
  · intro j _ hj
    simp only [mem_range] at hj
    simp [shiftedWeight,hj]

private lemma extract {Q n k : ℕ} (hQ : 0 < Q) (hk : k < n) (a : ℕ → ℕ)
    (ha : ∀ i < n, a i < Q) :
    ((∑ i ∈ range n, Q^i * a i) / Q^k) % Q = a k := by
  have step (n : ℕ) (a : ℕ → ℕ) :
      ∑ i ∈ range (n+1), Q^i*a i = a 0 + Q*∑ i ∈ range n, Q^i*a (i+1) := by
    rw [sum_range_succ',pow_zero,one_mul,add_comm]
    simp only [pow_succ',mul_assoc,mul_sum]
  induction k generalizing n a with
  | zero =>
    obtain _|n := n
    · omega
    rw [step,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ha 0 hk)]
  | succ k ih =>
    obtain _|n := n
    · omega
    rw [step,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hQ,
      Nat.div_eq_of_lt (ha 0 (by omega)),zero_add]
    exact ih (n := n) (by omega) (fun i => a (i+1)) (fun i hi => ha _ (by omega))

private lemma natural_lt (w n : ℕ) (a : ℕ → ℕ) (ha : ∀ i < n, a i < radix w) :
    natural w n a < radix w^n := by
  induction n with
  | zero => simp [natural]
  | succ n ih =>
    have h := ih (fun i hi => ha i (by omega))
    have hn := Nat.mul_le_mul_left (radix w^n) (ha n (by omega))
    unfold natural at *
    rw [sum_range_succ,pow_succ]
    rw [Nat.mul_succ] at hn
    omega

private def lanes (m r : ℕ) (a W : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range r, W i * a (i*m+j)

private lemma lanes_sum (m r : ℕ) (a W : ℕ → ℕ) :
    ∑ j ∈ range m, lanes m r a W j = ∑ i ∈ range r, W i * ∑ j ∈ range m, a (i*m+j) := by
  simp only [lanes,mul_sum]
  rw [sum_comm]

private lemma convolution (w m r : ℕ) (a W : ℕ → ℕ) :
    natural w (m*r) a * reverseWeights (radix w^m) W r =
      ∑ k ∈ range (r+r), (radix w^m)^k * natural w m (lanes m r a (shiftedWeight r W k)) := by
  unfold natural lanes
  rw [blocks,sum_mul]
  simp only [mul_sum]
  conv_rhs =>
    enter [2,k]
    rw [sum_comm]
  rw [sum_comm (s := range (r+r))]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_mul,sum_comm (s := range (r+r))]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add,Nat.mul_comm i m,pow_mul]
  trans (radix w^j * a (m*i+j)) * ((radix w^m)^i * reverseWeights (radix w^m) W r)
  · ring
  rw [← shift_sum (radix w^m) r W i (mem_range.mp hi),mul_sum]
  exact sum_congr rfl fun k _ => by ring

private lemma weighted_natural {w m r budget maxWeight : ℕ} {a W : ℕ → ℕ}
    (ha : ∑ k ∈ range (m*r), a k ≤ budget) (hw : ∀ i < r, W i ≤ maxWeight)
    (hc : maxWeight*budget < radix w-1) :
    ((natural w (m*r) a * reverseWeights (radix w^m) W r / (radix w^m)^(r-1)) %
      (radix w^m)) % (radix w-1) = ∑ i ∈ range r, W i * ∑ j ∈ range m, a (i*m+j) := by
  by_cases hr : r = 0
  · simp [hr,reverseWeights]
  have small (U : ℕ → ℕ) (hu : ∀ i < r, U i ≤ maxWeight) :
      ∑ j ∈ range m, lanes m r a U j < radix w-1 := by
    rw [lanes_sum]
    rw [blocks] at ha
    refine lt_of_le_of_lt (le_trans ?_ (Nat.mul_le_mul_left maxWeight ha)) hc
    rw [mul_sum]
    exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hu i (mem_range.mp hi))
  have hcoeff (k : ℕ) (_ : k < r+r) : natural w m (lanes m r a (shiftedWeight r W k)) < radix w^m := by
    have hu (i : ℕ) (_ : i < r) : shiftedWeight r W k i ≤ maxWeight := by
      unfold shiftedWeight
      split
      · exact hw _ (by omega)
      · omega
    apply natural_lt
    intro j hj
    have h := single_le_sum (f := lanes m r a (shiftedWeight r W k)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hj)
    exact lt_of_le_of_lt h ((small _ hu).trans_le (Nat.sub_le _ _))
  have hmain : lanes m r a (shiftedWeight r W (r-1)) = lanes m r a W := by
    funext j
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [shiftedWeight,ite_eq_left (by omega : i ≤ r-1 ∧ r-1-i < r),show r-1-(r-1-i) = i by omega]
  have hp : 0 < radix w^m := pow_pos (Nat.two_pow_pos _) _
  rw [convolution,extract hp (show r-1 < r+r by omega) _ hcoeff,hmain]
  have h := mass_mod w m (lanes m r a W)
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (small W hw),lanes_sum] at h
  exact h

/-- The mass budget prevents both sign-lane overflow and carries between
blocks of the convolution. The final modulus is therefore exact. -/
theorem weighted_eq {w m r budget maxWeight : ℕ} {f : ℕ → ℤ} {W : ℕ → ℕ}
    (hf : ∑ k ∈ range (m*r), |f k| ≤ (budget:ℤ)) (hw : ∀ i < r, W i ≤ maxWeight)
    (hc : maxWeight*budget < radix w-1) (hb : budget < 2^w) :
    (weighted w m r (pack w (m*r) f) W : ℤ) =
      ∑ i ∈ range r, (W i:ℤ) * ∑ j ∈ range m, |f (i*m+j)| := by
  have h (i : ℕ) (hi : i < m*r) : |f i| < (2:ℤ)^w := by
    have hp : (budget:ℤ) < (2:ℤ)^w := by exact_mod_cast hb
    exact (single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _) (mem_range.mpr hi)).trans_lt
      (hf.trans_lt hp)
  have ha : ∑ k ∈ range (m*r), (f k).natAbs ≤ budget := by
    rw [← Nat.cast_le (α := ℤ)]
    simpa only [Nat.cast_sum,Int.natCast_natAbs] using hf
  simp only [weighted,envelope_eq h,weighted_natural ha hw hc,Nat.cast_sum,Nat.cast_mul,Int.natCast_natAbs]

end SphericalCovering.PackedSigns
