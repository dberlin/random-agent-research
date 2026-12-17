module
public import SieveWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace DivisorProfiles.Sieve
open Finset GrowingBudget
open scoped ArithmeticFunction.Moebius
noncomputable section

private theorem gcd_expand {R d e : ℕ} (hd : d ∈ Icc 1 R) (he : e ∈ Icc 1 R) :
    (Nat.gcd d e:ℝ) = ∑ q ∈ Icc 1 R, if q ∣ d ∧ q ∣ e then (q.totient:ℝ) else 0 := by
  have pos := Nat.gcd_pos_of_pos_left e (mem_Icc.mp hd).1
  have le := (Nat.le_of_dvd (mem_Icc.mp he).1 (Nat.gcd_dvd_right d e)).trans (mem_Icc.mp he).2
  have eq : ((Icc 1 R).filter fun q => q ∣ d ∧ q ∣ e) = (Nat.gcd d e).divisors := by
    ext q
    rw [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    constructor
    · exact fun h => ⟨h.2,pos.ne'⟩
    · intro h
      have hh := Nat.dvd_gcd h.1.1 h.1.2
      exact ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hh pos,(Nat.le_of_dvd pos hh).trans le⟩,h.1⟩
  rw [← sum_filter,eq,← Nat.cast_sum,Nat.sum_totient]

private theorem diagonal (R : ℕ) :
    (∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, coeff R d * coeff R e * (d.gcd e:ℝ)) ≤ mass R := by
  let I := Icc 1 R
  let f (q d : ℕ) := if q ∣ d then coeff R d else 0
  have one (d) (hd : d ∈ I) (e) (he : e ∈ I) :
      coeff R d * coeff R e * (d.gcd e:ℝ) = ∑ q ∈ I, (f q d * f q e) * q.totient := by
    rw [gcd_expand hd he,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : q ∣ d <;> by_cases k : q ∣ e <;> simp [h,k,f]
  calc
    _ = ∑ d ∈ I, ∑ e ∈ I, ∑ q ∈ I, (f q d * f q e) * q.totient :=
      sum_congr rfl fun d hd => sum_congr rfl (one d hd)
    _ = ∑ q ∈ I, (∑ d ∈ I, f q d)^2 * q.totient := by
      simp only [sq,Finset.sum_mul_sum]
      simp only [sum_mul]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ mass R := by
      apply sum_le_sum; intro q hq
      have h : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
      unfold f
      rw [← sum_filter,inversion hq,div_pow]
      refine (mul_le_mul_of_nonneg_left (show (q.totient:ℝ) ≤ q by exact_mod_cast Nat.totient_le q)
        (by positivity : 0 ≤ (μ q:ℝ)^2 / (q:ℝ)^2)).trans_eq ?_
      field_simp

private theorem freq {N l : ℕ} (hl : 0 < l) :
    |((N/l:ℕ):ℝ) - (N:ℝ)/l| ≤ 1 := by
  have h : (0:ℝ) < l := by exact_mod_cast hl
  have a : ((N/l:ℕ):ℝ)*l ≤ N := by exact_mod_cast Nat.div_mul_le_self N l
  have b : (N:ℝ) < (((N/l:ℕ):ℝ)+1)*l := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self (N/l))
  rw [abs_le]
  constructor <;> field_simp <;> linarith

private theorem cross (N : ℕ) {R d e : ℕ} (hd : d ∈ Icc 1 R) (he : e ∈ Icc 1 R) :
    (∑ i ∈ range N, (if d ∣ i+1 then coeff R d*d else 0) * (if e ∣ i+1 then coeff R e*e else 0)) ≤
      N * (coeff R d * coeff R e * (d.gcd e:ℝ)) + (R:ℝ)^4 := by
  let l := Nat.lcm d e
  have hl : 0 < l := Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
  let a := coeff R d*d*(coeff R e*e)
  have eq (i : ℕ) : (if d ∣ i+1 then coeff R d*d else 0) * (if e ∣ i+1 then coeff R e*e else 0) =
      if l ∣ i+1 then a else 0 := by
    by_cases h : d ∣ i+1 <;> by_cases k : e ∣ i+1 <;> simp [l,a,Nat.lcm_dvd_iff,h,k]
  rw [sum_congr rfl (fun i _ => eq i),← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
  have main : (N:ℝ)/l * a = N * (coeff R d * coeff R e * (d.gcd e:ℝ)) := by
    have h : 0 < (l:ℝ) := by exact_mod_cast hl
    have kg : (d.gcd e:ℝ)*l = d*(e:ℝ) := by exact_mod_cast Nat.gcd_mul_lcm d e
    unfold a; field_simp; linear_combination -(N:ℝ)*coeff R d*coeff R e * kg
  have ha : |a| ≤ (R:ℝ)^4 := by
    simp only [a,abs_mul,Nat.abs_cast]
    rw [show (R:ℝ)^4 = R*R*(R*(R:ℝ)) by ring]
    gcongr
    · exact coeff_le R d
    · exact (mem_Icc.mp hd).2
    · exact coeff_le R e
    · exact (mem_Icc.mp he).2
  rw [← main,add_comm,← sub_le_iff_le_add,← sub_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_mul (freq hl) ha (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem total (N R : ℕ) : (∑ i ∈ range N, weight R (i+1)) ≤ N * mass R + (R:ℝ)^6 := by
  simp only [weight,sq,Finset.sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, (N * (coeff R d * coeff R e * (d.gcd e:ℝ)) + (R:ℝ)^4) := by
      refine sum_le_sum fun d hd => ?_
      rw [sum_comm]; exact sum_le_sum fun _ he => cross N hd he
    _ ≤ _ := by
      simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      exact add_le_add (mul_le_mul_of_nonneg_left (diagonal R) (by positivity)) (by ring_nf; exact le_rfl)

theorem mean (m R : ℕ) : (∑ z : Input m, weight R (value z)) ≤ (2:ℝ)^(m+1) * mass R + (R:ℝ)^6 := by
  have inj : Function.Injective (fun x : Input m => value x - 1) := by
    intro x y e
    have := Nat.two_pow_pos m
    exact (digits m).symm.injective (Fin.ext (by dsimp only [value] at e; omega))
  have sub : (univ.image (fun x : Input m => value x - 1)) ⊆ range (2^(m+1)) := by
    intro i hi; obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    rw [mem_range,value,pow_succ]; have := ((digits m).symm x).isLt; omega
  have up := (sum_le_sum_of_subset_of_nonneg (f := fun i => weight R (i+1)) sub
    (fun _ _ _ => weight_nonneg _ _)).trans (total _ _)
  rw [sum_image inj.injOn] at up
  have h (x : Input m) : 1 ≤ value x := (Nat.two_pow_pos m).trans_le (Nat.le_add_right _ _)
  simpa only [Nat.sub_add_cancel (h _),Nat.cast_pow,Nat.cast_ofNat] using up

#print axioms mean
end
end DivisorProfiles.Sieve
