module
public import ProfileBounds
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! An unnormalised Selberg square. We replace the totient in the
minimising dual coefficients by the modulus, losing only a constant. -/
@[expose] public section
namespace DivisorProfiles.Sieve
open Finset Real GrowingBudget
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

def mass (R : ℕ) : ℝ := ∑ q ∈ Icc 1 R, (μ q : ℝ)^2 / q

def coeff (R d : ℕ) : ℝ := ∑ q ∈ Icc 1 R, if d ∣ q then (μ (q/d):ℝ) * μ q / q else 0

def weight (R n : ℕ) := (∑ d ∈ Icc 1 R, if d ∣ n then coeff R d * d else 0)^2

theorem weight_nonneg (R n : ℕ) : 0 ≤ weight R n := sq_nonneg _

theorem weight_rough {R n : ℕ} (hR : 1 ≤ R) (h : ¬HasSmall R n) : weight R n = mass R ^ 2 := by
  unfold weight
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hR⟩)]
  · simp [coeff,mass,sq]
  intro d hd ne
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  exact ite_eq_right fun ha => h ⟨d,by omega,hu,ha⟩

theorem coeff_le (R d : ℕ) : |coeff R d| ≤ R := by
  have h (q : ℕ) : |(μ q:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans_eq (by simp)
  intro q hq
  split
  · rw [abs_div,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ q by positivity)]
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
    rw [div_le_one (by linarith)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h _)).trans ((h _).trans hq')
  · simp

theorem weight_le (R n : ℕ) : weight R n ≤ (R:ℝ)^6 := by
  unfold weight
  rw [show (R:ℝ)^6 = ((R:ℝ)^3)^2 by ring,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ ((R:ℝ)*R) ?_).trans_eq (by simp; ring)
  intro d hd
  split
  · rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ d by positivity)]
    exact mul_le_mul (coeff_le R d) (by exact_mod_cast (mem_Icc.mp hd).2) (by positivity) (by positivity)
  · rw [abs_zero]; positivity

private theorem invsum (n : ℕ) : (∑ a ∈ n.divisors, (μ a : ℝ)) = if n = 1 then 1 else 0 := by
  change (∑ a ∈ n.divisors, (μ : ArithmeticFunction ℝ) a) = _
  rw [← coe_mul_zeta_apply,coe_moebius_mul_coe_zeta,one_apply]

private theorem cancel {R q r : ℕ} (hq : q ∈ Icc 1 R) (hr : r ∈ Icc 1 R) :
    (∑ d ∈ Icc 1 R with q ∣ d ∧ d ∣ r, (μ (r/d):ℝ)) = if r=q then 1 else 0 := by
  have qr := mem_Icc.mp hq
  have rr := mem_Icc.mp hr
  by_cases h : q ∣ r
  · have pos : 0 < r/q := Nat.div_pos (Nat.le_of_dvd rr.1 h) qr.1
    have eq : r = q ↔ r/q = 1 :=
      ⟨fun e => by rw [e,Nat.div_self qr.1],fun e => by simpa [e] using (Nat.div_mul_cancel h).symm⟩
    simp only [eq,← invsum]
    apply sum_bij' (fun d _ => r/d) (fun a _ => r/a)
    · intro d hd
      obtain ⟨_,ha,hb⟩ := mem_filter.mp hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div_left hb ha,pos.ne'⟩
    · intro a ha
      have hv := Nat.dvd_of_mem_divisors ha
      have hd := hv.trans (Nat.div_dvd_of_dvd h)
      have hh := Nat.pos_of_mem_divisors ha
      have le := Nat.le_of_dvd rr.1 hd
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos le hh,(Nat.div_le_self r a).trans rr.2⟩,
        ?_,Nat.div_dvd_of_dvd hd⟩
      rw [Nat.dvd_div_iff_mul_dvd hd,mul_comm,← Nat.dvd_div_iff_mul_dvd h]; exact hv
    · exact fun d hd => Nat.div_div_self (mem_filter.mp hd).2.2 (by omega)
    · exact fun a ha => Nat.div_div_self ((Nat.dvd_of_mem_divisors ha).trans (Nat.div_dvd_of_dvd h)) (by omega)
    · exact fun _ _ => rfl
  · rw [ite_eq_right (show r ≠ q from fun e => h (e ▸ dvd_refl _))]
    exact sum_eq_zero fun _ hd => (h ((mem_filter.mp hd).2.1.trans (mem_filter.mp hd).2.2)).elim

theorem inversion {R q : ℕ} (hq : q ∈ Icc 1 R) :
    (∑ d ∈ Icc 1 R with q ∣ d, coeff R d) = (μ q:ℝ) / q := by
  unfold coeff
  rw [sum_comm]
  have one (r) (hr : r ∈ Icc 1 R) :
      (∑ d ∈ Icc 1 R with q ∣ d, if d ∣ r then (μ (r/d):ℝ)*μ r/r else 0) =
        (if r=q then 1 else 0) * (μ r:ℝ)/r := by
    rw [← sum_filter,filter_filter,← sum_div,← sum_mul,cancel hq hr]
  rw [sum_congr rfl one,sum_eq_single_of_mem q hq]
  · simp
  · intro b _ ne; simp [ne]

private theorem inv_square (R : ℕ) : (∑ a ∈ Icc 1 R, ((a:ℝ)^2)⁻¹) ≤ 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    suffices h : (∑ a ∈ Icc 1 (R+1), ((a:ℝ)^2)⁻¹) ≤ 2 - ((R:ℝ)+1)⁻¹ by
      exact h.trans (sub_le_self _ (by positivity))
    clear ih
    induction R with
    | zero => norm_num
    | succ R ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ R+1+1)]
      push_cast
      have a : (((R:ℝ)+1+1)^2)⁻¹ ≤ ((R:ℝ)+1)⁻¹ - ((R:ℝ)+1+1)⁻¹ := by
        field_simp; linarith [Nat.cast_nonneg (α := ℝ) R]
      linarith

theorem mass_lower (s : ℕ) : (s:ℝ) ≤ 4 * mass (2^s) := by
  let R := 2^s
  let I := Icc 1 R
  let f := fun z : ℕ × ℕ => z.1^2*z.2
  let U := I ×ˢ (I.filter Squarefree)
  have sub : I ⊆ U.image f := by
    intro n hn
    obtain ⟨a,b,he,hb⟩ := exists_sq_mul_squarefree n
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at he; omega)
    have hp := Nat.pos_of_ne_zero hb.ne_zero
    have ba : a ≤ n := by rw [← he]; exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ hp)
    have bb : b ≤ n := by rw [← he]; exact Nat.le_mul_of_pos_left _ (by positivity)
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_Icc.mpr ⟨ha,ba.trans hu⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,bb.trans hu⟩,hb⟩⟩,he⟩
  have sqmass : (∑ q ∈ I with Squarefree q, (q:ℝ)⁻¹) ≤ mass R := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset Squarefree I)
      (fun _ _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
    refine sum_le_sum fun q hq => ?_
    rw [show (μ q:ℝ)^2 = 1 by exact_mod_cast moebius_sq_eq_one_of_squarefree (mem_filter.mp hq).2,one_div]
  have lo : (s:ℝ)*log 2 ≤ ∑ n ∈ I, (n:ℝ)⁻¹ := by
    rw [← log_pow]
    have h := log_add_one_le_harmonic R
    rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
    simp only [Rat.cast_inv,Rat.cast_natCast] at h
    exact (log_le_log (by positivity) (by unfold R; push_cast; linarith)).trans h
  have upper : (∑ n ∈ I, (n:ℝ)⁻¹) ≤ 2 * mass R := by
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
    have img : (∑ n ∈ U.image f, (n:ℝ)⁻¹) ≤ ∑ z ∈ U, (f z:ℝ)⁻¹ := by
      rw [← sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem f hz)]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
      exact single_le_sum (f := fun z => (f z:ℝ)⁻¹) (fun _ _ => by positivity)
        (mem_filter.mpr ⟨hz,rfl⟩)
    refine img.trans ?_
    unfold U
    rw [sum_product]
    simp only [f,Nat.cast_mul,Nat.cast_pow,mul_inv,← mul_sum,← sum_mul]
    exact mul_le_mul (inv_square R) sqmass (by positivity) (by norm_num)
  change (s:ℝ) ≤ 4 * mass R
  linarith [mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg s)]

#print axioms mass_lower
#print axioms inversion
end
end DivisorProfiles.Sieve
