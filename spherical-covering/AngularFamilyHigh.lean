module

public import AngularFamilyReplay
import all ExteriorC14Tail
import all AngularFamilyC

/-! The high suffix needs no signed dot products. Both parities of the
moment recurrence admit the same scalar envelope on the full radial box.
At order 224 its radius is below 10⁻³⁸ and it decreases thereafter. The
remaining 32 orders absorb the shifts of the signed radial form. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.High
open Exterior Exterior.C14 Exterior.Diagonal AngularBands Radial Finset IntegerMatrix
open Set (Icc)
local notation "R" => (2.33:ℝ)
local notation "ε" => ((1:ℝ)/10^38)
variable {k i m d j l : ℕ} {K : ℝ}

private def num (k : ℕ) := (2*k+46)*(2*k+33)*54289
private def denom (k : ℕ) := (2*k+1)*(2*k+2)*460000

private def top : ℕ → ℕ
  | 0 => 10^20
  | k+1 => top k * num k

private def bot : ℕ → ℕ
  | 0 => 1
  | k+1 => bot k * denom k

private def envelope (k : ℕ) : ℝ := (top k:ℝ)/bot k

private lemma bot_pos (k : ℕ) : 0 < bot k := by
  induction k with
  | zero => decide
  | succ k ih => rw [bot,denom]; positivity

private lemma envelope_step (k : ℕ) :
    envelope (k+1) = envelope k * ((num k:ℝ) / denom k) := by
  rw [envelope,top,bot,Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm]; rfl

set_option maxRecDepth 3000 in
private lemma start : top 112 * 10^38 ≤ bot 112 := by decide +kernel

private lemma small (hk : 112 ≤ k) : envelope k ≤ ε := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : (0:ℝ) < bot 112 := by exact_mod_cast bot_pos 112
    rw [envelope,div_le_div_iff₀ h (by norm_num : (0:ℝ) < 10^38),one_mul]
    exact_mod_cast start
  | succ k hk ih =>
    have h : num k ≤ denom k := by
      unfold num denom
      nlinarith [Nat.mul_le_mul_right k hk]
    rw [envelope_step]
    exact (mul_le_of_le_one_right (by unfold envelope; positivity) ((div_le_one
      (by unfold denom; positivity)).mpr (by exact_mod_cast h))).trans ih

/-- Keep the relation d+j ≤ 31: bounding d and j independently would
lose more than ten decimal places at the first retained order. -/
private lemma ratio_le (hm : d+j ≤ 31) (l : ℕ) :
    |(ratio (invDim 46) d j l:ℝ)| * R^2 ≤ (num (l/2):ℝ) / denom (l/2) := by
  let k := l/2
  have hu : (l:ℝ) ≤ 2*k+1 := by exact_mod_cast (show l ≤ 2*k+1 by unfold k; omega)
  have hl : 2*(k:ℝ) ≤ l := by exact_mod_cast (show 2*k ≤ l by unfold k; omega)
  have h : (d:ℝ)+j ≤ 31 := by exact_mod_cast hm
  have hd := Nat.cast_nonneg (α := ℝ) d
  have ha : 0 ≤ 1+((d:ℝ)+l-1)*(1/46) := by
    linarith only [hd,Nat.cast_nonneg (α := ℝ) l]
  have h₁ : (1+((d:ℝ)+l-1)*(1/46))*(j+(l:ℝ)+1) ≤ ((l+45)*(l+32):ℝ)/46 := by
    nlinarith only [h,mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ l+45 by positivity),
      mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ 31 by linarith [Nat.cast_nonneg (α := ℝ) d])
        hd,hd]
  have h₂ := mul_le_mul (show (l:ℝ)+45 ≤ 2*k+46 by linarith only [hu])
    (show (l:ℝ)+32 ≤ 2*k+33 by linarith only [hu]) (by positivity) (by positivity)
  have h₃ := mul_le_mul (show 2*(k:ℝ)+1 ≤ l+1 by linarith only [hl])
    (show 2*(k:ℝ)+2 ≤ l+2 by linarith only [hl]) (by positivity) (by positivity)
  unfold ratio invDim
  push_cast
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) (h₁.trans
    (div_le_div_of_nonneg_right h₂ (by norm_num))) (by positivity) h₃)
      (sq_nonneg R)).trans_eq ?_
  change _ = (num k:ℝ)/denom k
  unfold num denom
  push_cast
  field_simp
  ring

private lemma geometric {a : ℕ → ℝ} (hm : d+j ≤ 31)
    (h₀ : |a 0| ≤ 10^20) (h₁ : |a 1| * R ≤ 10^20)
    (hs : ∀ l, a (l+2) = (ratio (invDim 46) d j l:ℝ) * a l) (hl : 224 ≤ l) :
    |a l| * R^l ≤ ε := by
  suffices ∀ t, |a t| * R^t ≤ envelope (t/2) from (this l).trans (small (by omega))
  intro t
  induction t using Nat.twoStepInduction with
  | zero => rw [pow_zero,mul_one]; exact h₀.trans (by norm_num [envelope,top,bot])
  | one => rw [pow_one]; exact h₁.trans (by norm_num [envelope,top,bot])
  | more t ih _ =>
    rw [hs,abs_mul,pow_add,show (t+2)/2 = t/2+1 by omega,envelope_step]
    refine le_trans (le_of_eq ?_) (mul_le_mul ih (ratio_le hm t) (by positivity)
      (by unfold envelope; positivity))
    ring

private lemma seed (d : ℕ) (hj : j ≤ 32) : |moment 46 0 (d+j) j| ≤ 3*10^18 := by
  have h : (0:ℝ) ∈ SignedTangent.band (↑(46:ℕ):ℝ) := by
    constructor <;> norm_num
  rw [abs_of_nonneg (moment_nonneg (by norm_num) h _ _)]
  refine (qbound (by norm_num : 41 ≤ (↑(46:ℕ):ℝ)) d j).trans ?_
  have h₁ : j/2 ≤ 16 := by omega
  exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add_right h₁ 1)) (Nat.factorial_le h₁)).trans (by decide :
      2^(16+1)*Nat.factorial 16 ≤ 3*10^18)

private lemma moment_small (hm : m ≤ 31) (hj : j ≤ m) (hl : 224 ≤ l) :
    |coef 46 m j l| * R^l ≤ ε := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hj
  refine geometric (a := coef 46 (d+j) j) hm ?_ ?_ (coef_step (by norm_num) d j) hl
  · rw [coef]; exact (seed d (by omega : j ≤ 32)).trans (by norm_num)
  rw [coef,coef,abs_div,abs_mul,abs_neg,abs_of_pos (factor_pos _ _),
    show d+j+2 = d+1+(j+1) by omega,Nat.cast_zero,zero_add,abs_one,div_one]
  have hf : factor 46 (d+j) ≤ 2 := by
    have h : ((d+j:ℕ):ℝ) ≤ 31 := by exact_mod_cast hm
    unfold factor
    push_cast at *
    linarith
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hf (seed (d+1) (by omega : j+1 ≤ 32))
    (abs_nonneg _) (by norm_num)) (by norm_num : 0 ≤ R)).trans (by norm_num)

private lemma guide_small (hl : 224 ≤ l) : |(C16.Gcoef (invDim 46) l:ℝ)| * R^l ≤ ε := by
  refine geometric (a := fun t => C16.Gcoef (invDim 46) t) (by decide : 0+0 ≤ 31)
    (by norm_num [C16.Gcoef]) (by norm_num [C16.Gcoef]) ?_ hl
  intro t
  rw [C16.Gcoef_step,Rat.cast_mul]

private lemma derivative_small {x : ℝ} (h : |x| * R^(l+1) ≤ ε) (hl : l < 1121) :
    |((l:ℝ)+1)*x| * R^l ≤ 1121*ε := by
  have hc : (l:ℝ)+1 ≤ 1121 := by exact_mod_cast hl
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (l:ℝ)+1),mul_assoc]
  exact mul_le_mul hc ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by norm_num : 1 ≤ R) (Nat.le_succ l)) (abs_nonneg x)).trans h) (by positivity) (by norm_num)

private lemma X_small (hm : m ≤ 31) (hj : j ≤ m) (hl : 224 ≤ l) :
    |X m j l| * R^l ≤ 1121*ε := by
  rw [X]
  split
  · next h => exact derivative_small (moment_small hm hj (by omega)) h
  · norm_num

private lemma G_small (hl : 224 ≤ l) : |G l| * R^l ≤ 1121*ε := by
  rw [G]
  split
  · next h => exact derivative_small (guide_small (by omega)) h
  · norm_num

private lemma M_small (hm : m ≤ 31) (hj : j ≤ m) (hl : 224 ≤ l) :
    |M m j l| * R^l ≤ ε := by
  rw [M]
  split
  · exact moment_small hm hj hl
  · norm_num

/-- Only the short data rows are checked. Absorbing the shift in their
weighted mass saves the factor 2.33^30 for every high radial degree. -/
private def light (p : List (List ℤ)) (b : ℤ) : Bool :=
  (List.range 31).all fun k =>
    decide (Edge.mass ((p[k]?.getD []).take 23) * 233^k ≤ b * den * 100^k)

private theorem data_bounds : light h 1000 ∧ light c 40000 := by decide +kernel

private lemma weighted {p : List (List ℤ)} {b : ℤ} (hp : light p b)
    (hk : K ∈ Icc (6:ℝ) 7) (hi : k ∈ range 31) :
    |decode p K k| * R^k ≤ b := by
  have hd : (0:ℝ) < den := by norm_num [den]
  have h₁ := of_decide_eq_true (List.all_eq_true.mp hp k (List.mem_range.mpr (mem_range.mp hi)))
  have he : decode p K k = Edge.atZ (2*K-13) ((p[k]?.getD []).take 23) / den := by
    rw [decode,Edge.atZ_take,sum_div]
    exact sum_congr rfl fun j _ => by rw [coeff₂]; ring
  rw [he,abs_div,abs_of_pos hd,show R = 233/100 by norm_num,div_pow,div_mul_div_comm,
    div_le_iff₀ (by positivity),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (Edge.atZ_bound (parameter hk) _)
    (by positivity : (0:ℝ) ≤ 233^k)).trans ?_
  exact_mod_cast h₁

private lemma weight (hk : K ∈ Icc (6:ℝ) 7) (hi : k ∈ range 31) (hj : j ∈ range (k+1)) :
    |Family.w 46 K k j| ≤ 50 := by
  let v := (K-1)/((↑(46:ℕ):ℝ)-1)
  have hv : 0 ≤ v := by unfold v; push_cast; linarith only [hk.1]
  have ht : v+1 ≤ 17/15 := by unfold v; push_cast; linarith only [hk.2]
  have hu := pow_le_pow_left₀ (by positivity) ht k
  have hs : Family.w 46 K k j ≤ (v+1)^k := by
    rw [add_pow]
    simpa only [one_pow,mul_one,Family.w,v] using
      (single_le_sum (f := fun l => v^l * (1:ℝ)^(k-l) * k.choose l)
        (fun _ _ => by positivity) hj)
  have h₀ : 0 ≤ Family.w 46 K k j :=
    mul_nonneg (pow_nonneg hv _) (Nat.cast_nonneg _)
  rw [abs_of_nonneg h₀]
  exact (hs.trans hu).trans ((pow_le_pow_right₀ (by norm_num)
    (Nat.le_of_lt_succ (mem_range.mp hi))).trans (by norm_num))

private lemma shifted {v a b : ℝ} {f : ℕ → ℝ} (hd : d ≤ i)
    (hv : |v| * R^d ≤ a) (hf : |f (i-d)| * R^(i-d) ≤ b) :
    |v*shift d f i| * R^i ≤ a*b := by
  rw [shift,ite_eq_left hd,abs_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul hv hf (by positivity) ((by positivity :
    0 ≤ |v| * R^d).trans hv))
  rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hd]

private lemma absdiff {x y a b : ℝ} (hx : |x| * R^i ≤ a) (hy : |y| * R^i ≤ b) :
    |x-y| * R^i ≤ a+b := by
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
  rw [add_mul]
  exact add_le_add hx hy

private lemma absolute {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| * R^i ≤ b) :
    |x*y| * R^i ≤ a*b := by
  rw [abs_mul,mul_assoc]
  exact mul_le_mul hx hy (by positivity) ((abs_nonneg _).trans hx)

private lemma mixed (hi : 256 ≤ i) (hk : K ∈ Icc (6:ℝ) 7)
    (ha : k ∈ range 31) (hb : j ∈ range (k+1)) :
    |Family.w 46 K k j * ((K-1)*family.h K k*shift (k-j) (X (k+1) (j+1)) i -
      family.h K k*shift (k-j+1) (X (k+1) j) i -
      family.c K k*shift (k-j) (M (k+1) j) i)| * R^i ≤ 6/10^30 := by
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have hm : k+1 ≤ 31 := by omega
  have h₁ : |family.h K k| * R^k ≤ 1000 := by
    simpa only [family,Int.cast_ofNat] using weighted data_bounds.1 hk ha
  have h₂ : |family.c K k| * R^k ≤ 40000 := by
    simpa only [family,Int.cast_ofNat] using weighted data_bounds.2 hk ha
  have h₃ : |K-1| ≤ 6 := abs_le.mpr (by constructor <;> linarith only [hk.1,hk.2])
  have hp := pow_le_pow_right₀ (by norm_num : 1 ≤ R) (Nat.sub_le k j)
  have hv := (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans h₁
  have hw := (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans h₂
  have hq : |family.h K k| * R^(k-j+1) ≤ 3000 := by
    rw [pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hv (by norm_num : 0 ≤ R)).trans (by norm_num)
  have hX := shifted (show k-j ≤ i by omega) (absolute h₃ hv)
    (X_small hm (by omega : j+1 ≤ k+1) (by omega))
  have hY := shifted (show k-j+1 ≤ i by omega) hq (X_small hm (by omega : j ≤ k+1) (by omega))
  have hM := shifted (show k-j ≤ i by omega) hw (M_small hm (by omega : j ≤ k+1) (by omega))
  exact (absolute (weight hk ha hb) (absdiff (absdiff hX hY) hM)).trans (by norm_num)

private lemma sum_bound {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hk : k ≤ 31)
    (h : ∀ j ∈ range k, |f j| * R^i ≤ a) : |∑ j ∈ range k, f j| * R^i ≤ 31*a := by
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [sum_mul]
  apply (sum_le_sum h).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ha

private lemma ux_small (hi : 256 ≤ i) (hk : K ∈ Icc (6:ℝ) 7) :
    |uxCoeff K i| * R^i ≤ 1/10^26 := by
  have hl : |family.L K| ≤ 1 := by
    rw [abs_of_pos (L_pos hk)]; exact (L_bounds hk).2.le.trans (by norm_num)
  have h₀ := absdiff (absolute hl (G_small (show 224 ≤ i by omega)))
    (X_small (by decide : 0 ≤ 31) le_rfl (by omega))
  have h₁ := sum_bound (by norm_num : (0:ℝ) ≤ 31*(6/10^30)) (le_refl 31)
    (fun k ha => sum_bound (by norm_num) (mem_range.mp ha) (fun j hb => mixed hi hk ha hb))
  rw [uxCoeff]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
  rw [add_mul]
  exact (add_le_add h₀ h₁).trans (by norm_num)

theorem row (hi : 256 ≤ i) (hi' : i < 1152) (hk : K ∈ Icc (6:ℝ) 7) :
    |uxCoeff K i - tableCoeff K i| * (R^i + (i:ℝ)*R^(i-1)) ≤ (Charge.allowance i : ℝ)/10^23 := by
  have hn : uxTable.rows.length = 132 := by decide +kernel
  have ht : tableCoeff K i = 0 := by
    simp [tableCoeff,coeff₂,List.getElem?_eq_none (show uxTable.rows.length ≤ i by omega)]
  have ha : Charge.allowance i = 1 := by unfold Charge.allowance; split_ifs <;> omega
  have hc : (i:ℝ) ≤ 1152 := by exact_mod_cast hi'.le
  have hp : R^i + (i:ℝ)*R^(i-1) ≤ R^i * 500 := by
    rw [show R^i = R^(i-1)*R by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ R^(i-1) by positivity),
      show 0 ≤ R^(i-1) by positivity]
  rw [ht,sub_zero,ha,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (ux_small hi hk) (by norm_num : (0:ℝ) ≤ 500)).trans (by norm_num)

theorem covers : Replay.Covers 256 1152 := fun _ hi hi' _ hk => row hi hi' hk

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.High
