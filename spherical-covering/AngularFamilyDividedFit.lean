module

public import AngularFamilyValueHigh
public import AngularRootExpandFit
import all AngularFamilyHigh
import all AngularFamilyValueHigh

/-! Truncate the middle-band formulas in the original x variable. The
factor x−r stays outside each moment until after truncation, so its
cancellation is valid however close the two nodes are. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
open AngularBands Exterior Exterior.Diagonal Exterior.C14 Finset
open Set (Icc)
local notation "A" => Icc (6:ℝ) 7
local notation "I" => Icc (-3.5:ℝ) 3.5
local notation "R" => Icc (0:ℝ) 2.33
variable {K x r : ℝ} {k j : ℕ}

/-- A common signed basis for both the exact and the finite formulas. -/
def termU (K r : ℝ) (k j : ℕ) (x : ℝ) (m : ℕ → ℕ → ℝ) :=
  let w := Family.w 46 K k j
  w*(K-1)*family.h K k*r^(k-j)*m (k+1) (j+1) -
    w*family.h K k*r^(k-j+1)*m (k+1) j -
    w*family.c K k*r^(k-j)*((x-r)*m (k+1) j)

def termV (K r : ℝ) (k j : ℕ) (x : ℝ) (m : ℕ → ℕ → ℝ) :=
  let w := Family.w 46 K k j
  w*family.c K k*r^(k-j)*m (k+1) (j+1) - w*family.B K k*r^(k-j)*m k j +
    theta*(w*family.c K k*r^(k-j)*((x-r)*m (k+1) j))

def polynomial (x : ℝ) (m j : ℕ) := series 46 m j 1122 x

def U (K r x : ℝ) :=
  family.L K*C16.Gseries 46 1122 x - series 46 0 0 1122 x +
    ∑ k ∈ range 31, ∑ j ∈ range (k+1), termU K r k j x (polynomial x)

def V (K r x : ℝ) :=
  ∑ k ∈ range 31, ∑ j ∈ range (k+1), termV K r k j x (polynomial x)

private lemma rawU (K r : ℝ) : family.rawU 46 K r = fun x =>
    family.L K*angularG₀ 46 x - angularM 46 x +
      ∑ k ∈ range 31, ∑ j ∈ range (k+1), termU K r k j x (moment 46 x) := by
  funext x
  rw [family.rawU_eq_sum,add_right_inj]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  simp only [termU,pow_succ]
  ring

private lemma rawV (K r : ℝ) : family.rawV 46 K r = fun x =>
    ∑ k ∈ range 31, ∑ j ∈ range (k+1), termV K r k j x (moment 46 x) := by
  funext x
  rw [family.rawV_eq_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  simp only [termV,pow_succ]
  ring

private lemma scaled {d : ℕ} {w c a : ℝ} (hr : r ∈ R) (hd : d ≤ k)
    (hw : |w| ≤ a) (hc : |c| * 2.33^k ≤ 40000) : |w*c*r^d| ≤ a*40000 := by
  rw [mul_assoc,abs_mul,abs_mul,abs_pow,abs_of_nonneg hr.1]
  have hp := (pow_le_pow_left₀ hr.1 hr.2 d).trans (pow_le_pow_right₀ (by norm_num) hd)
  exact mul_le_mul hw ((mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans hc)
    (mul_nonneg (abs_nonneg _) (pow_nonneg hr.1 _)) ((abs_nonneg _).trans hw)

private lemma terms (hk : K ∈ A) (hr : r ∈ R) (hx : x ∈ I) (hne : x ≠ r)
    (ha : k ∈ range 31) (hb : j ∈ range (k+1)) :
    Fit r x (fun y => termU K r k j y (moment 46 y))
      (fun y => termU K r k j y (polynomial y)) (1/10^90) ∧
    Fit r x (fun y => termV K r k j y (moment 46 y))
      (fun y => termV K r k j y (polynomial y)) (1/10^90) := by
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have hr' : r ∈ I := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hs : |x-r| ≤ 7 := abs_le.mpr (by constructor <;> linarith [hr.1,hr.2,hx.1,hx.2])
  have hm (m l : ℕ) (hm : m ≤ 33) (hl : l ≤ m) : Fit r x (fun y => moment 46 y m l)
      (fun y => polynomial y m l) (1/10^100) := middle_divided hm hl hr' hx hne
  have h₁ : |family.h K k| * 2.33^k ≤ 40000 := by
    have h₀ := High.weighted High.data_bounds.1 hk ha
    exact h₀.trans (by norm_num)
  have h₂ : |family.c K k| * 2.33^k ≤ 40000 := by
    simpa only [family,Int.cast_ofNat] using High.weighted High.data_bounds.2 hk ha
  have h₃ : |family.B K k| * 2.33^k ≤ 40000 := by
    have h₀ := High.weighted High.light_B hk ha
    exact h₀.trans (by norm_num)
  have hw := High.weight hk ha hb
  have hw' : |Family.w 46 K k j*(K-1)| ≤ 300 := by
    rw [abs_mul]
    exact (mul_le_mul hw (show |K-1| ≤ 6 from abs_le.mpr (by constructor <;>
      linarith only [hk.1,hk.2])) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hv := scaled hr (Nat.sub_le k j) hw' h₁
  have hc := scaled hr (Nat.sub_le k j) hw h₂
  have hB := scaled hr (Nat.sub_le k j) hw h₃
  have hh : |Family.w 46 K k j*family.h K k*r^(k-j+1)| ≤ 5000000 := by
    rw [pow_succ,← mul_assoc,abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_mul (scaled hr (Nat.sub_le k j) hw h₁) hr.2 hr.1 (by norm_num)).trans
      (by norm_num)
  have hy := hm (k+1) (j+1) (by omega) (by omega)
  have hz := hm (k+1) j (by omega) (by omega)
  have hc' := (hz.shift hs).scale hne (Family.w 46 K k j*family.c K k*r^(k-j))
  constructor
  · apply (((hy.scale hne (Family.w 46 K k j*(K-1)*family.h K k*r^(k-j))).sub
      (hz.scale hne (Family.w 46 K k j*family.h K k*r^(k-j+1))) hne).sub hc' hne).mono
    linarith only [hv,hh,hc]
  apply (((hy.scale hne (Family.w 46 K k j*family.c K k*r^(k-j))).sub
    ((hm k j (by omega) (by omega)).scale hne (Family.w 46 K k j*family.B K k*r^(k-j))) hne).add_scale
      hc' hne theta).mono
  rw [abs_of_nonneg (show 0 ≤ theta by norm_num [theta]),theta]
  linarith only [hc,hB]

private lemma aggregate {f g : ℕ → ℕ → ℝ → ℝ} (hne : x ≠ r)
    (h : ∀ k ∈ range 31, ∀ j ∈ range (k+1), Fit r x (f k j) (g k j) (1/10^90)) :
    Fit r x (fun y => ∑ k ∈ range 31, ∑ j ∈ range (k+1), f k j y)
      (fun y => ∑ k ∈ range 31, ∑ j ∈ range (k+1), g k j y) (1/10^85) := by
  apply (Fit.sum (fun k hk => Fit.sum (h k hk) hne) hne).mono
  refine le_trans (b := ∑ _k ∈ range 31, (31:ℝ)*(1/10^90)) (sum_le_sum ?_) (by norm_num)
  intro k hk
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mem_range.mp hk) (by norm_num)

/-- Uniform up to the moving diagonal, without dividing an absolute
numerator error by a small displacement. -/
theorem taylor_fit (hk : K ∈ A) (hr : r ∈ R) (hx : x ∈ I) (hne : x ≠ r) :
    Fit r x (family.rawU 46 K r) (U K r) (1/10^80) ∧
    Fit r x (family.rawV 46 K r) (V K r) (1/10^80) := by
  have hr' : r ∈ I := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hg : Fit r x (angularG₀ 46) (C16.Gseries 46 1122) (1/10^100) := guide_divided hx hr' hne
  have hm : Fit r x (angularM 46) (series 46 0 0 1122) (1/10^100) := by
    rw [show angularM 46 = fun y => moment 46 y 0 0 by funext y; exact (base _ _).symm]
    exact middle_divided (by decide) (by decide) hr' hx hne
  have hu := aggregate hne (fun _ ha _ hb => (terms hk hr hx hne ha hb).1)
  have hv := aggregate hne (fun _ ha _ hb => (terms hk hr hx hne ha hb).2)
  rw [rawU,rawV]
  refine ⟨?_,hv.mono (by norm_num)⟩
  have h := ((hg.scale hne (family.L K)).sub hm hne).add_scale hu hne 1
  simp only [abs_one,one_mul] at h
  apply h.mono
  rw [abs_of_pos (L_pos hk)]
  linarith only [(L_bounds hk).2]

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
