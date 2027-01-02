module

public import AngularFamilyValueCoeffs
public import AngularFamilyDot
public import AngularFamilyMoments
import all AngularFamilyDot
import all AngularRootIntegerDot

/-! A common integer row budget for the value and balance channels.
Rows are compared before evaluating z. Their weights pay both powers
of the axis speed in the total derivatives, as in `FitsJet`. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.JetCharge
open Finset IntegerMatrix Power
open Set (Icc)

/-- In units of 10⁻²⁴. The larger allowances around the first discarded
radial powers cover both the degree-136 and degree-139 tables. -/
def allowance (i : ℕ) : ℕ :=
  if i < 56 then 7000 else if i < 130 then 3500 else if i < 135 then 13000
  else if i < 137 then 85000 else if i < 152 then 550000 / 2^(i-137) else 10

private def budget : ℕ → ℕ
  | 0 => 0
  | n+1 => budget n + allowance n

set_option maxRecDepth 10000 in
private lemma budget_le : budget 1153 ≤ 2000000 := by decide +kernel

private lemma total {n : ℕ} (hn : n ≤ 1153) :
    (∑ i ∈ range n, (allowance i : ℝ)) ≤ 2000000 := by
  have e (m : ℕ) : (∑ i ∈ range m, allowance i) = budget m := by
    induction m with
    | zero => simp [budget]
    | succ m ih => rw [sum_range_succ,ih,budget]
  have h := sum_le_sum_of_subset (f := allowance) (range_mono hn)
  rw [e 1153] at h
  exact_mod_cast h.trans budget_le

/-- All parameters are integer, including the dyadic lift of the target. -/
def check (bits i : ℕ) (scale cost : ℤ) : Bool :=
  decide (0 < scale ∧ cost * 233^i * (1+(i:ℤ)^2) * 10^24 ≤
    (allowance i : ℤ) * 100^i * (2^bits * scale))

def target (p : ResidualTable) (i a : ℕ) : ℤ :=
  if a < p.dz+1 then ((p.rows[i]?.getD [])[a]?.getD 0) else 0

def scale (bits b : ℕ) : ℤ := denominator * 2^(b-bits)

def cost (p : ResidualTable) (bits b i : ℕ) (u : Dot.Acc) : ℤ :=
  Edge.mass (axpy (-scale bits b) ((p.rows[i]?.getD []).take (p.dz+1)) u.mid) + u.err

def test (p : ResidualTable) (bits b i : ℕ) (u : Dot.Acc) : Bool :=
  check bits i (scale bits b) (cost p bits b i u)

def Enclosed (p : ResidualTable) (bits i : ℕ) (f : ℕ → ℝ) (t e : ℤ) : Prop :=
  (∑ a ∈ range 54, |(2^bits * (t:ℝ)) * f a - (t:ℝ)*target p i a|) ≤ (e:ℝ)

def Certified (p : ResidualTable) (bits i : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ t e, Enclosed p bits i f t e ∧ check bits i t e = true

variable {p : ResidualTable} {bits b i n : ℕ} {u : Dot.Acc} {f : ℕ → ℝ}

theorem certified (hb : bits ≤ b) (hu : Dot.Acc.Controls u b f)
    (hc : test p bits b i u = true) : Certified p bits i f := by
  refine ⟨scale bits b,cost p bits b i u,?_,hc⟩
  let v := (p.rows[i]?.getD []).take (p.dz+1)
  have hv (a : ℕ) : v[a]?.getD 0 = target p i a := by
    unfold v
    rw [List.getElem?_take,target]
    split <;> rfl
  have he : (2:ℝ)^bits * scale bits b = 2^b * (denominator:ℝ) := by
    rw [scale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_left_comm,← pow_add,
      Nat.add_sub_of_le hb,mul_comm]
  unfold Enclosed cost
  rw [Int.cast_add]
  refine le_trans ?_ (add_le_add (Dot.mass_bound (axpy (-scale bits b) v u.mid) 54) hu)
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [he,axpy_eq,hv,Int.cast_add,Int.cast_mul,Int.cast_neg]
  apply le_trans _ (abs_add_le _ _)
  apply le_of_eq
  congr 1
  ring

private lemma table_eq (hz : p.dz < 54) (hd : p.denominator = 2^bits) (K : ℝ) (i : ℕ) :
    p.radialCoeff K i = ∑ a ∈ range 54, (target p i a : ℝ) / 2^bits * (2*K-13)^a := by
  rw [ResidualTable.radialCoeff,← sum_subset (range_mono (show p.dz+1 ≤ 54 from hz))
    (f := fun a => (target p i a : ℝ) / 2^bits * (2*K-13)^a) (by
      intro a _ ha
      simp [target,mt mem_range.mpr ha])]
  refine sum_congr rfl fun a ha => ?_
  rw [target,ite_eq_left (mem_range.mp ha),coeff₂,hd,Int.cast_pow,Int.cast_ofNat]

private lemma weighted {t e : ℤ} (hc : check bits i t e = true) :
    (e:ℝ)*2.33^i*(1+(i:ℝ)^2) ≤ (allowance i : ℝ) / 10^24 * (2^bits * t) := by
  obtain ⟨_,h⟩ := of_decide_eq_true hc
  have h' : (e:ℝ)*233^i*(1+(i:ℝ)^2)*10^24 ≤
      (allowance i : ℝ)*100^i*(2^bits*t) := by exact_mod_cast h
  rw [show (2.33:ℝ) = 233/100 by norm_num,div_pow,← mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith only [h']

theorem row (hz : p.dz < 54) (hd : p.denominator = 2^bits)
    {K x : ℝ} (hk : K ∈ Icc (6:ℝ) 7) (hx : x = ∑ a ∈ range 54, f a*(2*K-13)^a)
    (hs : Certified p bits i f) :
    |x-p.radialCoeff K i| * 2.33^i * (1+(i:ℝ)^2) ≤ (allowance i : ℝ) / 10^24 := by
  obtain ⟨t,e,he,hc⟩ := hs
  have ht : 0 < (t:ℝ) := by exact_mod_cast (of_decide_eq_true hc).1
  have hp : 0 < 2^bits * (t:ℝ) := by positivity
  have hK : |2*K-13| ≤ 1 := abs_le.mpr (parameter hk)
  have h : 2^bits * (t:ℝ) * |x-p.radialCoeff K i| ≤ e := by
    rw [← abs_of_pos hp,← abs_mul,hx,table_eq hz hd,← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => ?_).trans he)
    rw [show 2^bits * (t:ℝ) * (f a * (2*K-13)^a - (target p i a : ℝ) / 2^bits * (2*K-13)^a) =
        (2^bits * (t:ℝ) * f a - (t:ℝ)*target p i a) * (2*K-13)^a by field_simp,
      abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hK)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_comm _ (2^bits * (t:ℝ)),← mul_assoc,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (by positivity)).trans (weighted hc)

theorem charge {F : ℝ → ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    (hn : n ≤ 1153) (hz : p.dz < 54) (hd : p.denominator = 2^bits)
    (he : ∀ K i, F K i = ∑ j ∈ range 54, a i j * (2*K-13)^j)
    (hs : ∀ i < n, Certified p bits i (a i)) : ∀ K ∈ Icc (6:ℝ) 7,
    (∑ i ∈ range n, |F K i-p.radialCoeff K i| * 2.33^i * (1+(i:ℝ)^2)) ≤ 2e-18 := by
  intro K hk
  refine le_trans (b := ∑ i ∈ range n, (allowance i : ℝ)/10^24) (sum_le_sum ?_) ?_
  · exact fun i hi => row hz hd hk (he K i) (hs i (mem_range.mp hi))
  rw [← sum_div,div_le_iff₀ (by norm_num)]
  exact (total hn).trans (by norm_num)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.JetCharge
