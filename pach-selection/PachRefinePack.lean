module

public import PachRefineStableData
public import PachRefineBary
public import PachRefinePayment

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix WithLp
variable {d : ℕ} {Ω : Type} [Fintype Ω] {X : Ω → Fin d → ℝ} {p : Ω → ℝ} {r : ℝ}

structure Pack (X : Ω → Fin d → ℝ) (p : Ω → ℝ) (r : ℝ) extends Stable X p r where
  mask : ∀ l, LocalMask (ν l) X ((d:ℝ)^12)

lemma pack_exists (S : Stable X p r) (hd : 0 < d) : Nonempty (Pack X p r) := by
  exact ⟨⟨S,fun l => Classical.choice (local_mask X (S.nn l) (by positivity))⟩⟩

namespace Pack
variable (P : Pack X p r)

def q (l : P.I) (j : Ω) := P.ν l j * (P.mask l).w j

def y (l : P.I) := bary (P.q l) X

def Q (l : P.I) := frameMoment (P.q l) X

lemma q_le (l : P.I) (j : Ω) : P.q l j ≤ P.ν l j :=
  mul_le_of_le_one_right (P.nn l j) ((P.mask l).box j).2

lemma q_nn (l : P.I) (j : Ω) : 0 ≤ P.q l j := mul_nonneg (P.nn l j) ((P.mask l).box j).1

lemma q_sub (l : P.I) : ∑ j, P.q l j ≤ 1 := (sum_le_sum fun j _ => P.q_le l j).trans_eq (P.total l)

lemma q_loss (hd : 0 < d) (l : P.I) : 1-∑ j, P.q l j ≤ 1/(d:ℝ)^11 := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := (P.mask l).deficit
  rw [Fintype.card_fin] at h
  simp only [mul_sub,mul_one,sum_sub_distrib,P.total] at h
  apply le_of_mul_le_mul_left _ (pow_pos dp 12)
  rw [show (d:ℝ)^12*(1/(d:ℝ)^11) = d by field_simp]
  rw [mul_sub,mul_one]
  exact h

lemma center_active (l : P.I) : ∃ j, 0 < P.ν l j := by
  by_contra! h
  have le := sum_nonpos (s:=univ) fun j _ => h j
  rw [P.total] at le
  exact one_pos.not_ge le

lemma center_norm (hr : r ≤ 1) (unit : ∀ j, ‖toLp 2 (X j)‖ = 1) (l : P.I) : ‖P.A l‖ ≤ 2 := by
  obtain ⟨j,hj⟩ := P.center_active l
  have h := P.support l j hj
  have t := norm_sub_le (toLp 2 (X j)) (toLp 2 (X j)-P.A l)
  rw [sub_sub_cancel,unit] at t
  linarith only [t,h,hr]

lemma near (l : P.I) (j : Ω) (hj : 0 < P.ν l j) (k : Ω) (hk : 0 < P.q l k) :
    ‖toLp 2 (X j)-toLp 2 (X k)‖ ≤ 2*r := by
  rw [← dist_eq_norm,two_mul]
  refine (dist_triangle _ (P.A l) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm]; exact P.support l j hj
  rw [dist_comm,dist_eq_norm]
  exact P.support l k (hk.trans_le (P.q_le l k))

lemma Q_trace (unit : ∀ j, ‖toLp 2 (X j)‖ = 1) (l : P.I) : (P.Q l).trace = ∑ j, P.q l j := by
  have u (j : Ω) : X j ⬝ᵥ X j = 1 := by
    have h : ‖toLp 2 (X j)‖^2 = 1 := by rw [unit,one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa only [ofLp_toLp,sq,dotProduct] using h
  simp only [Q,frameMoment,trace_sum,trace_smul,trace_vecMulVec,u,smul_eq_mul,mul_one]

lemma loss_small (hd : 2 ≤ (d:ℝ)) (hr : 2 ≤ r*d) :
    1/(d:ℝ)^11 ≤ 1/(d:ℝ)^10 ∧ 1/(d:ℝ)^10 ≤ r^2 := by
  have dp : 0 < (d:ℝ) := by linarith
  have h : 1 ≤ (d:ℝ) := by linarith
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h (by decide))
  refine le_trans (one_div_le_one_div_of_le (by positivity : 0 < (d:ℝ)^2)
    (pow_le_pow_right₀ h (by decide : 2 ≤ (10:ℕ)))) ?_
  rw [div_le_iff₀ (by positivity),← mul_pow]
  nlinarith only [hr]

attribute [local instance] Stable.fin Stable.ne

lemma L_sub (hs : ∑ j, p j = 1) : ∑ l, P.L l ≤ 1 := by
  have h := sum_le_sum (s:=univ) fun j _ => P.dom j
  rw [sum_comm,hs] at h
  simpa only [← mul_sum,P.total,mul_one] using h

lemma trace_short (hd : 2 ≤ (d:ℝ)) (hs : ∑ j, p j = 1)
    (unit : ∀ j, ‖toLp 2 (X j)‖ = 1) :
    1-2/(d:ℝ)^10 ≤ (∑ l, P.L l • P.Q l).trace := by
  have dp : 0 < d := by exact_mod_cast (by linarith : 0 < (d:ℝ))
  have h (l : P.I) : P.L l*(1-1/(d:ℝ)^11) ≤ P.L l*(P.Q l).trace := by
    rw [P.Q_trace unit]
    exact mul_le_mul_of_nonneg_left (by linarith only [P.q_loss dp l]) (P.lnn l)
  rw [trace_sum]
  simp only [trace_smul,smul_eq_mul]
  refine le_trans ?_ (sum_le_sum fun l _ => h l)
  rw [← sum_mul]
  have step : 1/(d:ℝ)^11 ≤ 1/(d:ℝ)^10 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  rw [show 2/(d:ℝ)^10 = 1/(d:ℝ)^10 + 1/(d:ℝ)^10 by ring]
  linarith only [P.kept,step,mul_le_mul_of_nonneg_right (P.L_sub hs) (show 0 ≤ 1/(d:ℝ)^11 by positivity)]

lemma y_mass (hd : 2 ≤ (d:ℝ)) (hr : 2 ≤ r*d) (hs : ∑ j, p j = 1)
    (unit : ∀ j, ‖toLp 2 (X j)‖ = 1) :
    1-10*(4*r)^2 ≤ ∑ l, P.L l*(P.y l ⬝ᵥ P.y l) := by
  have dp : 0 < d := by exact_mod_cast (by linarith : 0 < (d:ℝ))
  obtain ⟨le,small⟩ := loss_small hd hr
  have h (l : P.I) : 1-6*r^2 ≤ P.y l ⬝ᵥ P.y l := by
    obtain ⟨j,pos⟩ := P.center_active l
    exact bary_norm (P.q_nn l) (P.q_sub l) ((P.q_loss dp l).trans (le.trans small))
      unit (unit j) (P.near l j pos)
  refine le_trans ?_ (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h l) (P.lnn l))
  rw [← sum_mul]
  linarith only [small,P.kept,mul_le_mul_of_nonneg_right (P.L_sub hs) (sq_nonneg r),sq_nonneg r]

end Pack
end PachSelection.Refine
