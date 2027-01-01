module

public import PachRefineMomentPerm

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset
variable {d : ℕ} {D : Mat d} {c : ℝ} {p : Equiv.Perm (Fin d) → ℝ}

lemma weighted_positive {ι : Type*} [Fintype ι] {w v : ι → ℝ}
    (nn : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (vp : ∀ i, 0 < v i) : 0 < ∑ i, w i*v i := by
  have hit : ∃ i, 0 < w i := by
    by_contra! neg
    have zero := sum_nonpos (s := univ) (fun i _ => neg i)
    exact zero_lt_one.not_ge (mass.symm.le.trans zero)
  obtain ⟨i,positive⟩ := hit
  exact (mul_pos positive (vp i)).trans_le (single_le_sum (f := fun j => w j*v j)
    (fun j _ => mul_nonneg (nn j) (vp j).le) (mem_univ i))

lemma weighted_log {ι : Type*} [Fintype ι] {w v : ι → ℝ} {a : ℝ}
    (nn : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (vp : ∀ i, 0 < v i)
    (cap : (∑ i, w i*v i) ≤ a) : (∑ i, w i*log (v i)) ≤ log a := by
  have ap := (weighted_positive nn mass vp).trans_le cap
  have one (i) : w i*(log (v i)-log a) ≤ w i*v i/a-w i := by
    rw [← log_div (vp i).ne' ap.ne',mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (vp i) ap))
      (nn i)).trans_eq (by ring)
  have sum := sum_le_sum (s := univ) fun i _ => one i
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div,mass,one_mul] at sum
  linarith only [sum,(div_le_one ap).mpr cap]

def charge (lam : ℝ) (low : Finset (Fin d)) (i : Fin d) (z : ℝ) :=
  if i ∈ low then z else 1+lam*z

lemma charge_pos {lam z : ℝ} (lp : 0 < lam) (zp : 0 < z) (low : Finset (Fin d)) (i : Fin d) :
    0 < charge lam low i z := by unfold charge; split <;> positivity

lemma PermLaw.prices (law : PermLaw D c p) (cp : 0 < c) {z a : Vec d} (zp : ∀ j, 0 < z j)
    (cap : ∀ i, ∑ j, D i j*z j ≤ a i) {lam : ℝ} (lp : 0 < lam) (low : Finset (Fin d)) :
    ∑ σ, p σ * (∑ i, log (charge lam low i (c*z (σ i)))) ≤ ∑ i, log (charge lam low i (a i)) := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => weighted_log law.nn law.mass
    (fun σ => charge_pos lp (mul_pos cp (zp (σ i))) low i) ?_
  have dom := (law.dom i z fun j => (zp j).le).trans (cap i)
  have sum : (∑ σ, p σ*(c*z (σ i))) ≤ a i := by
    rw [Finset.mul_sum] at dom
    exact (sum_congr rfl fun σ _ => mul_left_comm (p σ) c (z (σ i))).le.trans dom
  by_cases hi : i ∈ low
  · simp only [charge,ite_eq_left hi]
    exact sum
  have eq (σ : Equiv.Perm (Fin d)) : p σ*(1+lam*(c*z (σ i))) =
      p σ+lam*(p σ*(c*z (σ i))) := by ring
  simp only [charge,ite_eq_right hi,eq,sum_add_distrib,law.mass,← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left sum lp.le)

end PachSelection.Refine
