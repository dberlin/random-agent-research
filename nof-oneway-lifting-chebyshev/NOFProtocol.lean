module

public import NOFShift
public import NOFConstants

@[expose] public section
noncomputable section
open Finset
namespace NOF.Dual

variable {Y X A I : Type} [Fintype Y] [Fintype X] {f : Task Y X} (d : Dual f)
variable {k L c : ℕ} {D V : ℝ}

def score (W : X → Board k A → ℝ) (out : Y → Board k A → Bool) (z : Board k A) :=
  (∑ y, d.ψ y) + ∑ x, (W x z * (∑ y, d.μ x y * hit (out y z) (f.bit y x)) - 1/32 * d.M x)

theorem total_charge (W : X → Board k A → ℝ) (p : Broadcast Y A k c) (z : Board k A) :
    (∑ t, d.charge (p.cell t) (p.reply t) W z) = d.score W p.out z := by
  unfold charge score
  rw [sum_add_distrib]
  congr 1
  · rw [sum_comm]; simp [Broadcast.cell,mul_ite]
  · rw [sum_comm]; apply sum_congr rfl; intro x _
    rw [sum_sub_distrib,← mul_sum,← mul_sum]
    unfold gain raw M
    rw [sum_comm, sum_comm (f := fun t y => d.μ x y * p.cell t y z)]
    simp [Broadcast.cell,Broadcast.out,mul_ite,ite_mul]

variable [Fintype A]

theorem deterministic_bound (hk : 0 < k) (P : Parameters V D L) (m : Law (Board k A))
    (W : X → Board k A → ℝ) (hw : ∀ x z, 0 ≤ W x z)
    (hd : ∀ x T, Cylinder T → |m.E (fun z => W x z * T z) - m.E T| ≤ D)
    (p : Broadcast Y A k c) :
    m.E (d.score W p.out) ≤ 2^c * (1 + d.mass * (1/(12*V))) := by
  rw [← funext (d.total_charge W p), Law.sumE]
  have h := sum_le_sum (s := univ) fun t _ => d.charge_bound (p.cell t) (p.reply t) P
    (p.cylinder hk t) m W hw hd
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using h

theorem public_bound (hk : 0 < k) (P : Parameters V D L) (m : Law (Board k A))
    (W : X → Board k A → ℝ) (hw : ∀ x z, 0 ≤ W x z)
    (hd : ∀ x T, Cylinder T → |m.E (fun z => W x z * T z) - m.E T| ≤ D)
    (g : Board k A → X) (support : ∀ x z, W x z ≠ 0 → g z = x)
    (h : Players (f.lift g) (1/6) c) :
    d.value (1/4) + d.mass / 24 ≤ 2^c * (1 + d.mass * (1/(12*V))) := by
  obtain ⟨I,i,e,π,good⟩ := h
  have ub := e.upper (fun i => d.deterministic_bound hk P m W hw hd (π i))
  rw [Law.commute] at ub
  let bound := fun z => (∑ y, d.ψ y) + ∑ x, (W x z * (5/6 * d.M x) - 1/32 * d.M x)
  have hb (z : Board k A) : bound z ≤ e.E (fun i => d.score W (π i).out z) := by
    unfold bound score
    rw [Law.add,Law.const,Law.sumE]
    apply add_le_add_right
    apply sum_le_sum; intro x _
    rw [Law.sub,Law.const,Law.scale,Law.sumE]
    by_cases wx : W x z = 0
    · simp [wx]
    refine sub_le_sub ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ (hw x z)
    rw [M,mul_sum]
    apply sum_le_sum; intro y _
    rw [Law.scale, mul_comm (5/6)]
    cases hh : f.dom y x with
    | false => simp [d.off x y hh]
    | true =>
      apply mul_le_mul_of_nonneg_left _ (d.pos x y)
      have hx := support x z wx
      subst x
      have hg := good y z hh
      rw [show (1:ℝ)-1/6=5/6 by norm_num] at hg
      exact hg
  refine le_trans ?_ ((m.mono hb).trans ub)
  unfold bound
  rw [Law.add,Law.const,Law.sumE]
  have hx (x : X) : 3/4 * d.M x + d.M x / 24 ≤
      m.E (fun z => W x z * (5/6 * d.M x) - 1/32 * d.M x) := by
    have he := (abs_le.mp (hd x (fun _ => 1) cylinder_one)).1
    simp only [mul_one, Law.const] at he
    have hh : 1 - 1/80 ≤ m.E (W x) := by linarith [P.small]
    rw [Law.sub,Law.const]
    simp_rw [mul_comm (W x _) (5/6 * d.M x)]
    rw [Law.scale]
    linarith [mul_le_mul_of_nonneg_right hh (d.M_nn x)]
  have ht := sum_le_sum (s := univ) fun x _ => hx x
  rw [sum_add_distrib,← mul_sum,← sum_div] at ht
  change (∑ y, d.ψ y) + (1 - 1/4) * (∑ x, d.M x) + (∑ x, d.M x) / 24 ≤ _
  linarith only [ht]

end NOF.Dual
