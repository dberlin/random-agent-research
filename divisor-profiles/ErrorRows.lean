module
public import ErrorMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DivisorProfiles.Error
open Finset
noncomputable section
variable {n l s t : ℕ} {A P : Finset ℕ} {C γ ρ : ℝ}

/-- The fixed slack is independent of the profile, shift and base. -/
structure Regime (P : Finset ℕ) (n l s t : ℕ) (C γ ρ : ℝ) : Prop where
  band : Band P n l
  pos : 0 < C
  gap : 0 < γ
  rho : 0 < ρ ∧ ρ < 1
  first : 16*C*(mass P + mass P^2) ≤ γ^2*n
  second : 16*C*(1+mass P) ≤ γ*n
  slack : ρ*(1+mass P)^2 + (3+4*mass P)*(2*γ) ≤ mass P + mass P^2
  rate : (2^s)^2 ≤ n
  steps : t ≤ n
  fit : (2^(2*l))^t ≤ 2^n

private theorem analytic {n L M H R : ℝ} (hn : 0 < n) (hl : 0 < L) (hH : 0 ≤ H) (hr : 0 < R)
    (hc : 0 < C) (hg : 0 < γ) (first : 16*C*(H+H^2) ≤ γ^2*n)
    (second : 16*C*(1+H) ≤ γ*n) (rate : R^2 ≤ n) (dense : M ≤ C*n^2*L) :
    (H+H^2)/n^4 * (16*M*L) ≤ (γ*L*(1/R))^2 ∧ 8*M*(2*((1+H)/n^4)) ≤ γ*L/n := by
  constructor
  · calc
      _ ≤ (H+H^2)/n^4 * (16*(C*n^2*L)*L) := by gcongr
      _ = (16*C*(H+H^2))*L^2/n^2 := by field_simp
      _ ≤ (γ^2*n)*L^2/n^2 := by gcongr
      _ = (γ*L)^2/n := by field_simp
      _ ≤ (γ*L)^2/R^2 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) rate
      _ = _ := by ring
  · calc
      _ ≤ 8*(C*n^2*L)*(2*((1+H)/n^4)) := by gcongr
      _ = (16*C*(1+H))*L/n^2 := by field_simp; ring
      _ ≤ (γ*n)*L/n^2 := by gcongr
      _ = _ := by field_simp

theorem exceptional (r : Regime P n l s t C γ ρ) (j : ℕ)
    (hA : A ⊆ range (2^(2*(2*l)))) (dense : (2:ℝ)^(2*(2*l)) ≤ C*n^2*A.card)
    (Y : Finset ℕ) (hy : ∀ c ∈ Y, c < 2^n)
    (few : ∀ c ∈ Y, ((errors P A j c).card:ℝ) ≤ ρ*A.card) :
    (Y.card:ℝ) ≤ 2*(2:ℝ)^n*(1/2^s)^t := by
  have hc := r.pos; have hg := r.gap; have hn := r.band.pos
  have ha : 0 < (A.card:ℝ) := by
    by_contra! e
    have z := le_antisymm e (Nat.cast_nonneg A.card)
    rw [z,mul_zero] at dense; exact (by positivity : (0:ℝ) < 2^(2*(2*l))).not_ge dense
  have hm := mass_nonneg P
  obtain ⟨f,g⟩ := analytic (by positivity : (0:ℝ) < n) ha hm (by positivity : (0:ℝ) < 2^s)
    hc hg r.first r.second (by exact_mod_cast r.rate) dense
  let w := score A j
  have mean : (∑ i ∈ moduli P, (∑ a ∈ range i, w i a)/i) ≤ γ*A.card*(1/(2:ℝ)^s) :=
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) ((mean_sq r.band hA j).trans f)
  have cross (i) (hi : i ∈ moduli P) (c : ℕ) :
      (∑ d ∈ moduli P with ¬i.Coprime d, w d (c%d)) ≤ γ*A.card/(n:ℝ) := by
    apply le_trans _ g
    apply le_trans _ (mul_le_mul_of_nonneg_left (collision r.band hi) (by positivity))
    rw [mass,mul_sum]
    apply sum_le_sum; intro d hd
    have hd' := (mem_filter.mp hd).1
    have dp := (r.band.all d hd').1
    rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity),mul_comm]
    unfold w; rw [score_eq]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using amp_bound r.band (Nat.pow_le_pow_right
      (by decide) (show 2*l ≤ 2*(2*l) by omega)) hA j (c%d) hd'
  have large (c) (hy : c ∈ Y) : γ*A.card + (t:ℝ)*(γ*A.card/(n:ℝ)) ≤ ∑ d ∈ moduli P, w d (c%d) := by
    have e : (t:ℝ)*(γ*A.card/(n:ℝ)) ≤ γ*A.card := by
      apply le_trans (mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ n by exact_mod_cast r.steps) (by positivity))
      rw [mul_div_cancel₀ _ (by positivity)]
    have z : (∑ d ∈ moduli P, w d (c%d)) = total P A j c := by simp only [total,w,score,Nat.mod_mod]
    rw [z]
    apply (add_le_add le_rfl e).trans
    apply le_of_mul_le_mul_left _ (show 0 < 3+4*mass P by positivity)
    linarith only [error_bound r.band A j c,mul_le_mul_of_nonneg_left (few c hy) (sq_nonneg (1+mass P)),
      mul_le_mul_of_nonneg_right r.slack ha.le]
  have cap (d) (hd : d ∈ moduli P) := And.intro (r.band.all d hd).1 (r.band.all d hd).2.2.1
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using sample (d := id) (w := w) (U := moduli P)
    (by positivity : 0 < γ*A.card) (by positivity : 0 ≤ γ*A.card/(n:ℝ)) (by positivity : (0:ℝ) ≤ 1/2^s)
    cap (fun _ _ _ => score_pos _ _ _ _) mean cross r.fit Y hy large

#print axioms exceptional
end
end DivisorProfiles.Error
