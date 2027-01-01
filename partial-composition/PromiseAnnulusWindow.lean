module

public import PromiseAnnulusDirichlet

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {N L : ℕ}

def offset (L : ℕ) (k : ℤ) (j : ℕ) := (j:ℤ)+k+1-4*L

def passes (L : ℕ) (k : ℤ) (j : ℕ) := 0 ≤ -offset L k j ∧ -offset L k j < 6*L

def multiplier (L : ℕ) (k : ℤ) : ℝ :=
  (∑ j ∈ Finset.range (2*L), if passes L k j then (1:ℝ) else 0)/(2*L)

lemma multiplier_range (p : 0 < L) (k : ℤ) : multiplier L k ∈ Set.Icc (0:ℝ) 1 := by
  unfold multiplier
  refine ⟨div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ ∑ _j ∈ Finset.range (2*L), (1:ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by simp

lemma flat (p : 0 < L) {k : ℤ} (small : |k| ≤ 2*(L:ℤ)) : multiplier L k = 1 := by
  have limits := abs_le.mp small
  have e (j : ℕ) (h : j ∈ Finset.range (2*L)) :
      (if passes L k j then (1:ℝ) else 0) = 1 := by
    have := Finset.mem_range.mp h
    rw [ite_eq_left (by unfold passes offset; omega)]
  rw [multiplier,sum_congr rfl e,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat,
    div_self (by positivity)]

lemma cutoff {k : ℤ} (far : 4*(L:ℤ) ≤ |k|) : multiplier L k = 0 := by
  unfold multiplier
  rw [sum_eq_zero,zero_div]
  intro j hj
  have := mem_range.mp hj
  have limits := le_abs.mp far
  exact ite_eq_right (by unfold passes offset; omega)

/-- Rectangular de la Vallée Poussin window including the grid weight. -/
def window (N L j : ℕ) :=
  (dir (6*L) (angle N j) * dir (2*L) (angle N j) * wave (1-4*(L:ℤ)) (angle N j)) /
    ((2:ℂ)*L*N)

lemma window_sample (p : 0 < N) {k : ℤ} (small : |k|+4*(L:ℤ) ≤ N) :
    ∑ j ∈ Finset.range N, window N L j * wave k (angle N j) = (multiplier L k:ℂ) := by
  have e (j : ℕ) : window N L j * wave k (angle N j) =
      (∑ b ∈ Finset.range (2*L), dir (6*L) (angle N j)*wave (offset L k b) (angle N j)) /
        ((2:ℂ)*L*N) := by
    unfold window
    rw [div_mul_eq_mul_div,← mul_sum]
    have eq (b : ℕ) : offset L k b = (b:ℤ)+(1-4*(L:ℤ))+k := by unfold offset; ring
    simp only [eq,wave_add,← sum_mul,dir]
    ring
  have inner (b : ℕ) (h : b ∈ Finset.range (2*L)) :
      ∑ j ∈ Finset.range N, dir (6*L) (angle N j)*wave (offset L k b) (angle N j) =
        (if passes L k b then (1:ℂ) else 0) * N := by
    have hb := mem_range.mp h
    have limits := abs_le.mp (show |k| ≤ (N:ℤ)-4*L by omega)
    rw [dir_frequency p _ (by
      intro i hi
      have := mem_range.mp hi
      unfold offset
      exact abs_lt.mpr ⟨by omega,by omega⟩)]
    simp [passes,ite_mul]
  simp_rw [e]
  rw [← sum_div,sum_comm,sum_congr rfl inner,← sum_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr p.ne')]
  simp [multiplier]

lemma norm_window (N L j : ℕ) : ‖window N L j‖ =
    ‖dir (6*L) (angle N j)‖ * ‖dir (2*L) (angle N j)‖ / (2*(L:ℝ)*N) := by
  simp [window]

lemma window_mass (p : 0 < L) (wide : 6*L ≤ N) :
    ∑ j ∈ Finset.range N, ‖window N L j‖ ≤ 3 := by
  have np : 0 < N := by omega
  simp_rw [norm_window]
  rw [← sum_div,div_le_iff₀ (by positivity)]
  have bound := sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun j => ‖dir (6*L) (angle N j)‖) (fun j => ‖dir (2*L) (angle N j)‖)
  rw [dir_energy np wide,dir_energy (M:=2*L) np (by omega)] at bound
  push_cast at bound
  nlinarith [sq_nonneg ((L:ℝ)*N),show (0:ℝ) < 3*(2*L*N) by positivity]

end PartialComposition.PromiseGuard.Annulus
