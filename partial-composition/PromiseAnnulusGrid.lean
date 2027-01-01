module

public import PromiseAnnulusScalar
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

open Real

def wave (k : ℤ) (x : ℝ) := unitPhase (k*x)

@[simp] lemma phase_zero : unitPhase 0 = 1 := by simp [unitPhase]

lemma phase_add (x y : ℝ) : unitPhase (x+y) = unitPhase x * unitPhase y := by
  simp only [unitPhase,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma phase_pow (x : ℝ) (k : ℕ) : unitPhase ((k:ℝ)*x) = unitPhase x ^ k := by
  rw [unitPhase,unitPhase,← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

@[simp] lemma norm_wave (k : ℤ) (x : ℝ) : ‖wave k x‖ = 1 := norm_phase _

lemma wave_add (k l : ℤ) (x : ℝ) : wave (k+l) x = wave k x * wave l x := by
  rw [wave,Int.cast_add,add_mul,phase_add]; rfl

lemma wave_neg (k : ℤ) (x : ℝ) : wave (-k) x = star (wave k x) := by
  simp [wave,unitPhase,← Complex.exp_conj]

lemma period (x : ℝ) : unitPhase x = 1 ↔ ∃ k : ℤ, x = k*(2*π) := by
  rw [unitPhase,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    rw [← mul_assoc] at h
    have e := mul_right_cancel₀ Complex.I_ne_zero h
    exact_mod_cast e
  rintro ⟨k,rfl⟩
  exact ⟨k,by push_cast; ring⟩

def mesh (N : ℕ) := (2*π)/(N:ℝ)

def angle (N j : ℕ) := ((j:ℝ)-(N/2:ℕ))*mesh N

lemma orthogonal {N : ℕ} (pos : 0 < N) (k : ℤ) (small : |k| < (N:ℤ)) :
    ∑ j ∈ Finset.range N, wave k (angle N j) = if k=0 then (N:ℂ) else 0 := by
  by_cases hk : k=0
  · simp [hk,wave]
  rw [ite_eq_right hk]
  have np : (0:ℝ) < N := by positivity
  let z := unitPhase ((k:ℝ)*mesh N)
  have nz : z ≠ 1 := by
    intro h
    obtain ⟨l,e⟩ := (period _).mp h
    unfold mesh at e
    rw [← mul_div_assoc,div_eq_iff np.ne',mul_right_comm (l:ℝ)] at e
    have eq : k = l*(N:ℤ) := by exact_mod_cast mul_right_cancel₀ (by positivity : 2*π ≠ 0) e
    have lt : (N:ℤ) ≤ |l*(N:ℤ)| := by
      have ne : l ≠ 0 := by
        intro hl
        rw [hl,zero_mul] at eq
        exact hk eq
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ N)]
      exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs ne)
    rw [← eq] at lt
    exact small.not_ge lt
  have endRoot : z^N = 1 := by
    unfold z
    rw [← phase_pow,period]
    exact ⟨k,by unfold mesh; field_simp⟩
  have zero : ∑ j ∈ Finset.range N, z^j = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr nz)
    rw [geom_sum_mul,endRoot,sub_self,zero_mul]
  have shift (j : ℕ) : wave k (angle N j) =
      z^j * unitPhase (-((k:ℝ)*(N/2:ℕ)*mesh N)) := by
    unfold wave angle z
    rw [← phase_pow,← phase_add]
    congr 1
    ring
  simp_rw [shift]
  rw [← sum_mul,zero,zero_mul]

lemma angle_cap {N j : ℕ} (pos : 0 < N) (hj : j < N) : |angle N j| ≤ π := by
  have np : (0:ℝ) < N := by positivity
  have d : |(j:ℝ)-((N/2:ℕ):ℝ)| * 2 ≤ (N:ℝ) := by
    have l : 2*(N/2:ℕ) ≤ N := by omega
    have u : 2*j ≤ N + 2*(N/2:ℕ) := by omega
    rw [← le_div_iff₀ (by norm_num : (0:ℝ) < 2),abs_le]
    constructor <;> linarith [show 2*((N/2:ℕ):ℝ) ≤ N by exact_mod_cast l,
      show 2*(j:ℝ) ≤ (N:ℝ) + 2*(N/2:ℕ) by exact_mod_cast u, Nat.cast_nonneg (α:=ℝ) j]
  rw [angle,mesh,abs_mul,abs_of_pos (by positivity : 0 < 2*π/N),← mul_div_assoc,div_le_iff₀ np]
  linarith only [mul_le_mul_of_nonneg_right d pi_pos.le]

end PartialComposition.PromiseGuard.Annulus
