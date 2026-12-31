module

public import QueryTransport
public import ProductLawConverse
import Mathlib.Tactic.Tauto

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open Finset ProductLaw
open scoped Classical
variable {I : Type}

def toggle (i : I) (s : Finset I) := symmDiff s {i}

lemma toggle_twice (i : I) : Function.Involutive (toggle i) := by
  intro s
  ext j
  simp only [toggle,mem_symmDiff,mem_singleton]
  tauto

def twist (i : I) : Equiv.Perm (Finset I) := ⟨toggle i,toggle i,toggle_twice i,toggle_twice i⟩

lemma twist_eval (i : I) (s : Finset I) (x : Cube I) : walsh (twist i s) x = walsh s x * bit i x := by
  change walsh (symmDiff s {i}) x = _
  rw [← walsh_mul]
  simp [walsh]

variable [Fintype I]

def fair (_x : Cube I) := (Fintype.card (Cube I):ℝ)⁻¹

lemma fair_avg (f : Cube I → ℝ) : ∑ x, fair x * f x = unifAvg f := by
  rw [unifAvg,smul_eq_mul,mul_sum]
  rfl

lemma fair_total (I : Type) [Fintype I] : ∑ x : Cube I, fair x = 1 := by
  simpa only [mul_one,unifAvg_const] using fair_avg (fun _ : Cube I => (1:ℝ))

lemma fair_sq (f : Cube I → ℝ) : sq fair f = ∑ s, walshCoeff f s ^ 2 := by
  simp only [sq,pow_two,fair_avg,walsh_parseval]

lemma twist_coeff (i : I) (s : Finset I) (f : Cube I → ℝ) :
    walshCoeff (fun x => bit i x * f x) (twist i s) = walshCoeff f s := by
  unfold walshCoeff
  apply congrArg unifAvg
  funext x
  rw [twist_eval]
  have h : bit i x ^ 2 = 1 := sgn_sq _
  calc
    _ = (bit i x)^2 * (f x * walsh s x) := by ring
    _ = _ := by rw [h,one_mul]

/-- Normalized in the input point basis. A component of Γ is the
    restriction to its event of the indicated Fourier multiplier. -/
def kernel (m : Finset I → ℝ) (x y : Cube I) :=
  ∑ s, m s * walsh s x * (fair y * walsh s y)

lemma action (m : Finset I → ℝ) (f : Cube I → ℝ) (x : Cube I) :
    mix (kernel m) f x = ∑ s, m s * walshCoeff f s * walsh s x := by
  simp only [mix,kernel,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [walshCoeff,← fair_avg,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma preserves_one {m : Finset I → ℝ} (h : m ∅ = 1) (x : Cube I) :
    ∑ y, kernel m x y = 1 := by
  have e (s : Finset I) : walshCoeff (fun _ => 1) s = if s = ∅ then 1 else 0 := by
    simp only [walshCoeff,one_mul,unifAvg_walsh]
  have u := action m (fun _ => 1) x
  simp only [mix,mul_one,e] at u
  rw [u]
  simp [mul_ite,ite_mul,h,walsh]

lemma difference (m : Finset I → ℝ) (f : Cube I → ℝ) (i : I) (x : Cube I) :
    bit i x * mix (kernel m) f x - mix (kernel m) (fun z => bit i z * f z) x =
      ∑ s, (m s - m (twist i s)) * walshCoeff f s * walsh (twist i s) x := by
  rw [action,action,← Equiv.sum_comp (twist i) (fun s => m s *
    walshCoeff (fun z => bit i z * f z) s * walsh s x),mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [twist_coeff,twist_eval]
  ring

end PartialComposition.Quantum.Comparison
