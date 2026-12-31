module

public import EntangledCalibration
public import PrivateCoins
public import Mathlib.Data.Matrix.Block

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled.Coherent
open Matrix Private
open scoped Classical
variable {T : Type} {A B C : T → Type}

/-- Each player keeps a copy of the seed in a local direct sum. Local
    workspaces can have different dimensions for different seeds. -/
def state [Fintype T] (μ : Coins T) (v : ∀ i, Matrix (A i) (B i) ℂ) :=
  blockDiagonal' fun i => (Real.sqrt (μ.mass i) : ℂ) • v i

lemma control [Fintype T] [∀ i, Fintype (C i)] (U : ∀ i, Matrix (C i) (A i) ℂ)
    (ok : ∀ i, Gate (U i)) : Gate (blockDiagonal' U) := by
  unfold Gate at ok ⊢
  rw [blockDiagonal'_conjTranspose,← blockDiagonal'_mul]
  have eq : (fun i => (U i)ᴴ * U i) = (1 : ∀ i, Matrix (A i) (A i) ℂ) := funext ok
  rw [eq,blockDiagonal'_one]
  apply Matrix.ext
  intro i j
  by_cases e : i = j
  · subst j; simp
  · simp [e]

variable [Fintype T] (μ : Coins T) (v : ∀ i, Matrix (A i) (B i) ℂ)

lemma left [∀ i, Fintype (A i)] (U : ∀ i, Matrix (C i) (A i) ℂ) :
    blockDiagonal' U * state μ v = state μ (fun i => U i * v i) := by
  simp only [state,← blockDiagonal'_mul,Matrix.mul_smul]

lemma right [∀ i, Fintype (B i)] (U : ∀ i, Matrix (C i) (B i) ℂ) :
    state μ v * (blockDiagonal' U)ᵀ = state μ (fun i => v i * (U i)ᵀ) := by
  simp only [state,blockDiagonal'_transpose,← blockDiagonal'_mul,Matrix.smul_mul]

lemma flip : (state μ v)ᵀ = state μ (fun i => (v i)ᵀ) := by
  simp only [state,blockDiagonal'_transpose,transpose_smul]

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

lemma observe_state (d : ∀ i, A i → Bool) :
    observe (fun a => d a.1 a.2) (state μ v) = μ.mean (fun i => observe (d i) (v i)) := by
  unfold observe Coins.mean
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_eq_single i]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (if d i a then Complex.normSq (state μ v ⟨i,a⟩ ⟨i,b⟩) else 0) = _
    split
    · rw [state,blockDiagonal'_apply_eq,Matrix.smul_apply,smul_eq_mul,Complex.normSq_mul,
        Complex.normSq_ofReal,Real.mul_self_sqrt (μ.nonneg i)]
    · exact (mul_zero _).symm
  · intro j ne
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [state,blockDiagonal'_apply_ne _ _ _ ne.symm]
    simp

lemma normalized (unit : ∀ i, mass (v i) = 1) : mass (state μ v) = 1 := by
  have h := observe_state μ v (fun _ _ => true)
  simp only [observe,ite_true,← mass_eq,unit,Coins.mean,mul_one,μ.total] at h
  exact h

end PartialComposition.Pattern.Entangled.Coherent
