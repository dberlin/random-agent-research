module

public import QueryShift

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open Finset
open scoped Classical
variable {I Y B X : Type} [Fintype I] [Fintype Y] [Fintype B] [Fintype X]
  {μ : Cube I → ℝ} {δ : ℝ} (T : Transfer I Y μ δ)

def energy (ρ : X → ℝ) (u : X → Basis I B → ℂ) := ∑ x, ρ x * mass (u x)

def diff (ψ : State I B) (y : Y) (a : Basis I B) := shadow T ψ y a - ψ (T.word y) a

lemma energy_columns (ρ : X → ℝ) (u : X → Basis I B → ℂ) :
    energy ρ u = ∑ a, norm ρ (fun x => u x a) := by
  simp only [energy,mass,mul_sum,norm]
  exact sum_comm

lemma jump_energy (hμ : ∀ x, 0 ≤ μ x) (total : ∑ x, μ x = 1) (hd : 0 ≤ δ)
    {ψ : State I B} {t : ℕ} (reach : Reach I B t ψ) : energy T.row (jump T ψ) ≤ δ := by
  let v := fun j => norm μ (fun x => ψ x j)
  have unit : ∑ j, v j = 1 := by
    rw [show ∑ j, v j = energy μ ψ from (energy_columns μ ψ).symm]
    simp only [energy,reach.normalized,mul_one,total]
  let e : Equiv.Perm (Basis I B) := ⟨flip,flip,twice,twice⟩
  have flipped : ∑ j, v (flip j) = 1 := (Equiv.sum_comp e v).trans unit
  rw [energy_columns]
  refine (sum_le_sum fun j _ => one_address T hμ hd ψ j).trans_eq ?_
  change ∑ j, δ * ((v j + v (flip j))/2) = δ
  simp only [div_eq_mul_inv]
  rw [← mul_sum,← sum_mul,sum_add_distrib,unit,flipped]
  ring

/-- Linear transfer commutes with each complex gate on all addresses,
    both values of the query qubit, and the full workspace. -/
lemma gate_diff (ψ : State I B) (U : Basis I B → Basis I B → ℂ) (y : Y) :
    diff T (fun x => applyGate U (ψ x)) y = applyGate U (diff T ψ y) := by
  funext j
  simp only [diff,shadow,send,applyGate,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

lemma oracle_mass (x : Cube I) (u : Basis I B → ℂ) : mass (fun a => u (oracle x a)) = mass u := by
  let e : Equiv.Perm (Basis I B) := ⟨oracle x,oracle x,oracle_twice x,oracle_twice x⟩
  exact Equiv.sum_comp e (fun a => Complex.normSq (u a))

lemma mass_add (v w : Basis I B → ℂ) (r : ℝ) :
    r * mass (fun j => v j+w j) ≤ (r+1)*mass v + (r+1)*r*mass w := by
  simp only [mass,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun a _ => complex_add (v a) (w a) r

lemma next_energy (ψ : State I B) (r : ℝ) :
    r * energy T.row (diff T (fun x j => ψ x (oracle x j))) ≤
      (r+1)*energy T.row (diff T ψ) + (r+1)*r*energy T.row (jump T ψ) := by
  simp only [energy,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have eq : diff T (fun x j => ψ x (oracle x j)) y =
      fun j => diff T ψ y (oracle (T.word y) j) + jump T ψ y j := by
    funext j
    unfold diff jump
    ring
  have h := mass_add (fun j => diff T ψ y (oracle (T.word y) j)) (jump T ψ y) r
  rw [oracle_mass,← eq] at h
  linarith only [mul_le_mul_of_nonneg_left h (T.nonneg y)]

end PartialComposition.Quantum.Comparison
