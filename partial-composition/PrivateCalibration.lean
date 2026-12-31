module

public import PrivateCoins
public import LiftRates

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Private
open Finset
open scoped Classical
variable {I A B : Type} [Fintype A] [Fintype B] {c : ℕ}
local notation "X" => Alice I (Fin 2)
local notation "Y" => Bob I (Fin 2)

private lemma norm_bound {n : ℕ} (v : Fin n → ℝ) (h : ∀ i, |v i| ≤ 1) :
    (∑ i, (v i)^2) ≤ (Real.sqrt n)^2 := by
  rw [Real.sq_sqrt (by positivity)]
  refine (sum_le_card_nsmul _ _ (1:ℝ) fun i _ => ?_).trans_eq (by simp)
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

lemma gamma_of_expansion {R : Matrix X Y ℝ} (h : Expansion c (fun x y => R x y)) :
    gamma₂ R ≤ (2:ℝ)^c := by
  obtain ⟨D,inst,le,u,v,hu,hv,eq⟩ := h
  let e := (Fintype.equivFin D).symm
  have mem : (Fintype.card D : ℝ) ∈ products R := by
    refine ⟨_,fun i => u (e i),fun i => v (e i),?_,Real.sqrt (Fintype.card D),
      Real.sqrt (Fintype.card D),Real.sqrt_nonneg _,Real.sqrt_nonneg _,
      fun x => norm_bound _ (fun i => hu (e i) x),fun y => norm_bound _ (fun i => hv (e i) y),?_⟩
    · exact fun x y => (eq x y).trans (Equiv.sum_comp e (fun d => u d x * v d y)).symm
    · exact (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have bound : BddBelow (products R) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,_,_,_,a,b,_,_,rfl⟩
    exact mul_nonneg a b
  exact (csInf_le bound mem).trans (by exact_mod_cast le)

variable (μ : Coins A) (ν : Coins B)
  (P : Protocol (Alice I (Fin 2) × A) (Bob I (Fin 2) × B) c)

/-- Finite classical private randomness, with no promise or success
    assumption. This is not a bound for entanglement-assisted protocols. -/
theorem gamma_bias : gamma₂ (bias (accept μ ν P)) ≤ (2:ℝ)^c :=
  gamma_of_expansion (bias_expansion μ ν P)

/-- Pointwise bounded error on legal pairs only. The global range
    follows from the experiment, including on all undefined pairs. -/
def Solves (f : Promise (Cube I)) :=
  ∀ (x : Alice I (Fin 2)) (y : Bob I (Fin 2)) b, f (gadget x y) = some b →
    2/3 ≤ if b then accept μ ν P x y else 1 - accept μ ν P x y

/-- No bounds on the random tape lengths or the local computation. -/
def Cost (f : Promise (Cube I)) (L : ℝ) :=
  ∀ {A B : Type} [Fintype A] [Fintype B] {c : ℕ} (μ : Coins A) (ν : Coins B)
    (P : Protocol (Alice I (Fin 2) × A) (Bob I (Fin 2) × B) c), Solves μ ν P f → L ≤ c

theorem private_cost {f : Promise (Cube I)} {L : ℝ} (h : Calibrated f 1 L) : Cost f L := by
  intro A B _ _ c μ ν P ok
  apply h c (accept μ ν P) ⟨accept_range μ ν P,ok⟩
  refine (gamma_bias μ ν P).trans ?_
  rw [← Real.rpow_natCast (2:ℝ) c,one_mul]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_add_of_nonneg_right zero_le_one)

end PartialComposition.Pattern.Private
