module

public import EntangledCoordinates
public import LiftRates

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled
variable {X Y : Type} {c : ℕ} {p : X → Y → ℝ}

/-- Finite pure protocols only. Neither the starting entanglement nor
    any intermediate private dimension is bounded in terms of `c`. -/
def Implements (c : ℕ) (p : X → Y → ℝ) : Prop :=
  ∃ (A B C D : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype C) (_ : Fintype D)
    (v : Matrix A B ℂ) (ψ : X → Y → Matrix C D ℂ), Reach X Y v c ψ ∧ Output ψ p

theorem Implements.rows (h : Implements c p) :
    (∀ x y, 0 ≤ p x y ∧ p x y ≤ 1) ∧ Rows c (fun x y => 2*p x y - 1) := by
  obtain ⟨A,B,C,D,i,j,k,l,v,ψ,reach,out⟩ := h
  obtain ⟨unit,norm,e⟩ := reach.expansion
  obtain ⟨φ,r,eq⟩ := out.reflect norm e
  refine ⟨out.range norm,?_⟩
  simp_rw [eq]
  exact e.rows r unit

variable {I : Type}
local notation "L" => Alice I (Fin 2)
local notation "R" => Bob I (Fin 2)

/-- Finite-dimensional pure-state communication bound on the actual bias
    matrix. No promise, correctness, dimension or prior factorization
    hypothesis is required. At zero communication the bound is one. -/
theorem gamma_bias {q : L → R → ℝ} (h : Implements c q) :
    gamma₂ (bias q) ≤ (4:ℝ)^c := by
  obtain ⟨n,U,V,hu,hv,e⟩ := h.rows.2
  have prod : (4:ℝ)^c ∈ products (bias q) := by
    have pos : 0 ≤ (4:ℝ)^c := by positivity
    refine ⟨n,U,V,e,Real.sqrt ((4:ℝ)^c),Real.sqrt ((4:ℝ)^c),Real.sqrt_nonneg _,
      Real.sqrt_nonneg _,?_,?_,(Real.mul_self_sqrt pos).symm⟩
    · intro x
      rw [Real.sq_sqrt pos]
      exact hu x
    · intro y
      rw [Real.sq_sqrt pos]
      exact hv y
  apply csInf_le _ prod
  refine ⟨0,?_⟩
  rintro _ ⟨_,_,_,_,_,_,a,b,_,_,rfl⟩
  exact mul_nonneg a b

/-- Unlike the imported `Success`, this requires no separately supplied
    range assertion off the promise. -/
def Correct (f : Promise (Cube I)) (q : L → R → ℝ) :=
  ∀ x y b, f (gadget x y) = some b → 2/3 ≤ if b then q x y else 1 - q x y

def Cost (f : Promise (Cube I)) (d : ℝ) :=
  ∀ (c : ℕ) (q : L → R → ℝ), Implements c q → Correct f q → d ≤ c

lemma exponent (c : ℕ) : (4:ℝ)^c = (2:ℝ)^(2*(c:ℝ)) := by
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← Real.rpow_natCast (2:ℝ) (2*c),
    Nat.cast_mul,Nat.cast_ofNat]

theorem cost {f : Promise (Cube I)} {d : ℝ} (h : Calibrated f 2 d) : Cost f d := by
  intro c q protocol ok
  apply h c q ⟨protocol.rows.1,ok⟩
  refine (gamma_bias protocol).trans ?_
  rw [exponent]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Direct finite bound before asymptotic absorption of constants. -/
theorem communication [Fintype I] {f : Promise (Cube I)} (lower : Lower f) :
    Cost f (((bdeg f:ℝ)/26 - 3)/2) := by
  intro c q protocol ok
  have valid : Success f q := ⟨protocol.rows.1,ok⟩
  have bound := (lower (bias q) valid.valid).1
  have pos : 0 < gamma₂ (bias q) := lt_of_lt_of_le (by positivity) bound
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [mul_comm]
  refine (lower.log_bound valid.valid).trans ?_
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) pos).mpr
  exact (gamma_bias protocol).trans_eq (exponent c)

end PartialComposition.Pattern.Entangled
