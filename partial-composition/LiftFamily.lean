module

public import LiftClaims
public import LiftLinear
public import LinearExplicit

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Secret Secret.Linear
open scoped Classical
variable {N : ℕ}

private lemma linear_bounds {f : Promise (Cube (Fin N))} (rate : N < 2^68*bdeg f) :
    Bounds f ((N:ℝ)/2^68) := by
  have pos : 0 < bdeg f := by omega
  apply (lower_of_pos pos).bounds
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast rate.le

/-- The same numerical term order and the two numerical circuit ports
    used in Theorem 2″. The partial lift uses at most `82*w` guessed bits
    and two membership bits. The two total lifts share only the cost and
    globally bounded matrix conclusions, not the small cover. -/
theorem linear_costs (large : 16 ≤ depth N) :
    ∃ P : Printed N, P.width ≤ 2^((depth N+11)*(1+4*(depth N+1))) ∧
      (∃ (terms : Fin (termCount N (plan N)) ≃ Kept P.family)
         (places : Fin (groups N ^ (plan N).length) ≃ P.L),
        ∀ i, (emitTerm N large i).1 = P.family.color (terms i).val ∧
          ∀ j : Fin (groups N ^ (plan N).length),
            (emitTerm N large i).2.1[j.val] = (P.family.key (terms i).val (places j)).val) ∧
      Upper P.family.promise (2^(82*P.width)) ∧ Checks P.family.promise (82*P.width) ∧
      Bounds P.family.promise ((N:ℝ)/2^68) ∧
      ∀ b, (∀ x, (numericalCircuit N).eval x b = true ↔ P.family.colorOr b x) ∧
        Monotone (P.family.colorOr b) ∧
        Bounds (fun x => some ((numericalCircuit N).eval x b)) ((N:ℝ)/2^68) := by
  obtain ⟨P,w,_,_,_,size,rate,_,_,⟨terms,places,indexed⟩,_,_,_,ports,_,colors⟩ := explicit_linear large
  have price : P.terms.card * 4^P.width ≤ 2^(82*P.width) := by
    refine (Nat.mul_le_mul_right _ size).trans_eq ?_
    rw [show 4 = 2^2 by decide,← pow_mul,← pow_add]
    congr 1
    ring
  have u := (printed_upper P).mono price
  refine ⟨P,w,⟨terms,places,fun i => ⟨(indexed i).1,(indexed i).2.2⟩⟩,
    u,u.checks le_rfl,linear_bounds rate,fun b => ⟨fun x => ports x b,(colors b).1,?_⟩⟩
  have c := recode (f:=P.family.promise) (P.family.colorOr b) b (colors b).2.2.1
  have e (x) : decide (P.family.colorOr b x) = (numericalCircuit N).eval x b := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,ports]
  simp only [e] at c
  exact linear_bounds (rate.trans_le (Nat.mul_le_mul_left _ c))

end PartialComposition.Pattern
