module

public import PrivateMessages
public import LiftAsymptotic

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Private
open Secret Secret.Linear Filter
open scoped Classical

private lemma twice {N : ℕ} {f : Promise (Cube (Fin N))} {D : ℝ}
    (h : Calibrated f 1 (D/(52*1))) : Separation f (D/52) (2*N) := by
  simpa only [mul_one,Fintype.card_fin] using separation h

/-- Classical private-tape version of the printed constant-width
    separation, including the upper bound in the same protocol model. -/
theorem printed (ε : ℝ) (lo : 0 < ε) (hi : ε < 1) :
    ∃ h w c : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      ∃ hn : Printed.threshold h ≤ n,
        let f := (Printed.emit h n hn).family.promise
        Upper f (n^c * 4^w) ∧ Checks f (Nat.clog 2 n*c + 2*w) ∧
          Separation f (A*(n:ℝ)^(1-ε)/52) (2*n) := by
  obtain ⟨h,w,c,A,pos,bounds⟩ := explicit_prices ε lo hi
  refine ⟨h,w,c,A,pos,?_⟩
  filter_upwards [bounds 1 zero_lt_one] with n h
  obtain ⟨hn,u,g,_,p⟩ := h
  exact ⟨hn,u,g,twice p⟩

/-- Linear classical private-coin complexity of the numerical partial
    lift and both monotone total lifts. Unambiguous checks and the
    small-rank completion are asserted only on the partial promise. -/
theorem numerical : ∀ᶠ N : ℕ in atTop, ∃ (h : 16 ≤ depth N) (P : Printed N),
    P.width ≤ 2^((depth N+11)*(1+4*(depth N+1))) ∧
    (∃ (terms : Fin (termCount N (plan N)) ≃ Kept P.family)
       (places : Fin (groups N ^ (plan N).length) ≃ P.L),
      ∀ i, (emitTerm N h i).1 = P.family.color (terms i).val ∧
        ∀ j : Fin (groups N ^ (plan N).length),
          (emitTerm N h i).2.1[j.val] = (P.family.key (terms i).val (places j)).val) ∧
    Upper P.family.promise (2^(82*P.width)) ∧ Checks P.family.promise (82*P.width) ∧
    Separation P.family.promise ((N:ℝ)/2^68/52) (2*N) ∧
    ∀ b, (∀ x, (numericalCircuit N).eval x b = true ↔ P.family.colorOr b x) ∧
      Monotone (P.family.colorOr b) ∧
      Separation (fun x => some ((numericalCircuit N).eval x b)) ((N:ℝ)/2^68/52) (2*N) := by
  obtain ⟨family,spec,bounds⟩ := numerical_prices
  filter_upwards [bounds 1 zero_lt_one] with N hn
  obtain ⟨h,partialCost,totalCost⟩ := hn
  obtain ⟨w,terms,u,g,_,total⟩ := spec N h
  exact ⟨h,family N h,w,terms,u,g,twice partialCost,
    fun b => ⟨(total b).1,(total b).2.1,twice (totalCost b)⟩⟩

end PartialComposition.Pattern.Private
