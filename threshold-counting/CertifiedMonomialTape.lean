module

public import CertifiedPrepared
public import CertifiedMonomialRun
import all CertifiedPrint

@[expose] public section
namespace ThresholdCounting.Certified.Succinct
open ProductPanel Counted Records

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} {ε : ℚ}
    (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d)
    (a : K → ℚ) (D U : K → ℕ) (he : 0 < ε)

/-- Use a prepared width dictionary; do not expand a monomial to its local
truth table. The output is copied once from the same stored execution. -/
def printAt (b : K → ℕ) : Counted (List Row) :=
  ((measured c io ko js f hd a D U ε).cexecute fairLaw (fun _ => boolRoster)
    io ko (termOrder ko js) (options js) b he).readout (emit (fun _ => boolRoster) io ko)

def tape := Cache.withWidths ko U (printAt c io ko js f hd a D U he)

theorem tape_value (h : Multiples f a D) (hu : Bounded c f a D U) :
    let xs := (run c io ko js f hd a D U fairLaw he).val.1
    let test := comparisons (Monomial.value c) f a
    (tape c io ko js f hd a D U he).val =
      List.ofFn fun j => row (fun _ => boolRoster) io ko (xs j,test (xs j)) := by
  have cols := (monomials c io ko js f hd a D U he h hu).2.2.1
  have eq : (fun i => extraBits (U i)) = widths U := (funext (widths_eq U)).symm
  rw [tape,Cache.withWidths,bind_val,Cache.widths_eq,eq]
  simp only [printAt,SizedRun.readout_eq,bind_val,emit_val]
  exact congrArg List.ofFn (funext fun j => congrArg
    (fun y => row (fun _ => boolRoster) io ko
      ((run c io ko js f hd a D U fairLaw he).val.1 j,y)) (funext (cols j)))

/-- Charges width preparation even when there are no terms, followed by the
scoped evaluation and the full copy of words and answer columns. -/
theorem tape_cost :
    (tape c io ko js f hd a D U he).cost ≤ budget io ko js f a D U ε ^ (18620*2^d+2) := by
  let X := budget io ko js f a D U ε
  have le : input io ko js f a D U ε ≤ X := by unfold X budget; omega
  have raw : monoInputSize io ko js f a ε ≤ X :=
    (Nat.le_succ _).trans ((raw_le io ko js f a D U ε).trans le)
  have big : 2 ≤ X := (by decide : 2 ≤ 3).trans ((mis_three io ko js f a ε).trans raw)
  have hk := (mis_ko io ko js f a ε).trans raw
  have hv := io.length.le.trans ((mis_io io ko js f a ε).trans raw)
  have hw (i : K) : extraBits (U i)+1 ≤ X :=
    (Nat.le_add_left _ _).trans ((cert_le io ko js f a D U ε i).trans le)
  have cap := (Cache.withWidths_spec ko U (printAt c io ko js f hd a D U he) big hk hw).2
  rw [show (fun i => extraBits (U i)) = widths U from (funext (widths_eq U)).symm] at cap
  obtain ⟨fee,count⟩ := run_cost c io ko js f hd a D U fairLaw he
    (fun i b => (scalarBits_fair i b).le)
  have hm := power_base (y:=X) count rfl
  have print := (Records.print_bounds big hm (le_refl _)).2
  have paid := (emit_cost (fun _ => boolRoster) io ko hv (fun _ => big) hk _
    (run c io ko js f hd a D U fairLaw he).val).trans print
  have cost := add_pass big fee paid (by have := Nat.one_le_two_pow (n:=d); omega)
  refine cap.trans ?_
  rw [Nat.add_comm]
  simp only [printAt,SizedRun.readout_eq,bind_cost]
  exact add_pass big cost (le_refl (X^16)) (by have := Nat.one_le_two_pow (n:=d); omega)

end ThresholdCounting.Certified.Succinct
