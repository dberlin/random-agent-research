module

public import CoverWitness
import all TapeVerifier

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Exec Classical

/-- The reverse round trip needs the actual length guard of the verifier:
    `unpack` on its own would silently drop a partial last gate. -/
lemma repack_exact (v : Check.Data) (c : List Bool)
    (aligned : c.length / v.height * v.height = c.length) :
    ({v with l := v.unpack c} : Check.Data).pack = c := by
  unfold Check.Data.pack
  apply List.ext_getElem
  · rw [List.length_map,List.length_range]
    change (v.unpack c).length * v.height = c.length
    rwa [Check.Data.unpack_length]
  intro i _ hi
  have pos : 0 < v.height := by unfold Check.Data.height; positivity
  have lt : i / v.height < c.length / v.height :=
    (Nat.div_lt_iff_lt_mul pos).mpr (lt_of_lt_of_eq hi aligned.symm)
  rw [List.getElem_map,List.getElem_range]
  change decide (v.array (v.unpack c) i = 1) = c[i]
  rw [Check.Data.unpack_array,ite_eq_left lt,bitAt,List.getElem?_eq_getElem hi]
  cases c[i] <;> rfl

/-- Individual-word specification, not just existence of an accepting guess.
    The original gate order, length and every row bit must be preserved. -/
def ReadsWitness (V : List Bool → List Bool) : Prop :=
  (∀ t c, V (TM.pair t c) = [true] → Valid t) ∧
  ∀ (v : Check.Data), v.out ≠ [] → ∀ c : List Bool,
    V (TM.pair (encode v.idx v.out v.s) c) = [true] ↔
      ∃ l : List (Bits v.D), c = ({v with l := l} : Check.Data).pack ∧ verify v.out v.s l = true

private lemma exact_guard (v : Check.Data) (c : List Bool) :
    ((c.length / v.height * v.height = c.length ∧ c.length / v.height ≤ v.s) ∧
      verify v.out v.s (v.unpack c) = true) ↔
      ∃ l : List (Bits v.D), c = ({v with l := l} : Check.Data).pack ∧ verify v.out v.s l = true := by
  constructor
  · rintro ⟨⟨aligned,_⟩,ok⟩
    exact ⟨_,(repack_exact v c aligned).symm,ok⟩
  rintro ⟨l,rfl,ok⟩
  let w : Check.Data := {v with l := l}
  have read : v.unpack w.pack = l := w.unpack_pack
  have len : l.length ≤ v.s := by
    have h := ok
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1
  have pos : 0 < v.height := by unfold Check.Data.height; positivity
  change (w.pack.length / v.height * v.height = w.pack.length ∧ w.pack.length / v.height ≤ v.s) ∧
    verify v.out v.s (v.unpack w.pack) = true
  have size : w.pack.length = l.length * v.height := w.pack_length
  rw [read,size,Nat.mul_div_cancel _ pos]
  exact ⟨⟨rfl,len⟩,ok⟩

/-- Use the same instance guard as `TMLanguage`, together with the
    individual certificate check from `TapeVerifier`. -/
theorem certificate_reader : ∃ V, TM.Prints V ∧ ReadsWitness V := by
  obtain ⟨e,he⟩ := Exec.tapeProg
  obtain ⟨test,ht⟩ := valid_prog
  let checked := Expr.op .and (.op .eq test (.lit 1)) (.op .eq e (.lit 1))
  obtain ⟨V,clock,run⟩ := TM.expression_simulation checked
  have one (a : ℕ) : TM.unary a = [true] ↔ a = 1 := by
    constructor
    · intro h
      have size := congrArg List.length h
      rw [TM.unary_length] at size
      exact size
    · rintro rfl; rfl
  have gate (t c : List Bool) : V (TM.pair t c) = [true] ↔
      Valid t ∧ (e.run (tapeEnv t c)).1 = 1 := by
    rw [run,one,← ht t c,Expr.correct,Expr.correct]
    by_cases a : test.eval (tapeEnv t c) = 1 <;>
      by_cases b : e.eval (tapeEnv t c) = 1 <;> simp [checked,Expr.eval,Op.apply,a,b]
  refine ⟨V,clock,fun t c h => ((gate t c).mp h).1,?_⟩
  intro v ne c
  have valid : Valid (encode v.idx v.out v.s) := ⟨v.D,v.finite,v.b,v.idx,v.out,v.s,ne,rfl⟩
  rw [gate,and_iff_right valid]
  exact (he (⟨v,ne⟩,c)).trans (exact_guard v c)

end Multi.CoverScan
