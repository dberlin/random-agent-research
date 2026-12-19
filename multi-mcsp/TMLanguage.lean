module

public import TMConverse
public import TMValid

@[expose] public section
namespace Multi
open Exec SignedRepair

/-- The language is defined on all strings. No instance outside the image of
    the encoder, and no instance with an empty output list, is a yes string. -/
def YesTape (t : List Bool) : Prop :=
  ∃ (D : Type) (inst : Fintype D) (b : ℕ) (idx : D ≃ Fin b) (out : List (Bits D)) (s : ℕ),
    out ≠ [] ∧ t = @encode D inst b idx out s ∧ realizes out s

def multiMCSP : Language := fun _ w => YesTape (List.ofFn w)

private def Accepted (e : Expr) (x : List Bool) : Prop :=
  ∃ c : List Bool, c.length ≤ x.length^2 ∧ e.eval (tapeEnv x c) = 1

/-- One verifier for all encodings, independently of the choice of coordinate type. -/
private theorem uniform : ∃ e : Expr, (∀ t, YesTape t ↔ Accepted e t) ∧
    ∀ (D : Type) [Fintype D] {b : ℕ} (idx : D ≃ Fin b) (out : List (Bits D)) (s : ℕ),
      out ≠ [] → (realizes out s ↔ Accepted e (encode idx out s)) := by
  obtain ⟨v,_,_,hv⟩ := inNP
  obtain ⟨test,ht⟩ := valid_prog
  let e := Expr.op .and (.op .eq test (.lit 1)) (.op .eq v (.lit 1))
  have guard (x c : List Bool) : e.eval (tapeEnv x c) = 1 ↔
      Valid x ∧ (v.run (tapeEnv x c)).1 = 1 := by
    rw [← ht x c,Expr.correct]
    by_cases ht' : test.eval (tapeEnv x c) = 1 <;>
      by_cases hv' : v.eval (tapeEnv x c) = 1 <;> simp [e,Expr.eval,Op.apply,ht',hv']
  have ok (D : Type) [Fintype D] {b : ℕ} (idx : D ≃ Fin b) (out : List (Bits D)) (s : ℕ)
      (ne : out ≠ []) : realizes out s ↔ Accepted e (encode idx out s) := by
    have valid : Valid (encode idx out s) := ⟨D,_,b,idx,out,s,ne,rfl⟩
    rw [(hv D idx out s ne).1]
    simp only [Accepted,guard,valid,true_and]
  refine ⟨e,fun t => ?_,ok⟩
  constructor
  · rintro ⟨D,inst,b,idx,out,s,ne,rfl,h⟩
    exact (ok D idx out s ne).mp h
  · intro h
    obtain ⟨c,hl,hc⟩ := h
    obtain ⟨D,inst,b,idx,out,s,ne,eq⟩ := ((guard t c).mp hc).1
    subst t
    exact ⟨D,inst,b,idx,out,s,ne,rfl,(ok D idx out s ne).mpr ⟨c,hl,hc⟩⟩

theorem yes_encode {D : Type} [Fintype D] {b : ℕ} (idx : D ≃ Fin b)
    (out : List (Bits D)) (s : ℕ) (ne : out ≠ []) :
    YesTape (encode idx out s) ↔ realizes out s := by
  obtain ⟨_,h,g⟩ := uniform
  exact (h _).trans (g D idx out s ne).symm

theorem word_membership : WordNP multiMCSP := by
  obtain ⟨e,h,_⟩ := uniform
  refine ⟨e,_,Poly.arg.pow 2,fun n w => ?_⟩
  simpa only [multiMCSP,Accepted,List.length_ofFn] using h (List.ofFn w)

end Multi
