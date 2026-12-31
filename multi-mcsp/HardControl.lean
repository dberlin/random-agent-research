module

public import TMWriter
public import TMCompile

@[expose] public section
namespace Multi.Hard
open Multi.TM

variable {X : Type} {m : X → ℕ} {Γ : X → Store} {i j : X → ℕ}
  {f g : X → List Bool}

/-- Selection by equality of two bounded words. Both branches are programs;
    the compiled term only evaluates the selected one. -/
theorem chooseBits (a : U m Γ i) (b : U m Γ j) (y : C m Γ f) (n : C m Γ g) :
    C m Γ (fun x => if i x = j x then f x else g x) := by
  refine ((a.op b .eq).bits.cond (some true) y n).congr fun x => ?_
  by_cases h : i x = j x <;> simp [Exec.Op.apply,h,unary]

theorem chooseNat {u v : X → ℕ} (a : U m Γ i) (b : U m Γ j) (y : U m Γ u) (n : U m Γ v) :
    U m Γ (fun x => if i x = j x then u x else v x) := by
  apply (chooseBits a b y.bits n.bits).congr
  intro x; by_cases h : i x = j x <;> simp [h]

noncomputable section
open Classical Finset

/-- These are codes for one fixed finite control and alphabet, independent
    of the input word and the running time. -/
def code {Q : Type} [Fintype Q] (q : Q) := (Fintype.equivFin Q q).val

theorem code_inj {Q : Type} [Fintype Q] : Function.Injective (@code Q _) :=
  fun _ _ h => (Fintype.equivFin Q).injective (Fin.ext h)

/-- A finite lookup is a fixed term built out of literal constants and tests,
    not a new random-access instruction. -/
theorem finiteSelect {Q : Type} [Fintype Q] {q : X → Q}
    (key : U m Γ (fun x => code (q x))) (values : Q → X → ℕ)
    (program : ∀ a, U m Γ (values a)) : U m Γ (fun x => values (q x) x) := by
  have lookup (S : Finset Q) : U m Γ (fun x => if q x ∈ S then values (q x) x else 0) := by
    induction S using Finset.induction_on with
    | empty => simpa using (U.const (m := m) (Γ := Γ) 0)
    | insert a S _ ih =>
      refine (chooseNat key (U.const (code a)) (program a) ih).congr ?_
      intro x
      by_cases ha : q x = a
      · simp [ha]
      · have ne : code (q x) ≠ code a := fun eq => ha (code_inj eq)
        simp [ha,ne]
  simpa using lookup univ

theorem finiteMap {Q : Type} [Fintype Q] {q : X → Q}
    (key : U m Γ (fun x => code (q x))) (f : Q → ℕ) : U m Γ (fun x => f (q x)) :=
  finiteSelect key (fun a _ => f a) (fun a => U.const (f a))

theorem finitePair {Q A : Type} [Fintype Q] [Fintype A] {q : X → Q} {a : X → A}
    (state : U m Γ (fun x => code (q x))) (sym : U m Γ (fun x => code (a x)))
    (f : Q → A → ℕ) : U m Γ (fun x => f (q x) (a x)) :=
  finiteSelect state (fun s x => f s (a x)) (fun s => finiteMap sym (f s))

end
end Multi.Hard
