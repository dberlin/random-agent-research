module

public import ObservedBank
public import GuardCertifiedLoop

@[expose] public section
noncomputable section
namespace ThresholdCounting.Recover.Observed.Bank
open Finset Counted ProductPanel ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.Gcost

variable {F : Type} {K : F → Type} {d v : ℕ} [Fintype F] [∀ f, Fintype (K f)]
    (B : Bank K d v) (L E : ∀ f, B.Mat f)

/-- Two separate maxima, both over the original family, never a product
of widths across different circuits. -/
def overhead := (univ.sup fun f => GuardPanel.star (realRows (L f))
    (bits (B.W f) (B.θ f)) (bits (B.β f) (B.τ f))) +
    ⌈((univ.sup fun f => termsA (L f) : ℕ) : ℚ)/B.ε⌉₊

abbrev fullSize := familyBase (I:=fun f => Fin (B.s f)) L E B.θ B.β B.τ B.μ B.ε

theorem fullSize_le (h : B.Valid L E) : B.fullSize L E ≤ B.size^11 + B.overhead L := by
  have widths (f : F) : widthStar (L f) (E f) (B.θ f) (B.β f) (B.τ f) =
      GuardPanel.star (realRows (L f)) (bits (B.W f) (B.θ f)) (bits (B.β f) (B.τ f)) := by
    have eq : B.W f = L f + E f := (h f).sum
    rw [eq]
    rfl
  unfold fullSize familyBase nMax overhead
  rw [Nat.add_assoc]
  exact Nat.add_le_add (Finset.sup_le fun f _ => B.source L E h f)
    (Nat.add_le_add (Finset.sup_le fun f _ => (widths f).le.trans
      (le_sup (f:=fun i => GuardPanel.star (realRows (L i))
        (bits (B.W i) (B.θ i)) (bits (B.β i) (B.τ i))) (mem_univ f))) le_rfl)

variable [DecidableEq F] [∀ f, DecidableEq (K f)]

omit [∀ f, DecidableEq (K f)] in
theorem sparse (f : F) :
    ∀ i, (rowSupport (realRows (B.recover.val f).2) i).card ≤ d := by
  rw [stored]
  exact support_of_rows _ (B.gate f).sparse

/-- Only the previously filled dictionary is consulted in the family loop. -/
def publish := familyRun (I:=fun f => Fin (B.s f)) (fun f => (B.recover.val f).1)
    (fun f => (B.recover.val f).2) B.θ B.β B.τ B.sparse B.μ B.pos

theorem publish_eq (h : B.Valid L E) : B.publish =
    familyRun (I:=fun f => Fin (B.s f)) L E B.θ B.β B.τ
      (fun f => support_of_rows _ (h f).rows) B.μ B.pos := by
  have eq (p : ∀ f, B.Mat f × B.Mat f) (ep : p = fun f => (L f,E f))
      (hp : ∀ f i, (rowSupport (realRows (p f).2) i).card ≤ d) :
      familyRun (I:=fun f => Fin (B.s f)) (fun f => (p f).1) (fun f => (p f).2)
        B.θ B.β B.τ hp B.μ B.pos = familyRun (I:=fun f => Fin (B.s f)) L E B.θ B.β B.τ
          (fun f => support_of_rows _ (h f).rows) B.μ B.pos := by
    subst p
    rfl
  exact eq _ (B.recover_val L E h) B.sparse

def build : Counted (List (Fin v → Bool)) :=
  let z := B.publish
  ⟨z.val,B.recover.cost + (CertifiedRows.outer (Fintype.card F) v z.val.length + z.cost)⟩

/-- The consumer reads the original observed rows. It does not read any
factorization, rerun the solver, or know the true ranks. -/
def ask (fo : Order F) (f : F) (ko : Order (K f)) (xs : List (Fin v → Bool))
    (table : Certified.Records.Query) : Counted ℚ := do
  tick (10*fo.items.length)
  EmpiricalAnswer.run (Query.row (B.W f) (B.θ f) (B.β f) (B.τ f) ko xs.get table)

omit [Fintype F] [DecidableEq F] in
theorem query (h : B.Valid L E) (fo : Order F) (f : F) (ko : Order (K f))
    (xs : List (Fin v → Bool)) (table : Certified.Records.Query) :
    let a := B.ask fo f ko xs table
    let b := Query.askFamily (I:=fun f => Fin (B.s f)) L E B.θ B.β B.τ fo f ko xs table
    a.val = b.val ∧ a.cost ≤ b.cost := by
  obtain ⟨eq,fee⟩ := stored_sum (I:=Fin (B.s f)) (J:=Fin v) (L:=L f) (E:=E f)
    (W:=B.W f) (h f).sum (B.θ f) (B.β f) (B.τ f) ko xs.get table
  simp only [ask,Query.askFamily,bind_val,bind_cost]
  exact ⟨eq,Nat.add_le_add le_rfl fee⟩

end ThresholdCounting.Recover.Observed.Bank
