module

public import GuardDifferenceBank
public import FamilyStored

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.CertifiedRows.Differences
open Counted ProductPanel ProjectionGuard ProjectionGuard.GuardPanel ProjectionGuard.Sparse2

variable {F J : Type} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J] [Nonempty F]
    {I K : F → Type} [∀ f, Fintype (I f)] [∀ f, Fintype (K f)]
    [∀ f, DecidableEq (I f)] [∀ f, DecidableEq (K f)]
    (L E : ∀ f, I f → J → ℚ) (θ : ∀ f, I f → ℚ) (β : ∀ f, K f → I f → ℚ) (τ : ∀ f, K f → ℚ)
    (M U : ∀ f, I f → ℕ) (N V : ∀ f, K f → ℕ) {d : ℕ}
    (pins : ∀ f, SparseDiff (realRows (L f)) (realRows (E f)) d)
    (μ : J → Bool → ℚ) {ε : ℚ} (he : 0 < ε)
    (hb : ∀ f, Valid (L f+E f) (θ f) (M f) (U f))

/-- Theorem 7, including both extensions: one list for separate families,
each with its own independent-set pins and score-width bounds. The event
is on the unscaled rational circuit in a single family. -/
theorem separate_differences (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    (h1 : ε ≤ 1) (top : ∀ f, Valid (β f) (τ f) (N f) (V f)) :
    let z := build L E θ β τ M N pins μ he (fun f => (hb f).pos)
    z.val.length = familyLen K ε ∧ 0 < z.val.length ∧
    (∀ x ∈ z.val, 0 < wordMass (A:=fun _ : J => Bool) μ x) ∧
    (∀ f (event : (K f → Bool) → Bool),
      let p := event ∘ GuardList.answer (L f) (E f) (θ f) (β f) (τ f)
      |eventFrequency (A:=fun _ : J => Bool) z.val.get p - eventMass (A:=fun _ : J => Bool) μ p| ≤ ε) ∧
    z.cost ≤ Fintype.card F^650 * largest L E θ β τ M U N V μ ε ^ ((15*familyExponent)*2^d) := by
  intro z
  let pos := fun f => (hb f).pos
  let run := scaled L E θ β τ M N pins μ he pos
  have same : z.val = run.val := by
    have projected := congrArg Counted.val (split L E θ β τ M N pins μ he pos)
    exact projected
  obtain ⟨tape,len,live,supp,acc,_⟩ := SparseFamily.families_list_clock
    (fun f => scale (L f) (M f)) (fun f => scale (E f) (M f)) (fun f => offset (θ f) (M f))
    (fun f => scale (β f) (N f)) (fun f => offset (τ f) (N f))
    (fun f => transport (L f) (E f) (M f) (pos f) (pins f)) μ hw total he h1
  refine ⟨(congrArg List.length same).trans len,live.trans_eq (congrArg List.length same).symm,?_,?_,
    bank_clock L E θ β τ M U N V pins μ he pos hb top h1 len⟩
  · rw [same.trans tape]
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact supp j
  intro f event p
  have a := acc f event
  unfold outputs at a
  rw [answer_eq (L f) (E f) (θ f) (β f) (τ f) (M f) (N f) (hb f).pos (top f).pos] at a
  rw [same.trans tape]
  have read (m : ℕ) (xs : Fin m → J → Bool) :
      eventFrequency (A:=fun _ : J => Bool) (List.ofFn xs).get p =
        eventFrequency (A:=fun _ : J => Bool) xs p := by
    have rev := FamilyStored.frequency_reverse (A:=fun _ : J => Bool) (List.ofFn xs).get p
    rw [List.ofFn_get] at rev
    exact rev.symm.trans (FamilyStored.frequency_reverse xs p)
  rw [read]
  exact a

end ThresholdCounting.Gcost.CertifiedRows.Differences
