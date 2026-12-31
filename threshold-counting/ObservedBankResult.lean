module

public import ObservedBankPrice

@[expose] public section
noncomputable section
namespace ThresholdCounting.Recover.Observed.Bank
open ProductPanel ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.Gcost

variable {F : Type} {K : F → Type} {d v : ℕ} [Fintype F] [DecidableEq F] [Nonempty F]
    [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)] (B : Bank K d v) (L E : ∀ f, B.Mat f)

/-- Theorems 7–8, simultaneous observed-input form. Recovery is additive,
not a subroutine of each conditional estimate. Only the selected circuit's
observed rows, its event and the printed list are needed for a reply. -/
theorem responses (h : B.Valid L E) :
    let H := Fintype.card F
    let z := B.build
    z.val.length = familyLen K B.ε ∧ 0 < z.val.length ∧
    (∀ x ∈ z.val, 0 < wordMass (A:=fun _ : Fin v => Bool) B.μ x) ∧
    ∀ (fo : Order F) (f : F) (ko : Order (K f)) (po : Order (K f → Bool))
      (event : (K f → Bool) → Bool),
      let p := (B.gate f).accept event
      let a := B.ask fo f ko z.val (Certified.Records.truth ko po event)
      a.val = eventFrequency (A:=fun _ : Fin v => Bool) z.val.get p ∧
      a.val ∈ Set.Icc (0:ℚ) 1 ∧ |a.val - eventMass (A:=fun _ : Fin v => Bool) B.μ p| ≤ B.ε ∧
      z.cost + a.cost ≤ H*(8*H+(B.recovery L+B.size^11)+1) +
        H^650 * (B.size+B.overhead L)^(12*((familyExponent+2)*2^d)) := by
  intro H z
  obtain ⟨i⟩ := ‹Nonempty F›
  have alg := Query.guarded_families (I:=fun f => Fin (B.s f)) L E B.θ B.β B.τ
    (fun f => support_of_rows _ (h f).rows) B.μ (h i).law (h i).total B.pos (h i).one
  rw [← B.publish_eq L E h] at alg
  obtain ⟨len,live,supp,_,read⟩ := alg
  refine ⟨len,live,supp,fun fo f ko po event => ?_⟩
  intro p a
  have accept : p = event ∘ GuardList.answer (L f) (E f) (B.θ f) (B.β f) (B.τ f) := by
    funext x
    change event (test (B.β f) (B.τ f) (test (B.W f) (B.θ f) x)) = _
    rw [show B.W f = L f + E f from (h f).sum]
    rfl
  obtain ⟨eq,price⟩ := B.query L E h fo f ko z.val (Certified.Records.truth ko po event)
  obtain ⟨value,unit,acc,fee⟩ := read fo f ko po event
  have out : a.val = eventFrequency (A:=fun _ : Fin v => Bool) z.val.get p := by
    rw [accept]
    exact eq.trans value
  refine ⟨out,?_,?_,?_⟩
  · rw [show a.val = _ from eq]
    exact unit
  · rw [accept,show a.val = _ from eq]
    exact acc
  · change B.recover.cost + (CertifiedRows.outer H v B.publish.val.length + B.publish.cost) + a.cost ≤ _
    rw [Nat.add_assoc]
    have paid := (Nat.add_le_add (Nat.le_refl B.publish.cost) price).trans fee
    have total := B.charge L E h (m:=B.publish.val.length) (a:=B.publish.cost) (b:=a.cost) len paid
    unfold H
    exact Nat.add_le_add (B.recover_cost L E h) total

end ThresholdCounting.Recover.Observed.Bank
