module
public import GuardCertifiedClock
public import GcostFinal

@[expose] public section
namespace ThresholdCounting.Gcost.CertifiedRows
open Finset Counted Guard7 ProjectionGuard ProjectionGuard.GuardPanel ProductPanel
open scoped Classical
noncomputable section

abbrev Packet (I J K : Type) := (I → J → ℚ) × (I → J → ℚ) × (I → ℚ) × (K → I → ℚ) × (K → ℚ)

variable {F J : Type} [Fintype F] [Fintype J]
  {I K : F → Type} [∀ f, Fintype (I f)] [∀ f, Fintype (K f)]
  (L E : ∀ f, I f → J → ℚ) (θ : ∀ f, I f → ℚ) (β : ∀ f, K f → I f → ℚ) (τ : ∀ f, K f → ℚ)
  (M U : ∀ f, I f → ℕ) (N V : ∀ f, K f → ℕ) (μ : J → Bool → ℚ) (ε : ℚ)

def records (f : F) : Packet (I f) J (K f) :=
  (scale (L f) (M f),scale (E f) (M f),offset (θ f) (M f),scale (β f) (N f),offset (τ f) (N f))

def largest := univ.sup fun f => fine (L f) (E f) (θ f) (β f) (τ f) (M f) (U f) (N f) (V f) μ ε

lemma member (f : F) : fine (L f) (E f) (θ f) (β f) (τ f) (M f) (U f) (N f) (V f) μ ε ≤
    largest L E θ β τ M U N V μ ε :=
  le_sup (f:=fun i => fine (L i) (E i) (θ i) (β i) (τ i) (M i) (U i) (N i) (V i) μ ε) (mem_univ f)

lemma member_paid (f : F) : Paid (L f) (E f) (θ f) (β f) (τ f) (M f) (N f) μ ε
    (largest L E θ β τ M U N V μ ε) :=
  paid (L f) (E f) (θ f) (β f) (τ f) (M f) (U f) (N f) (V f) μ ε
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (member L E θ β τ M U N V μ ε f)))

abbrev joint := familyBase (fun f => scale (L f) (M f)) (fun f => scale (E f) (M f))
  (fun f => offset (θ f) (M f)) (fun f => scale (β f) (N f)) (fun f => offset (τ f) (N f)) μ ε

lemma joint_le [Nonempty F] (hb : ∀ f, Valid (L f+E f) (θ f) (M f) (U f))
    (ht : ∀ f, Valid (β f) (τ f) (N f) (V f)) :
    joint L E θ β τ M N μ ε ≤ largest L E θ β τ M U N V μ ε ^ 14 := by
  let X := largest L E θ β τ M U N V μ ε
  obtain ⟨i⟩ := ‹Nonempty F›
  have big : 2 ≤ X := (member_paid L E θ β τ M U N V μ ε i).big
  have scaled (f : F) : scaledBase (L f) (E f) (θ f) (β f) (τ f) (M f) (N f) μ ε ≤ X^12 :=
    (fine_bound _ _ _ _ _ _ _ _ _ _ _ (hb f) (ht f)).trans
      (Nat.pow_le_pow_left (member L E θ β τ M U N V μ ε f) _)
  unfold joint familyBase nMax
  refine le_trans (b:=X^12 + X^12 + X^12) (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
  · exact Finset.sup_le fun f _ => (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (scaled f))
  · exact Finset.sup_le fun f _ => (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (scaled f))
  · obtain ⟨f,_,eq⟩ := Finset.exists_mem_eq_sup (s:=univ) univ_nonempty
      (fun f => termsA (scale (L f) (M f)))
    rw [eq]
    exact (Nat.le_add_left _ _).trans (scaled f)
  · calc X^12 + X^12 + X^12 ≤ X^12 * 4 := by omega
      _ ≤ X^12 * X^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big 2)
      _ = X^14 := (pow_add X 12 2).symm

variable [DecidableEq F]

/-- Hoist seven family lookups before filling the complete scaled record. -/
def bank : Counted (∀ f, Packet (I f) J (K f)) :=
  Families.cfillD (Q:=fun f => Packet (I f) J (K f)) (fun f => do
    tick (7*Fintype.card F)
    prepare (L f) (E f) (θ f) (β f) (τ f) (M f) (N f))
    (fun f => (L f,E f,θ f,β f,τ f)) (panelOrder F).items

lemma bank_val : (bank L E θ β τ M N).val = records L E θ β τ M N := by
  rw [bank,Families.cfillD_val _ _ (panelOrder F)]
  funext f
  rw [bind_val,prepare_val]
  rfl

lemma bank_cost : (bank L E θ β τ M N).cost ≤
    Fintype.card F * (7*Fintype.card F + largest L E θ β τ M U N V μ ε ^ 12 + 1) := by
  unfold bank
  refine (Families.cfillD_cost _ _ _ (c:=7*Fintype.card F + largest L E θ β τ M U N V μ ε ^ 12)
    ?_).trans_eq (by rw [Order.length])
  intro f
  rw [bind_cost,tick_cost]
  exact Nat.add_le_add_left (member_paid L E θ β τ M U N V μ ε f).prepare_cost _

end
end ThresholdCounting.Gcost.CertifiedRows
