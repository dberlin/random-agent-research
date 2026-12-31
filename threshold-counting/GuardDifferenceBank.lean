module

public import GuardCertifiedDifference
public import GuardCertifiedFamilies
public import GuardSparse2Family

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.CertifiedRows.Differences
open Counted Guard7 ProductPanel ProjectionGuard ProjectionGuard.GuardPanel ProjectionGuard.Sparse2

variable {F J : Type} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]
    {I K : F → Type} [∀ f, Fintype (I f)] [∀ f, Fintype (K f)]
    [∀ f, DecidableEq (I f)] [∀ f, DecidableEq (K f)]
    (L E : ∀ f, I f → J → ℚ) (θ : ∀ f, I f → ℚ) (β : ∀ f, K f → I f → ℚ) (τ : ∀ f, K f → ℚ)
    (M U : ∀ f, I f → ℕ) (N V : ∀ f, K f → ℕ) {d : ℕ}
    (pins : ∀ f, SparseDiff (realRows (L f)) (realRows (E f)) d)
    (μ : J → Bool → ℚ) {ε : ℚ} (he : 0 < ε) (pos : ∀ f i, 0 < M f i)

/-- The pin masks are indexed by the original independent sets. Pulling
them back through the positive multipliers requires no additional masks. -/
def consume (p : ∀ f, Packet (I f) J (K f)) (hp : p = records L E θ β τ M N) :=
  SparseFamily.familyRun (fun f => (p f).1) (fun f => (p f).2.1) (fun f => (p f).2.2.1)
    (fun f => (p f).2.2.2.1) (fun f => (p f).2.2.2.2) (d:=d)
    (by rw [hp]; exact fun f => transport (L f) (E f) (M f) (pos f) (pins f)) μ he

/-- Retrieve and scale each circuit once. The price for retrieving the
five dictionaries in subsequent rounds is charged on the actual length. -/
def build : Counted (List (J → Bool)) :=
  let p := bank L E θ β τ M N
  let r := consume L E θ β τ M N pins μ he pos p.val (bank_val L E θ β τ M N)
  ⟨r.val,p.cost + outer (Fintype.card F) (Fintype.card J) r.val.length + r.cost⟩

abbrev scaled := SparseFamily.familyRun (fun f => scale (L f) (M f)) (fun f => scale (E f) (M f))
  (fun f => offset (θ f) (M f)) (fun f => scale (β f) (N f)) (fun f => offset (τ f) (N f))
  (fun f => transport (L f) (E f) (M f) (pos f) (pins f)) μ he

theorem split :
    let r := scaled L E θ β τ M N pins μ he pos
    build L E θ β τ M N pins μ he pos =
      ⟨r.val,(bank L E θ β τ M N).cost + outer (Fintype.card F) (Fintype.card J) r.val.length + r.cost⟩ := by
  have eq (p) (hp : p = records L E θ β τ M N) :
      consume L E θ β τ M N pins μ he pos p hp = scaled L E θ β τ M N pins μ he pos := by
    subst p
    rfl
  simp only [build,eq]

variable [Nonempty F]

/-- This step needs no rank bound and no individual sparsity of E. The
length bound is on the actual sample, not on a list of candidate pins. -/
theorem bank_clock (hb : ∀ f, Valid (L f+E f) (θ f) (M f) (U f))
    (ht : ∀ f, Valid (β f) (τ f) (N f) (V f)) (h1 : ε ≤ 1)
    (len : (scaled L E θ β τ M N pins μ he pos).val.length = familyLen K ε) :
    (build L E θ β τ M N pins μ he pos).cost ≤
      Fintype.card F^650 * largest L E θ β τ M U N V μ ε ^ ((15*familyExponent)*2^d) := by
  let X := largest L E θ β τ M U N V μ ε
  let H := Fintype.card F
  obtain ⟨i⟩ := ‹Nonempty F›
  have data := member_paid L E θ β τ M U N V μ ε i
  have hh : 1 ≤ H := Fintype.card_pos
  have big : 2 ≤ X := data.big
  have xx : X ≤ H*X := Nat.le_mul_of_pos_left _ hh
  have fee : (scaled L E θ β τ M N pins μ he pos).cost ≤
      Fintype.card F^650 * joint L E θ β τ M N μ ε ^ (familyExponent*2^d) :=
    SparseFamily.familyRun_cost _ _ _ _ _ _ _ he h1
  rw [split]
  refine total_cost big hh (joint_le L E θ β τ M U N V μ ε hb ht) ?_ fee
  refine (Nat.add_le_add (bank_cost L E θ β τ M U N V μ ε) (le_refl _)).trans ?_
  exact outer_cost (big.trans xx) (Nat.le_mul_of_pos_right _ (by omega)) xx (data.cols.trans xx)
    (len.le.trans (rounds_bound L E θ β τ M U N V μ he))

end ThresholdCounting.Gcost.CertifiedRows.Differences
