module
public import GuardCertifiedBudget
public import GcostList

@[expose] public section
namespace ThresholdCounting.Gcost.CertifiedRows
open Finset Counted Guard7 ProjectionGuard ProjectionGuard.GuardPanel ProductPanel
open scoped Classical
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (L E : I → J → ℚ) (θ : I → ℚ) (β : K → I → ℚ) (τ : K → ℚ)
    (M U : I → ℕ) (N V : K → ℕ) {d : ℕ} (hd : ∀ i, (rowSupport (realRows E) i).card ≤ d)
    (μ : J → Bool → ℚ) {ε : ℚ} (he : 0 < ε)

omit [Fintype K] in
lemma answer_eq (hm : ∀ i, 0 < M i) (hn : ∀ k, 0 < N k) :
    GuardList.answer (scale L M) (scale E M) (offset θ M) (scale β N) (offset τ N) =
      GuardList.answer L E θ β τ := by
  funext x
  unfold GuardList.answer
  rw [scale_add,scale_test (L+E) θ M hm,scale_test β τ N hn]

/-- Both guarded algorithms reuse the same five prepared dictionaries.
The remaining work may use either row locality or sparse differences. -/
lemma prices [Nonempty K] (hb : Valid (L+E) θ M U) (ht : Valid β τ N V)
    {c : ℕ} (cost : c ≤ scaledBase L E θ β τ M N μ ε ^ (exponent7*2^d)) :
    (prepare L E θ β τ M N).cost + c ≤ fine L E θ β τ M U N V μ ε ^ ((13*exponent7)*2^d) ∧
    (prepare L E θ β τ M N).cost + c ≤ coarse L E θ β τ M U N V μ ε ^ ((166*exponent7)*2^d) := by
  have prep := paid L E θ β τ M U N V μ ε (le_refl _)
  have step : 1 ≤ exponent7 * 2^d := Nat.mul_pos (by decide) Nat.one_le_two_pow
  have hf := fine_bound L E θ β τ M U N V μ ε hb ht
  have le : input L E θ β τ M U N V μ ε ≤ fine L E θ β τ M U N V μ ε :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨le',hc⟩ := coarse_bound L E θ β τ M U N V μ ε hb
  constructor
  · rw [Nat.mul_assoc 13]
    exact combine prep.prepare_cost cost hf (prep.big.trans le) le le_rfl step
  · rw [Nat.mul_assoc 166]
    exact combine prep.prepare_cost cost hc (prep.big.trans le') le' (by decide) step

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- All five dictionaries are those built by `prepare`. The equality is
    used only to transport the sparsity proof to that computed residual. -/
def consume (data : (I → J → ℚ) × (I → J → ℚ) × (I → ℚ) × (K → I → ℚ) × (K → ℚ))
    (eq : data.2.1 = scale E M) :=
  rationalList data.1 data.2.1 data.2.2.1 data.2.2.2.1 data.2.2.2.2
    (d:=d) (by rw [eq]; exact sparse E M hd) μ he

def run :=
  let p := prepare L E θ β τ M N
  let r := consume E M hd μ he p.val (congrArg (fun z => z.2.1) (prepare_val L E θ β τ M N))
  (⟨r.val,p.cost + r.cost⟩ : Counted (Fin (GuardList.length (K → Bool) ε) → J → Bool))

lemma run_eq :
    let r := rationalList (scale L M) (scale E M) (offset θ M) (scale β N) (offset τ N)
      (sparse E M hd) μ he
    run L E θ β τ M N hd μ he = ⟨r.val,(prepare L E θ β τ M N).cost + r.cost⟩ := by
  simp only [run,prepare_val]
  rfl

/-- Theorem 7 for supplied row multiples and final-score bounds, including
    certificates exploiting cancellation. Both clocks apply to the same
    supported output. Neither patch data nor an independent-set roster is
    supplied. The fine base uses B-star and A of the *original* instance. -/
theorem certified_guard [Nonempty K] (hb : Valid (L+E) θ M U) (ht : Valid β τ N V)
    (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1) (h1 : ε ≤ 1) :
    let out := run L E θ β τ M N hd μ he
    0 < GuardList.length (K → Bool) ε ∧
    (∀ j, 0 < wordMass (A:=fun _ : J => Bool) μ (out.val j)) ∧
    (∀ event : (K → Bool) → Bool,
      let f := event ∘ GuardList.answer L E θ β τ
      |eventFrequency (A:=fun _ : J => Bool) out.val f - eventMass (A:=fun _ : J => Bool) μ f| ≤ ε) ∧
    out.cost ≤ fine L E θ β τ M U N V μ ε ^ ((13*exponent7)*2^d) ∧
    out.cost ≤ coarse L E θ β τ M U N V μ ε ^ ((166*exponent7)*2^d) := by
  have alg := rational_list_clock (scale L M) (scale E M) (offset θ M) (scale β N) (offset τ N)
    (sparse E M hd) μ hw total he h1
  obtain ⟨pos,supp,accurate,cost,_⟩ := alg
  rw [answer_eq L E θ β τ M N hb.pos ht.pos] at accurate
  rw [run_eq]
  exact ⟨pos,supp,accurate,prices L E θ β τ M U N V μ hb ht cost⟩

end
end ThresholdCounting.Gcost.CertifiedRows
