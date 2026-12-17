module
public import CommonProof

@[expose] public section
namespace Adjacent.Common
open Finset Filter Layout Protocol Machine DistNP Adjacent.Runtime Compute
variable {b : ℕ}

/-- This event is evaluated on the executable Boolean family, not on the
row verifier or on an event a selector can recognize. -/
def Selects (kind : Frequency) (b d : ℕ) :=
  ∃ (e : ℕ) (A : Selector (clock e)) (c : ℕ), Selection e A ∧
    kind.lengths (fun N =>
      Fintype.card (Word N × Word (clock e N)) ≤
        N^c * count (fun z : Word N × Word (clock e N) =>
          Certificate (family b N) z.1 (A N z) ∧ (A N z).card ≤ budgetAt b N + d))

theorem selects_iff (kind : Frequency) (b d : ℕ) : Selects kind b d ↔ SolvesAt kind b d := by
  have k (N : ℕ) : budgetAt b N = K b N := by unfold budgetAt K; congr 1
  simp only [Selects,SolvesAt,Noticeable,NotSmall,family_spec,k]
  constructor
  · rintro ⟨e,A,c,sub,ok⟩
    exact ⟨e,A,sub,c,ok⟩
  rintro ⟨e,A,sub,c,ok⟩
  exact ⟨e,A,c,sub,ok⟩

/-- The same explicit parameter b fixes the evaluator, the certificate
complexity, both average-case games and the all-input deterministic mask. -/
def Characterization (ε : ℝ) :=
  ∃ b e : ℕ, 2 ≤ b ∧
    (∀ N, Exact (family b N) (budgetAt b N) ∧
      (budgetAt b N : ℝ) ≤ (N : ℝ)^(1/2+ε) ∧
      (∀ s ≤ N+2000, base b s ≤ clock e N ∧
        ∀ m ≤ N, payload s + body s m ≤ clock e N) ∧
      ∀ x, totalWork b N x ≤ clock e N ∧
        let mask := univ.filter fun i => maskWord b N x i = true
        Certificate (family b N) x mask ∧ mask.card ≤ budgetAt b N+2) ∧
    (Selects .eventual b 0 ↔ ∀ L, NP L → ∀ D, HeurBPP L D) ∧
    (Selects .eventual b 1 ↔ ¬∃ f, InfinitelyOftenOneWay f) ∧
    (Selects .infinitelyOften b 1 ↔ ¬∃ f, OneWay f)

theorem assemble (ε : ℝ) (he : 0 < ε) (np : NP Reverse.language)
    (hi : ComputableLength Hash.inputBits) (ho : ComputableLength Hash.outputBits)
    (program : ∃ p d, ∀ n x, Machine.output p n (List.ofFn x) (fun _ => false) (clock d n) =
      some (List.ofFn (ProductLift.eval n x))) : Characterization ε := by
  obtain ⟨b,e,hb,physical⟩ := physical_runtime ε he
  have h : 0 < b := by omega
  obtain ⟨eventual,io⟩ := inversion_iff h hi ho program
  exact ⟨b,e,hb,physical,(selects_iff ..).trans ⟨decision_forward h,decision_reverse h np⟩,
    (selects_iff ..).trans eventual,(selects_iff ..).trans io⟩

#print axioms selects_iff
#print axioms assemble
end Adjacent.Common
