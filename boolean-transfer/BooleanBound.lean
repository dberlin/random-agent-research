import FormalEntropy
import ListTransfer
import Generator

/-! Both colors of the explicit family. No rectangle, density, or list
estimate is assumed as an input to these theorems. -/
namespace BooleanTransfer
open Finset Filter
open scoped Classical

private theorem all_lists (m : ℕ) (_ : 0 ≤ m) (k : ℝ) (hk : 1 ≤ k)
    (h : GrowingBudget.tower k < m) : GrowingBudget.ListEstimate m k :=
  GrowingBudget.list_of_restriction hk (GrowingBudget.restriction_of_entropy
    (GrowingBudget.entropy_estimate hk h))

private theorem lists_eventually : Bridge.EventualLists :=
  Eventually.of_forall fun m => all_lists m (Nat.zero_le _)

/-- The family has degree at most five and both colors have density 1/2. -/
theorem balanced_quintic {n : ℕ} (hn : 70 ≤ n) :
    Quintic (largeFamily hn) ∧ ∀ c : Bit,
      (univ.filter fun x => largeFamily hn x = c).card * 2 = 2^n := by
  unfold largeFamily
  refine ⟨family_degree _,fun c => ?_⟩
  have hc : Fintype.card (Input (n/70) (width (n/70)) (padding n)) = 2^n := by
    rw [input_size,(layout hn).2.2.2]
  exact (balanced _ (layout hn).2.2.1 c).trans hc

/-- Fixed linear deadline: an exponential number of nodes for either color. -/
theorem both_colors {n k N T : ℕ} (hn : 70 ≤ n) (hm : 70 * 65536 ≤ n) (hk : 1 ≤ k)
    (P : FullProgram n N) (ht : T ≤ k*n) (c : Bit) (hc : Decides hn P T c) :
    2^(n/rate k) ≤ 2*N :=
  complete_size (Bridge.rectangle_of_lists all_lists) hn (by simpa using hm) hk P ht c hc

theorem size_density :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 70 ≤ n, ∀ k ≥ 1, ∀ {N T} (P : FullProgram n N), T ≤ k*n →
      ∀ c : Bit, (∀ x, P.accepts T (wireEquiv _ _ _ x) → largeFamily hn x = c) →
      2^n * (P.accepted T).card^(2*rate k) ≤ (N*2^n)^(2*rate k) :=
  Bridge.eventual_quantitative lists_eventually

theorem semantic_size :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 70 ≤ n, ∀ k ≥ 1, ∀ {N} (P : FullProgram n N) (c : Bit),
      (∀ x t, P.Path (wireEquiv _ _ _ x) P.source P.sink t → largeFamily hn x = c) →
      (∀ x, largeFamily hn x = c →
        ∃ f, P.Reads (wireEquiv _ _ _ x) P.source P.sink f ∧ ∀ i, f i ≤ k) →
      2^(n/rate k) ≤ 2*N :=
  Bridge.eventual_semantic_size lists_eventually

theorem polynomial_size_time (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 70 ≤ n, ∀ {N T} (P : FullProgram n N), N ≤ n^d →
      ∀ c, Decides hn P T c → n * loglog n ≤ 2^55 * T * (logloglog n)^2 :=
  Bridge.eventual_time lists_eventually d

#print axioms balanced_quintic
#print axioms both_colors
#print axioms size_density
#print axioms semantic_size
#print axioms polynomial_size_time
end BooleanTransfer
