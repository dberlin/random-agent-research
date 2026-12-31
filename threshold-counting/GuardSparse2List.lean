module

public import GuardSparse2Clock
public import GuardSparse2Prefix

@[expose] public section

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000
open ProjectionGuard.Sparse2

variable {ι D K : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] {d : ℕ} {L E : ι → D → ℚ} {θ : ι → ℚ}
    {β : K → ι → ℚ} {τ : K → ℚ} {ε : ℚ}

variable (L E θ β τ) (sparse : SparseDiff (realRows L) (realRows E) d) (μ : D → Bool → ℚ)

/-- The measured accuracy drives the prefix calls. The measured length controls
all draws; only the public result index is transported. -/
def sparseStored (he : 0 < ε) (n : ℕ) (a : Roster (K → Bool)) (p : ℕ × ℚ)
    (hp : p = (GuardList.length (K → Bool) ε, GuardList.accuracy D (K → Bool) ε)) :
    Counted (Fin (GuardList.length (K → Bool) ε) → D → Bool) :=
  let run := sparseChoose L E θ β τ sparse μ n
    (ξ := p.2) (by rw [hp]; exact GuardList.accuracy_pos D (K → Bool) he)
  let xs := csample μ run a p.1
  ⟨fun i => xs.val (Fin.cast (congrArg Prod.fst hp).symm i), xs.cost⟩

lemma sparseStored_eq (he : 0 < ε) (n : ℕ) (a : Roster (K → Bool)) (p : ℕ × ℚ)
    (hp : p = (GuardList.length (K → Bool) ε, GuardList.accuracy D (K → Bool) ε)) :
    sparseStored L E θ β τ sparse μ he n a p hp =
      csample μ (sparseChoose L E θ β τ sparse μ n
        (GuardList.accuracy_pos D (K → Bool) he)) a (GuardList.length (K → Bool) ε) := by
  subst p
  rfl

def sparseList (he : 0 < ε) : Counted (Fin (GuardList.length (K → Bool) ε) → D → Bool) :=
  let setup := singleSetup D K (sourceSize L E θ β τ μ ε) ε
  let xs := sparseStored L E θ β τ sparse μ he setup.val.1 setup.val.2.1 setup.val.2.2
    (congrArg (fun z => z.2.2) (singleSetup_val D K (sourceSize L E θ β τ μ ε) ε))
  ⟨xs.val, setup.cost + xs.cost⟩

lemma sparseList_cost (he : 0 < ε) (h1 : ε ≤ 1) :
    (sparseList L E θ β τ sparse μ he).cost ≤ (base L E θ β τ μ ε)^(exponent7 * 2^d) := by
  let T := base L E θ β τ μ ε
  let U := (runSize T d)^2
  have h := budget_of_base (L := L) (E := E) (θ := θ) (β := β) (τ := τ) (μ := μ) he h1 (le_refl T)
  have hsu : runSize T d ≤ U := Nat.le_self_pow (by decide) _
  have ht := (le_size d h.two).trans hsu
  have hu := h.two.trans ht
  have hn : sourceSize L E θ β τ μ ε ≤ T := by unfold T base; omega
  have hv : Fintype.card D ≤ sourceSize L E θ β τ μ ε := by unfold sourceSize; omega
  have hb := sparseChoose_bound h (single_precision h) sparse hv hn
    (GuardList.accuracy_pos D (K → Bool) he)
  have hm := (length_bound h).trans ((size_ge d h.two (by decide)).trans hsu)
  have hs := (csample_cost μ _ (GuardList.labelTable K).val (fun i b => Fits.ofBits ((h.weights i b).trans ht)) hb.cost hb.fits _).trans
    (sample_poly hu (h.cols.trans ht) (h.labels.trans ht) hm le_rfl le_rfl)
  have hp := (singleSetup_cost D K h.two hn h.cols h.labels (Fits.ofBits h.bits)).trans
    ((size_ge d h.two (by decide)).trans hsu)
  have heq : U^81 = T^(exponent7 * 2^d) := by
    unfold U exponent7
    rw [size_pow, ← pow_mul, ← pow_mul]
    congr 1; ring
  have : Fact (2 ≤ U) := ⟨hu⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl U)
  simp only [sparseList, sparseStored_eq, singleSetup_val]
  exact (Nat.add_le_add hp hs).trans ((Pw.bound1 U _ hu (by decide)).trans_eq heq)

/-- **Theorem 7**, with an actual supported sample, the finer draw length,
all subsequent events simultaneously, and both cost estimates. -/
theorem sparse_list_clock [Nonempty K] (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    (he : 0 < ε) (h1 : ε ≤ 1) :
    let r := Module.finrank ℝ (Submodule.span ℝ (Set.range (realRows L)))
    let n := sourceSize L E θ β τ μ ε
    let run := sparseList L E θ β τ sparse μ he
    0 < GuardList.length (K → Bool) ε ∧
    (∀ j, 0 < wordMass (A := fun _ : D => Bool) μ (run.val j)) ∧
    (∀ event : (K → Bool) → Bool,
      let f := event ∘ GuardList.answer L E θ β τ
      |eventFrequency (A := fun _ : D => Bool) run.val f - eventMass (A := fun _ : D => Bool) μ f| ≤ ε) ∧
    run.cost ≤ (base L E θ β τ μ ε)^(exponent7 * 2^d) ∧
    (base L E θ β τ μ ε)^(exponent7 * 2^d) ≤
      (n^(r + Fintype.card K) + ⌈1/ε⌉₊)^((15*exponent7) * 2^d) := by
  intro r n run
  have coarse := coarse_base (L := L) (E := E) (θ := θ) (β := β) (τ := τ) (ε := ε) (μ := μ)
    (r := r) independentSet_card_le (le_refl n)
  have hc := Nat.pow_le_pow_left coarse (exponent7 * 2^d)
  rw [← pow_mul, ← Nat.mul_assoc] at hc
  refine ⟨GuardList.length_pos _ he, ?_, ?_, sparseList_cost L E θ β τ sparse μ he h1, hc⟩
  · unfold run sparseList
    simp only [sparseStored_eq, singleSetup_val, csample_val]
    exact (sparseChoose_sample L E θ β τ sparse μ hw total (sourceSize L E θ β τ μ ε) he h1).1
  · intro event
    unfold run sparseList
    simp only [sparseStored_eq, singleSetup_val, csample_val]
    exact ((sparseChoose_sample L E θ β τ sparse μ hw total (sourceSize L E θ β τ μ ε) he h1).2 event).2

#print axioms sparseList_cost
#print axioms sparse_list_clock
end
end ThresholdCounting.Gcost
