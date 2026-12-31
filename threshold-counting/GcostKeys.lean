module

public import GcostPanel

@[expose] public section

/-! The computed independent sets, their certified signings and the divisor used
for each guarded panel call. This layer is shared by both pinning algorithms. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

variable {ι D K : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] {L E : ι → D → ℚ} {θ : ι → ℚ}
    {β : K → ι → ℚ} {τ : K → ℚ} {μ : D → Bool → ℚ} {ε : ℚ} {T : ℕ}

/-- Generate the independent roster, charging each of its Boolean signings. -/
def cterms (L : ι → D → ℚ) : Counted (Finset (Finset ι)) := do
  let is ← independentRoster L (panelOrder ι).items
  tick ((Fintype.card ι + 1) * ∑ I ∈ is, 2^I.card)
  pure is

lemma cterms_val : (cterms L).val =
    univ.filter (fun I : Finset ι => LinearIndependent ℝ (fun j : I => realRows L j)) := by
  ext I
  simp only [cterms, bind_val, pure_val, independentRoster_spec _ (panelOrder ι).unique,
    Order.complete, subset_univ, mem_filter, mem_univ, true_and]

lemma cterms_sum : (∑ I ∈ (cterms L).val, 2^I.card) = termsA L := by
  rw [cterms_val, ← card_terms, term_card]
  exact sum_subtype _ (fun I : Finset ι => by simp) (fun I : Finset ι => 2^I.card)

omit [DecidableEq K] in
lemma cterms_cost (h : Budget L E θ β τ μ ε T) : (cterms L).cost ≤ T^170 := by
  have : Fact (2 ≤ T) := ⟨h.two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le h.rows
  have := pw_of_le h.a
  have := pw_of_pow (solver_poly h.two h.rows h.cols h.gdata_le).2
  have hc := independentRoster_cost (L := L) (b := gdata L E θ) (fun i j => fits_L i j) _ (panelOrder ι).unique
  rw [Order.length, card_terms] at hc
  have hs : (∑ I ∈ (independentRoster L (panelOrder ι).items).val, 2^I.card) = termsA L := cterms_sum
  simp only [cterms, bind_cost, pure_cost, tick_cost, Nat.add_zero, hs]
  exact (Nat.add_le_add hc le_rfl).trans (Pw.bound1 T _ h.two (by decide))

/-- Attach the soundness proof from the rational test, not a second independence
test on real coefficients. Enumerating the Boolean cube on each accepted set
takes precisely `A` pattern visits, already charged in `cterms`. -/
def indices (L : ι → D → ℚ) : Finset (Term (realRows L)) :=
  let sets := (cterms L).val.attach.image fun I =>
    (⟨I.val, by
      exact (mem_filter.mp (Eq.mp
        (congrArg (fun s : Finset (Finset ι) => I.val ∈ s) (cterms_val (L := L))) I.property)).2⟩ :
          IndependentSet (realRows L))
  sets.sigma fun _ => univ

lemma indices_full : indices L = univ := by
  ext z
  rw [indices, mem_sigma]
  simp only [mem_univ, and_true, iff_true, mem_image]
  have hi : z.1.val ∈ (cterms L).val := by
    rw [cterms_val]; exact mem_filter.mpr ⟨mem_univ _, z.1.property⟩
  exact ⟨⟨z.1.val, hi⟩, mem_attach _ _, Subtype.ext rfl⟩

end
end ThresholdCounting.Gcost
