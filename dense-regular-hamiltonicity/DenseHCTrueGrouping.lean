module

public import DenseHCRepair
public import DenseHCGlue

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

/-- The margin at scale u uses both a bound on path deletions and the order
cutoff required by the external robust-expansion theorem. -/
def Installable (c τ u : ℝ) (n : ℕ) : Prop :=
  ∀ {V I : Type} [Fintype V] [Nonempty V] [Fintype I]
    {R G F : DGraph V} {p : Labels V I}, n = Nat.card V →
    Blocks R p c u τ → Contains G R → Contains G F → Forest F → Balanced p F → Wired p F →
    arcCount F ≤ min c (u / 2) * Nat.card V → Hamiltonian G

theorem installable (lp : LPY42) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ t : ℝ, 0 < t ∧ ∀ τ : ℝ, 0 < τ → 8 * τ ≤ t →
    ∀ u : ℝ, 0 < u → u ≤ τ → ∃ m : ℕ, ∀ n ≥ m, Installable c τ u n := by
  obtain ⟨t,ht,applyG⟩ := glue lp c hc hc'
  refine ⟨t,ht,?_⟩
  intro τ hp ht' u hu hu'
  obtain ⟨m,yes⟩ := applyG τ hp ht' u hu hu'
  obtain ⟨M,bM⟩ := exists_nat_gt (max ((m : ℝ) / (3 * c)) (max (1 / c) (2 / u)))
  refine ⟨M,?_⟩
  intro n h V I _ _ _ R G F p eq blocks sub act hf bal wire bound
  have big := bM.trans_le (Nat.cast_le.mpr (h.trans_eq eq))
  obtain ⟨a,b⟩ := max_lt_iff.mp big
  obtain ⟨e,f⟩ := max_lt_iff.mp b
  refine yes ?_ ?_ ?_ blocks sub act hf.toPartial bal wire ?_ ?_
  · linarith [(div_lt_iff₀ (by positivity : 0 < 3 * c)).mp a]
  · linarith [(div_lt_iff₀ hc).mp e]
  · linarith [(div_lt_iff₀ hu).mp f]
  · exact bound.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  · linarith [bound.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))]

/-- The true completion statement is for the input graph G, not its factor.
The witness is one threshold and one grouping, independent of a tour. -/
theorem true_grouping {V I : Type} [Fintype V] [Nontrivial V] [Fintype I]
    {K H : ℕ} {G R : DGraph V} {p : Labels V I} {W : Flow V} {C κ c τ u σ : ℝ}
    (legal : Legal false G) (sub : Contains G R) (card : Fintype.card I ≤ K)
    (blocks : Blocks R p c u τ) (uniform : Flow.Uniform W C) (light : Flow.Light W p κ)
    (actual : ∀ i j, 0 < W i j → G i j) (cross : Flow.crossing W p ≤ σ * Nat.card V)
    (hh : 1 < H) (repairAll : Repair K H C κ (min c (u / 2)) σ)
    (fit : ((H ^ (K ^ 2) : ℕ) : ℝ) ≤ σ * Nat.card V)
    (thinSize : budget K (K ^ 2) * H ^ (K ^ 2) < Fintype.card V)
    (installAll : Installable c τ u (Nat.card V)) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ H ^ (K ^ 2) ∧
    (∀ t, (ℓ : ℝ) < Flow.weight W p t → (H : ℝ) * ℓ ≤ Flow.weight W p t) ∧
    ∃ g, Components (Flow.above W p ℓ) g ∧ Imbalance (p.map g) (K ^ 2 * ℓ) ∧
      (Hamiltonian (virtual G (p.map g)) ↔ Hamiltonian G) := by
  obtain ⟨ℓ,hℓ,maxℓ,gap,g,components,imb⟩ := Flow.primary_gap uniform p hh card
  refine ⟨ℓ,hℓ,maxℓ,gap,g,components,imb,?_,(virtual_contains G (p.map g)).tour⟩
  intro yes
  obtain ⟨F,hf,act,bal,wire,small⟩ := repairAll card uniform light legal actual cross
    ((Nat.cast_le.mpr maxℓ).trans fit) hℓ gap components imb
    ((Nat.mul_le_mul_left _ maxℓ).trans_lt thinSize) yes
  exact installAll rfl blocks sub act hf bal wire small

end DenseHC.Factor
