module

public import RecoverCompose
public import RecoverCostFinal
public import RecoverLength
public import RecoverField
public import GcostList

/-! Theorem 8 followed by Theorem 7. The observed matrix alone is supplied.
The error support certificate is derived from recovery even off promise. -/
@[expose] public section
namespace ThresholdCounting.Recover
open Finset Matrix Submodule ImplicitRecovery ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.Gcost
open scoped Classical
noncomputable section

variable {s v : ℕ} {W L E : Matrix (Fin s) (Fin v) ℚ} {d γ r : ℕ}
  {K : Type} [Fintype K] [DecidableEq K] {ε : ℚ}

theorem support_of_rows (E : Matrix (Fin s) (Fin v) ℚ)
    (he : ∀ i, hammingNorm (E.row i) ≤ d) (i : Fin s) :
    (rowSupport (realRows E) i).card ≤ d := by
  have hi := he i
  rw [hammingNorm] at hi
  refine le_trans (card_le_card ?_) hi
  intro j hj
  obtain ⟨hj, hn⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj, fun hz => hn (by change E i j = 0 at hz; simp [realRows, hz])⟩

variable (W d γ) (θ : Fin s → ℚ) (β : K → Fin s → ℚ) (τ : K → ℚ) (μ : Fin v → Bool → ℚ)

/-- Input length charging `W` once. The decomposition, rank, and orientation
are not part of the encoding. -/
def circuitSize (ε : ℚ) := 2 + inputSize W d γ + Fintype.card K + (∑ i, scalarBits (θ i)) +
    (∑ l, (scalarBits (τ l) + ∑ i, scalarBits (β l i))) +
    (∑ j, ∑ b, scalarBits (μ j b)) + scalarBits ε

/-- Feed the stored decomposition to the single-family list algorithm. The
proof of sparsity is erased, and both costs are added exactly once. -/
def implicitList (he : 0 < ε) : Counted (Fin (GuardList.length (K → Bool) ε) → Fin v → Bool) :=
  let recov := crecover W d γ
  let rows : ∀ i, hammingNorm (recov.val.2.row i) ≤ d := by
    unfold recov
    rw [crecover_val]
    exact (output_sparse W d γ).1
  let xs := rationalList recov.val.1 recov.val.2 θ β τ (support_of_rows _ rows) μ he
  ⟨xs.val, recov.cost + xs.cost⟩

variable {W d γ}

private theorem implicitList_eq (he : 0 < ε) (h : (crecover W d γ).val = (L,E))
    (her : ∀ i, hammingNorm (E.row i) ≤ d) :
    implicitList W d γ θ β τ μ he =
      let xs := rationalList L E θ β τ (support_of_rows E her) μ he
      ⟨xs.val, (crecover W d γ).cost + xs.cost⟩ := by
  have go (p : Matrix (Fin s) (Fin v) ℚ × Matrix (Fin s) (Fin v) ℚ)
      (hp : p = (L,E)) (hs : ∀ i, hammingNorm (p.2.row i) ≤ d) :
      rationalList p.1 p.2 θ β τ (support_of_rows p.2 hs) μ he =
        rationalList L E θ β τ (support_of_rows E her) μ he := by subst p; rfl
  unfold implicitList
  dsimp only
  rw [go _ h (by rw [h]; exact her)]

omit [DecidableEq K] in
private lemma observed_dimensions {N : ℕ} (h : circuitSize W d γ θ β τ μ ε = N) :
    2 ≤ N ∧ inputSize W d γ ≤ N ∧ s + 2 ≤ N ∧ v ≤ N ∧
      (∑ i, ∑ j, scalarBits (W i j)) ≤ N := by
  unfold circuitSize inputSize at h
  unfold inputSize
  omega

omit [DecidableEq K] in
private lemma guarded_length {N : ℕ} (h : circuitSize W d γ θ β τ μ ε = N)
    (hn : 2 ≤ N)
    (pair : (∑ i, ∑ j, scalarBits (L i j)) + (∑ i, ∑ j, scalarBits (E i j)) ≤ N^10) :
    sourceSize L E θ β τ μ ε ≤ N^11 := by
  have hsmall := Nat.le_self_pow (by decide : 10 ≠ 0) N
  have twice : N^10 + N^10 ≤ N^11 := by
    rw [← mul_two, pow_succ N 10]
    exact Nat.mul_le_mul_left _ hn
  refine le_trans ?_ twice
  unfold sourceSize gdata
  simp only [Fintype.card_fin]
  unfold circuitSize inputSize at h
  omega

private lemma widen_recovery {m N x y a : ℕ} (size : m ≤ N)
    (fee : a ≤ x * m^y) : a ≤ x * N^y :=
  fee.trans (Nat.mul_le_mul_left x (Nat.pow_le_pow_left size y))

omit [DecidableEq K] in
private lemma guarded_coarse [Nonempty K] (hr : L.rank = r) (E : Matrix (Fin s) (Fin v) ℚ) (ε : ℚ) :
    base L E θ β τ μ ε ≤
      (sourceSize L E θ β τ μ ε ^ (r + Fintype.card K) + ⌈1/ε⌉₊)^15 := by
  have hrank : Module.finrank ℝ (span ℝ (Set.range (realRows L))) = r := by
    change Module.finrank ℝ (span ℝ (Set.range (L.map (Rat.castHom ℝ)).row)) = _
    rw [← rank_eq_finrank_span_row, rank_cast_real, hr]
  exact coarse_base (L:=L) (E:=E) (θ:=θ) (β:=β) (τ:=τ) (ε:=ε) (μ:=μ) (r:=r)
    (fun I => (Guard7.independentSet_card_le I).trans_eq hrank) (le_refl _)

/-- The supported list for the original two layers and all output events,
with the additive and the rank-coarsened bit bounds. -/
theorem implicit_list_clock [Nonempty K] (hW : W = L + E) (hr : L.rank = r)
    (her : ∀ i, hammingNorm (E.row i) ≤ d) (hec : ∀ j, hammingNorm (E.col j) ≤ γ)
    (hd : (DistanceAbove (span ℚ (Set.range L.row)) (2 * d) ∧
           DistanceAbove (span ℚ (Set.range L.col)) (2 * γ * (r + 1))) ∨
          (DistanceAbove (span ℚ (Set.range L.col)) (2 * γ) ∧
           DistanceAbove (span ℚ (Set.range L.row)) (2 * d * (r + 1))))
    (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1) (he : 0 < ε) (h1 : ε ≤ 1) :
    let N := circuitSize W d γ θ β τ μ ε
    let xs := implicitList W d γ θ β τ μ he
    let B := GuardPanel.star (realRows L) (bits W θ) (bits β τ)
    0 < GuardList.length (K → Bool) ε ∧
    (∀ j, 0 < wordMass (A := fun _ : Fin v => Bool) μ (xs.val j)) ∧
    (∀ event : (K → Bool) → Bool,
      let f := fun x => event (test β τ (test W θ x))
      |eventFrequency (A := fun _ : Fin v => Bool) xs.val f -
        eventMass (A := fun _ : Fin v => Bool) μ f| ≤ ε) ∧
    xs.cost ≤ ((r+2)^(r+1))^4000 * N^10000 +
      (N + (B + ⌈(termsA L : ℚ) / ε⌉₊))^(12 * (exponent7 * 2^d)) ∧
    xs.cost ≤ (N^(r+Fintype.card K) + ⌈1/ε⌉₊)^(14001 * (exponent7 * 2^d)) := by
  obtain ⟨hv, hc⟩ := recover_cost hW hr her hec hd
  rw [implicitList_eq θ β τ μ he hv her]
  intro N xs B
  obtain ⟨hn,hsize,hs,hvN,hentries⟩ := observed_dimensions (W:=W) (d:=d) (γ:=γ)
    (ε:=ε) (N:=N) θ β τ μ rfl
  have hrN : r + 2 ≤ N := (Nat.add_le_add_right (hr ▸ rank_le_height L : r ≤ s) 2).trans hs
  have hl := recovered_length hW hr her hec hd hn ((Nat.le_add_right _ _).trans hs) hvN hentries
  have hsrc := guarded_length (W:=W) (d:=d) (γ:=γ) (ε:=ε) (N:=N) θ β τ μ rfl hn hl
  have heq : B = widthStar L E θ β τ := by
    unfold B widthStar
    rw [hW]
    rfl
  obtain ⟨hp, hwds, ha, hb, -⟩ := rational_list_clock L E θ β τ (support_of_rows E her) μ hw total he h1
  have hco := guarded_coarse θ β τ μ hr E ε
  refine ⟨hp, hwds, ?_, ?_⟩
  · intro event
    rw [hW]
    exact ha event
  · unfold base at hb hco
    rw [Nat.add_assoc (sourceSize L E θ β τ μ ε), ← heq] at hb hco
    have cost := widen_recovery (N:=N) (x:=((r+2)^(r+1))^4000) (y:=10000) hsize hc
    exact compose_cost (N:=N) (r:=r) (n:=exponent7 * 2^d) hn hrN
      (Fintype.card_pos (α:=K)) (by unfold exponent7; positivity) hsrc cost hb hco

#print axioms implicit_list_clock
end
end ThresholdCounting.Recover
