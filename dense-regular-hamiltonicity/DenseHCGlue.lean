module

public import DenseHCExposure

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

/-- Fine paired-shore hypotheses in ambient units. -/
structure Blocks {V I : Type} (R : DGraph V) (p : Labels V I) (c u τ : ℝ) : Prop where
  large : ∀ i, 4 * c * Nat.card V ≤ size (p.X i)
  out : ∀ i, ∀ v, p.X i v → 4 * c * Nat.card V ≤ outTo R v (p.Y i)
  inn : ∀ i, ∀ v, p.Y i v → 4 * c * Nat.card V ≤ inFrom R v (p.X i)
  growth : ∀ i, Expansion R (p.X i) (p.Y i) (u * Nat.card V) τ

/-- All parameter choices used by the installation step are external to the
choice of graph and order. In particular the semidegree fraction is fixed
before the expansion range, which precedes the absolute expansion scale. -/
theorem glue (lp : LPY42) (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ t : ℝ, 0 < t ∧ ∀ τ : ℝ, 0 < τ → 8 * τ ≤ t →
    ∀ u : ℝ, 0 < u → u ≤ τ → ∃ m : ℕ,
    ∀ {V I : Type} [Fintype V] [Nonempty V] [Fintype I]
      {G R F : DGraph V} {p : Labels V I},
      (m : ℝ) ≤ 3 * c * Nat.card V → 1 ≤ c * Nat.card V → 2 ≤ u * Nat.card V →
      Blocks R p c u τ → Contains G R → Contains G F → Partial F →
      Balanced p F → Wired p F → arcCount F ≤ c * Nat.card V →
      arcCount F ≤ u * Nat.card V / 2 → Hamiltonian G := by
  obtain ⟨t, ht, h⟩ := quotient_hamiltonian lp (γ := c / 4) (by positivity) (by linarith)
  refine ⟨t, ht, ?_⟩
  intro τ hτ hτ' u hu hu'
  obtain ⟨m, hm⟩ := h (8 * τ) (by positivity) hτ' (u / 4) (by positivity) (by linarith)
  refine ⟨m, ?_⟩
  intro V I _ _ _ G R F p hn hn' hn'' hb hr hg hp bal wire small tiny
  apply install hg hr hp bal wire
  intro a f hf _ d
  obtain ⟨hx,hy⟩ := segment_shores a bal hf d
  let M : ℝ := Nat.card (FreeR p F a)
  let N : ℝ := Nat.card V
  have upper : M ≤ N := size_le (fun i => EndRow F i ∧ p.row i = a)
  have lower : 3 * c * N ≤ M := by
    have hsize : 4 * c * N ≤ M + arcCount F := (hb.large a).trans hx.lost
    change arcCount F ≤ c * N at small
    linarith
  have enough : m ≤ Nat.card (FreeR p F a) := Nat.cast_le.mp (hn.trans lower)
  change Hamiltonian (quotientGraph R (fun i : FreeR p F a => i.val) d.first)
  apply hm enough hx hy (hb.growth a) (hb.out a) (hb.inn a)
  · change τ * size (p.X a) ≤ 8 * τ * M
    have h1 : size (p.X a) ≤ 8 * M := by
      have hl : size (p.X a) ≤ M + arcCount F := hx.lost
      change arcCount F ≤ c * N at small
      change 1 ≤ c * N at hn'
      linarith
    calc
      _ ≤ τ * (8 * M) := mul_le_mul_of_nonneg_left h1 hτ.le
      _ = _ := by ring
  · have h1 := mul_le_mul_of_nonneg_left upper hu.le
    change u / 4 * M + arcCount F ≤ u * N
    change arcCount F ≤ u * N / 2 at tiny
    linarith [mul_nonneg hu.le (show 0 ≤ N from Nat.cast_nonneg _)]
  · have h1 := mul_le_mul_of_nonneg_left upper hu.le
    change u / 4 * M + 1 ≤ u * N
    change 2 ≤ u * N at hn''
    linarith
  · have h1 := mul_le_mul_of_nonneg_left upper hc.le
    change c / 4 * M ≤ 4 * c * N - arcCount F - 1
    change 1 ≤ c * N at hn'
    change arcCount F ≤ c * N at small
    linarith

end DenseHC.Factor
