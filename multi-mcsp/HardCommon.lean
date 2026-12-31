module

public import HardRate
public import LadderFraction
public import DepthFraction

@[expose] public section
noncomputable section
namespace Multi.Hard
open Filter Finset Classical Multi.ParityEdges Multi.TwistedLadder Multi.LadderConsequences
open Multi.DepthLadder Multi.LadderRounding Multi.QueryTail

abbrev Tables (u : ℕ → ℕ) := ∀ j, Cube (dyadic j).b → Table (Fin (u j-1))

variable {u B p w : ℕ → ℕ} {C d R : ℕ} {ε : ℝ} (out : Tables u)

/-- No budget rows. The ordering equivalences in the lower-bound argument
    are used only to count, never by the uniform algorithm. -/
def answer (j : ℕ) (x : Cube (dyadic j).b) : Answer (u j) 0 := (out j x,Fin.elim0)

def ExactOnLadders (B : ℕ → ℕ) : Prop := ∀ᶠ j in atTop, ∀ x, Fits {out j x} (B j) ↔
  ∃ S, IsVertexCover (dyadic j) x S ∧ S.card ≤ (dyadic j).n / 2

def Narrow (C : ℕ) (u : ℕ → ℕ) : Prop := ∀ᶠ j in atTop, 1 ≤ u j ∧ u j ≤ C * (j+3)

def AdaptiveRows (p : ℕ → ℕ) : Prop := ∀ᶠ j in atTop, ∀ b X,
  ∃ t : EdgeORTree (dyadic j) (p j), ∀ x,
    evalEdgeORTree (dyadic j) t x = decide (out j x b X)

def DepthRows (w : ℕ → ℕ) (d : ℕ) : Prop := ∀ᶠ j in atTop, ∀ b X,
  Gate (edges (dyadic j)) (w j) d (fun x => out j x b X)

theorem parity_correct (good : ExactOnLadders out B) :
    ∀ᶠ j in atTop, ∀ x, Fits {(answer out j x).1} (B j) ↔ parity x = false := by
  filter_upwards [good] with j ok
  exact fun x => (ok x).trans (cover_test j x)

theorem narrow_log (small : Narrow C u) : ∀ᶠ j in atTop,
    (u j:ℝ) ≤ C * Real.logb 2 (dyadic j).n ∧ (0:ℝ) ≤ C * Real.logb 2 (dyadic j).n := by
  filter_upwards [small] with j hj
  rw [log_size]
  exact ⟨by exact_mod_cast hj.2,by positivity⟩

theorem reindex_adaptive (small : Narrow C u) (rows : AdaptiveRows out p) :
    ∀ᶠ j in atTop, ∃ (hu : 1 ≤ u j) (ts : List (EdgeORTree (dyadic j) (p j))), ∀ x,
      ts.map (fun q => evalEdgeORTree (dyadic j) q x) = encodeScalarOutput hu 0 (answer out j x) := by
  filter_upwards [small,rows] with j bound bit
  choose t ht using bit
  let e := (Fintype.equivFinOfCardEq (card_row_eq (u j) bound.1)).symm
  refine ⟨bound.1,List.ofFn (fun i => t (e i).1 (e i).2),fun x => ?_⟩
  simp [List.map_ofFn,Function.comp_def,ht,e,encodeScalarOutput,answer]
  funext i
  exact decide_eq_decide.mpr Iff.rfl

theorem reindex_depth (small : Narrow C u) (rows : DepthRows out w d) :
    ∀ᶠ j in atTop, ∃ hu : 1 ≤ u j, ∀ i, Gate (edges (dyadic j)) (w j) d
      (fun x => word hu 0 (answer out j x) i = true) := by
  filter_upwards [small,rows] with j bound bit
  refine ⟨bound.1,fun i => ?_⟩
  let e := Fintype.equivFinOfCardEq (α := (Bool × Finset (Fin (u j-1))) ⊕ Fin 0)
    (n := 2^(u j) + 0) (by rw [Fintype.card_sum,card_row_eq _ bound.1,Fintype.card_fin])
  change Gate _ _ _ (fun x => Sum.elim
    (fun z : Bool × Finset (Fin (u j-1)) => decide (out j x z.1 z.2))
    (Fin.elim0 : Fin 0 → Bool) (e.symm i) = true)
  cases e.symm i with
  | inl a => simpa only [Sum.elim_inl,decide_eq_true_eq] using bit a.1 a.2
  | inr z => exact Fin.elim0 z

/-- In the common-budget case the lower bound is on that single threshold,
    not only on the price of a possibly nonuniformly chosen rejected output. -/
theorem adaptive_budget (hC : 2 ≤ C) (small : Narrow C u) (good : ExactOnLadders out B)
    (he : 0 < ε) (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (rows : AdaptiveRows out p) :
    ∀ᶠ j in atTop, ⌊((dyadic j).n:ℝ)^(ε/2)⌋₊ ≤ B j := by
  have mass := ladder_positive_fraction dyadic unbounded he (by norm_num : (0:ℝ) < 1/2) hC
    (.of_forall fun j => (half_size j).le) queries (by simpa using narrow_log small)
    (answer out) (fun j _ => B j) (reindex_adaptive out small rows) (parity_correct out good)
  filter_upwards [mass,gain (fractionConstant_pos C) he 1 queries] with j hj high
  let k := LadderRounding.cutoff (fractionConstant C) (dyadic j).b (p j) (dyadic j).n
  have hb : k < B j := by
    by_contra! h
    have emp : expensive (answer out j) (fun _ => B j) k = ∅ := by
      ext x
      simp [expensive,not_lt.mpr h]
    change 1/2 ≤ prob false (expensive (answer out j) (fun _ => B j) k) at hj
    rw [emp,prob,inter_empty,card_empty,Nat.cast_zero,zero_div] at hj
    norm_num at hj
  rw [pow_one,mul_div_assoc] at high
  exact (Nat.floor_mono high).trans hb.le

end Multi.Hard
