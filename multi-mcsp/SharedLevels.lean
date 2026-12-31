module

public import LiteralExclusion

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Filter Asymptotics Multi.TwistedLadder Multi.LadderRounding
open Multi.AdjacentReversal Multi.AdjacentReversal.Histogram
open Multi.UnorderedGraphTest (fits_mono)

/-- Choose before projecting away *any* of Theorem 11's conclusions.
In particular the grid is independent of the cover level and still has
that theorem's dictionary, cofactor, hard-family and cheap-graph properties. -/
def levelCells (n : ℕ) (even : Even n) (big : 2^480493 ≤ n) : Named n → Grid (probeExp n) :=
  Classical.choose (theorem_11_asymptotic even big).2.2.2.2.2.2

/-- Both oracle prices hold on the same rejected graph of this grid. -/
theorem level_replay (P : Params) (big : 2^480493 ≤ P.n) :
    let cell := levelCells P.n P.n_even big
    ValidCells cell ∧ ∃ G : Input P, Rejected P G ∧
      Fits {edgeOr (label cell) G} (charge P.n) ∧
      Fits {maskedEdgeOr (label cell) G} (charge P.n) := by
  have all := theorem_11_asymptotic P.n_even big
  have h := Classical.choose_spec all.2.2.2.2.2.2
  obtain ⟨valid,_,_,_,_,_,_,_,_,_,levels⟩ := h
  obtain ⟨_,_,_,G,_,_,_,_,_,_,_,_,simple,connected,proper,cubic,_,cover,_,plain,masked,_⟩ :=
    levels P.d P.level_lt
  have half : 2 * probeRows P.n + (if probeExtra P.n then 3 else 0) = P.n / 2 := by
    have eq : 4 * probeRows P.n + (if probeExtra P.n then 6 else 0) = P.n := all.1
    split_ifs at eq ⊢ <;> omega
  refine ⟨valid,G,⟨simple,connected,proper,cubic,?_⟩,fits_mono plain (Nat.le_add_right _ _),masked⟩
  rw [← half]
  exact cover

/-- The finite obstruction uses only the cheap side of the adjacent-level
witness. It does not need a second choice of labels for the ladders. -/
theorem LiteralReduction.replay_price {P : Params} {cell : Named P.n → Grid (probeExp P.n)}
    {u v a p span s t : ℕ} (r : LiteralReduction P cell u v a p span)
    (hp : 1 ≤ p) (pb : p ≤ P.b) (hu : 1 ≤ u) (ht : 2 ≤ t) (ut : u ≤ t) (vt : v ≤ t)
    (bt : P.b ≤ 2^t) (st : s < 2^t) (scale : 256*p*t*(s+1) ≤ P.b)
    {G : Input P} (no : Rejected P G) (plain : Fits {edgeOr (label cell) G} (charge P.n))
    (masked : Fits {maskedEdgeOr (label cell) G} (charge P.n)) :
    s+1 < a + p*charge P.n + span := by
  obtain ⟨simple,connected,proper,cubic,_,least⟩ := no
  have dom : Domain P G := ⟨simple,connected,proper,cubic⟩
  have reject : ¬ Fits {r.gen.out (edgeOr (label cell) G)} (r.decode (r.bits G)) := by
    rw [r.exactness G dom]
    rintro ⟨S,cover,small⟩
    exact (Nat.not_succ_le_self _) ((least S cover).trans small)
  obtain ⟨uses,ready⟩ := r.gen.atOracle (edgeOr (label cell) G)
  have lower := rejection r.output r.decode (r.mass hp pb hu ht ut vt bt st scale)
    (fun x => r.range _ _ (r.domain x) dom) plain masked uses ready reject
  exact lower.trans_le (Nat.add_le_add_right
    (Nat.add_le_add r.gate_le (Nat.mul_le_mul_right _ r.probe_le)) _)

/-- Theorem 12 on the unweakened Theorem 11 grid. The same array excludes
common budgets and all literal-tested budgets with the given width and span. -/
theorem no_level_reduction {ι : Type*} {l : Filter ι} (P : ι → Params)
    {u v p a span : ι → ℕ} {C : ℕ} {c : ℝ}
    (hn : Tendsto (fun i => (P i).n) l atTop) (hc : 0 < c) (hC : 2 ≤ C)
    (linear : ∀ᶠ i in l, c*((P i).n:ℝ) ≤ (P i).b)
    (positive : ∀ᶠ i in l, 1 ≤ p i) (arity : ∀ᶠ i in l, 1 ≤ u i)
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C*Real.logb 2 (P i).n ∧
      (v i:ℝ) ≤ C*Real.logb 2 (P i).n)
    (probes : (fun i => (p i:ℝ)) =o[l] (fun i => probeLimit (P i).n))
    (gates : (fun i => (a i:ℝ)) =o[l] (fun i => priceLimit (P i).n (P i).b (p i)))
    (spread : (fun i => (span i:ℝ)) =o[l] (fun i => priceLimit (P i).n (P i).b (p i))) :
    ∀ᶠ i in l, ∃ big : 2^480493 ≤ (P i).n,
      let cell := levelCells (P i).n (P i).n_even big
      ValidCells cell ∧ IsEmpty (Common (P i) cell (u i) (a i) (p i)) ∧
        IsEmpty (LiteralReduction (P i) cell (u i) (v i) (a i) (p i) (span i)) := by
  have rates := eventual_small hn (fractionConstant_pos C) hc linear positive probes gates spread
  have band := adaptive_schedule (b := fun i => (P i).b) hn (by norm_num : (0:ℝ) < 3/4)
    hc hC (by
      filter_upwards [linear] with i hi
      exact ⟨hi,(show (P i).b ≤ (P i).n by have := (P i).n_eq; omega).trans
        (Nat.le_mul_of_pos_left _ (by omega))⟩) (rates.mono fun _ h => h.1) width
  filter_upwards [hn.eventually (eventually_ge_atTop (2^480493)),arity,rates,band]
    with i big hu hi bounds
  obtain ⟨valid,G,no,plain,masked⟩ := level_replay (P i) big
  obtain ⟨pb,ht,ut,vt,bt,st,scale⟩ := bounds
  refine ⟨big,valid,⟨fun red => ?_⟩,⟨fun r => ?_⟩⟩
  · obtain ⟨r⟩ := red.reduction.literal
    have price := r.replay_price hi.1.1 pb hu ht ut (Nat.zero_le _) bt st scale no plain masked
    exact (not_lt_of_ge hi.2) (price.trans_le (Nat.add_le_add_left (Nat.zero_le _) _))
  · exact (not_lt_of_ge hi.2) (r.replay_price hi.1.1 pb hu ht ut vt bt st scale no plain masked)

end Multi.OracleReplay
