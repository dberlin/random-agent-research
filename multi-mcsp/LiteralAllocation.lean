module

public import LiteralOracle

@[expose] public section
noncomputable section
namespace Multi.TwistedLadder.Params

/-- The P.b ≥ 4 promise built into Params already places the associated
    cover level inside Theorem 11's allowed range. -/
theorem level_lt (P : Params) : P.d < P.n/6 := by
  have d := P.e_add_two_t_add_h
  have r := P.three_t_add_two_h_add_R
  have e := P.e_le_eta
  have h := P.R_ge_two
  unfold n; omega

theorem n_even (P : Params) : Even P.n := by
  refine ⟨2*P.r + 3*P.eta,?_⟩
  unfold n; omega

/-- The exact bounded error in b = n/2 − 3d + O(1). -/
theorem width_exact (P : Params) : P.b + 3*P.d + P.h + 3*(P.eta-P.e) = P.n/2 := by
  have d := P.e_add_two_t_add_h
  have r := P.three_t_add_two_h_add_R
  have e := P.e_le_eta
  unfold b n; omega

end Multi.TwistedLadder.Params

namespace Multi.OracleReplay
open Multi.ParityEdges Multi.TwistedLadder Multi.AdjacentReversal Multi.AdjacentReversal.Histogram
open Multi.DepthLadder Multi.LadderRounding

/-- The allocation is fixed before d, the test arity, the budget, and the
    generator. No simultaneous choice of the parameters influences it. -/
def allocation (n : ℕ) (even : Even n) (big : 2^480493 ≤ n) : Named n → Grid (probeExp n) :=
  Classical.choose (cheap_no_graph even big)

theorem allocation_valid {n : ℕ} (even : Even n) (big : 2^480493 ≤ n) :
    ValidCells (allocation n even big) := (Classical.choose_spec (cheap_no_graph even big)).1

/-- Every literal-budget reduction on this single grid pays the fixed
    replay charge on a same-size rejected graph. -/
theorem literal_charge (P : Params) (big : 2^480493 ≤ P.n) {u v a p span s t : ℕ}
    (hp : 1 ≤ p) (pb : p ≤ P.b) (hu : 1 ≤ u) (ht : 2 ≤ t) (ut : u ≤ t) (vt : v ≤ t)
    (bt : P.b ≤ 2^t) (st : s < 2^t) (scale : 256*p*t*(s+1) ≤ P.b)
    (r : LiteralReduction P (allocation P.n P.n_even big) u v a p span) :
    s+1 < a + p * charge P.n + span := by
  let cell := allocation P.n P.n_even big
  obtain ⟨G,simple,connected,proper,cubic,cover,lower⟩ :=
    (Classical.choose_spec (cheap_no_graph P.n_even big)).2 P.d P.level_lt
  have dom : Domain P G := ⟨simple,connected,proper,cubic⟩
  obtain ⟨gen,eq⟩ := r.gen.pad r.gate_le r.probe_le
  obtain ⟨uses,wire⟩ := gen.atOracle (edgeOr (label cell) G)
  have reject : ¬Fits {gen.out (edgeOr (label cell) G)} (r.decode (r.bits G)) := by
    rw [eq,r.exactness G dom]
    rintro ⟨C,hC,le⟩
    exact (Nat.not_succ_le_self _) ((cover.2 C hC).trans le)
  exact lower r.output r.decode (r.mass hp pb hu ht ut vt bt st scale)
    (fun x => r.range _ _ (r.domain x) dom) uses wire reject

end Multi.OracleReplay
