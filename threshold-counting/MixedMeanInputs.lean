module
public import MixedHypothesis

@[expose] public section
namespace ThresholdCounting.Mixed

/-- Neither the request nor the program is altered when an upper read
    allowance is relaxed. In particular empty masks and their turns stay
    in the input and in its size. -/
theorem Request.Valid.weaken {n a b : ℕ} {r : Request n} (ok : r.Valid a) (le : a ≤ b) :
    r.Valid b := ⟨ok.prob,fun i => (ok.read i).trans le,ok.pos,ok.le⟩

/-- Use the same fixed algorithm on a smaller promised domain. This is
    a restriction of the accuracy and clock proofs, not a new algorithm. -/
def MeanOracle.restrict {a b : ℕ} (O : MeanOracle b) (h : a ≤ b) : MeanOracle a where
  run := O.run
  expo := O.expo
  accurate v r ok := O.accurate v r (ok.weaken h)
  cost v r ok := O.cost v r (ok.weaken h)
  output v r ok := O.output v r (ok.weaken h)

/-- The paper asks for mean estimates only at positive read bounds.
    A single such program suffices for the original comparison, all the
    pinned laws, and all doubled prefix requests, even when R=0. -/
def MeanHypothesis.both (H : MeanHypothesis) (R : ℕ) : MeanOracle R × MeanOracle (2*R) :=
  let O := H (max 1 (2*R)) (le_max_left _ _)
  (O.restrict (by omega),O.restrict (le_max_right _ _))

theorem MeanHypothesis.shared (H : MeanHypothesis) (R : ℕ) :
    let O := H (max 1 (2*R)) (le_max_left _ _)
    let pair := H.both R
    pair.1.run = O.run ∧ pair.2.run = O.run ∧
    pair.1.expo = O.expo ∧ pair.2.expo = O.expo := ⟨rfl,rfl,rfl,rfl⟩

end ThresholdCounting.Mixed
