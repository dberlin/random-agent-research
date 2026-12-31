module

public import LogHigh
public import ForcedBits

@[expose] public section
noncomputable section
namespace Multi.Hard.LogRows
open Multi.TM Multi.Hard.Path Multi.ParityEdges

/-- Scan a bounded interval of integer seeds, storing only an index. -/
def best (score : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => let old := best score i; if score old < score i then i else old

theorem best_le (score : ℕ → ℕ) (i : ℕ) : best score i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [best]; split <;> omega

theorem best_score (score : ℕ → ℕ) {i n : ℕ} (hi : i < n) : score i ≤ score (best score n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [best]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|lt
    · subst i; split <;> omega
    · have := ih lt; split <;> omega

/-- Recompute and compare the incumbent and current scores. The scoring
    program is available on the lifted loop environment, not as an oracle. -/
theorem best_word {X : Type} {m n : X → ℕ} {Γ : X → Store} (hn : U m Γ n) (score : X → ℕ → ℕ)
    (compute : ∀ {Y : Type} {e : Y → ℕ} {Δ : Y → Store} (r : Y → X) (i : Y → ℕ),
      Lift m Γ e Δ r → U e Δ i → U e Δ (fun y => score (r y) (i y))) :
    U m Γ (fun z => best (score z) (n z)) := by
  let src := fun z => unary (n z)
  let v := fun z i => unary (best (score z) i)
  let r := fun y : StepsOf src => y.1
  have lift : Lift m Γ (fun y : StepsOf src => m y.1) (frame Γ src v) r := fun h => h.up src v
  have acc : U (fun y : StepsOf src => m y.1) (frame Γ src v)
      (fun y => best (score y.1) y.2.val) := by
    apply C.acc src v
    refine (hn.bound.pull r).mono ?_
    intro y; unfold v; rw [unary_length]
    exact (best_le _ _).trans (by simpa [r,src] using y.2.isLt.le)
  have idx := hn.bits.idx v
  have scores := Bit.lt (compute r _ lift acc) (compute r _ lift idx)
  have step := scores.number idx acc
  refine (hn.bits.fold v C.nil (step.bits.congr ?_)).congr ?_
  · intro y; simp only [v,r,decide_eq_true_eq,best]
  · intro z; simp [v]

variable {q : ℕ → ℕ} (bs : BudgetForest q) (C j : ℕ)

/-- The +1 prevents a zero budget on an odd graph from tying an even graph. -/
def score (seed : ℕ) := if parity (graph C j seed) then price bs j (graph C j seed)+1 else 0

def winner := graph C j (best (score bs C j) (count C j))

theorem winner_max {seed : ℕ} (lt : seed < count C j) (odd : parity (graph C j seed) = true) :
    parity (winner bs C j) = true ∧ price bs j (graph C j seed) ≤ price bs j (winner bs C j) := by
  have le := best_score (score bs C j) lt
  unfold score at le
  rw [ite_eq_left odd] at le
  change price bs j (graph C j seed)+1 ≤
    (if parity (winner bs C j) then price bs j (winner bs C j)+1 else 0) at le
  split at le
  · exact ⟨by assumption,Nat.le_of_succ_le_succ le⟩
  · omega

end Multi.Hard.LogRows
