module

public import DepthLadder
public import LadderConsequences
import Mathlib.Algebra.BigOperators.Field

/-! Theorem 12. The only external input here is a single Boolean formula's
parity correlation. Equality testing and the many-output estimate are derived. -/

@[expose] public section
noncomputable section
namespace Multi.DepthLadder
open Classical Finset Multi.ParityEdges Multi.TwistedLadder Multi.LadderConsequences

/-- The sign correlation is the difference of the two conditional probabilities,
up to sign. -/
def ParityEstimate (b w depth : ℕ) (δ : ℝ) : Prop :=
  ∀ f : Cube b → Prop, Gate (switches b) w depth f →
    |prob false (univ.filter f) - prob true (univ.filter f)| ≤ δ

/-- Single-output parity bound on switch literals, in dyadic size bands.
Rossman, Proposition 17 and Theorem 19, give the factor 20 before exponential
decay. It cannot simply be dropped: small instances can compute parity exactly.
`R` absorbs the depth-dependent constant and the size of the unrolled formula. -/
def DepthDecay (D R : ℕ) : Prop :=
  1 ≤ D ∧ 1 ≤ R ∧ ∀ b w t j : ℕ, 4 ≤ b → 2 ≤ w → 1 ≤ t → w ≤ 2^t →
    R * t^D * j ≤ b → ParityEstimate b w (D+1) (20 / (2 : ℝ)^j)

variable {b w d m : ℕ} {α : Type} {δ : ℝ}

def event (out : Cube b → α) (S : Finset α) : Finset (Cube b) :=
  univ.filter fun x => out x ∈ S

private theorem prob_partition (out : Cube b → α) (S : Finset α) (c : Bool) :
    prob c (event out S) = ∑ y ∈ S, prob c (univ.filter fun x => out x = y) := by
  unfold prob
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  have h : Set.MapsTo out (↑(side b c ∩ event out S) : Set (Cube b)) ↑S := by
    intro x hx
    exact (mem_filter.mp (mem_inter.mp hx).2).2
  refine (card_eq_sum_card_fiberwise h).trans (sum_congr rfl ?_)
  intro y hy
  congr 1
  ext x
  simp only [mem_filter, mem_inter, event, mem_univ, true_and]
  exact ⟨fun t => ⟨t.1.1, t.2⟩, fun t => ⟨⟨t.1, t.2.symm ▸ hy⟩, t.2⟩⟩

/-- Charge only the output strings in the event. No independence or uniform
probability of the individual outputs is needed. -/
theorem event_bias {P : Params} (hp : ParityEstimate P.b w (d+1) δ)
    (out : Cube P.b → α) (code : α → Fin m → Bool) (inj : Function.Injective code)
    (cap : m ≤ w) (bits : ∀ j, Gate (edges P) w d (fun x => code (out x) j = true))
    (S : Finset α) :
    |prob false (event out S) - prob true (event out S)| ≤ (S.card : ℝ) * δ := by
  rw [prob_partition, prob_partition, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y _
  have gate := equality_gate P (fun x => code (out x)) cap bits (code y)
  simp only [inj.eq_iff] at gate
  exact hp _ gate

/-- Finite `K`-string estimate with the explicit external input. -/
theorem ladder_depth_bias {P : Params} {R t j : ℕ} (external : DepthDecay d R) (hw : 2 ≤ w)
    (ht : 1 ≤ t) (width : w ≤ 2^t) (scale : R * t^d * j ≤ P.b)
    (out : Cube P.b → Fin m → Bool) (cap : m ≤ w)
    (bits : ∀ j, Gate (edges P) w d (fun x => out x j = true)) (S : Finset (Fin m → Bool)) :
    |prob false (event out S) - prob true (event out S)| ≤
      (S.card : ℝ) * (20 / (2 : ℝ)^j) :=
  event_bias (external.2.2 _ _ _ _ P.b_ge_four hw ht width scale)
    out id Function.injective_id cap bits S

/-- Uniform switches, arbitrary independent seed distribution. -/
theorem randomized_advantage {P : Params} (hp : ParityEstimate P.b w (d+1) δ)
    (hδ : 0 ≤ δ) {Ω : Type*} (seeds : Finset Ω) (weight : Ω → ℝ)
    (hn : ∀ z ∈ seeds, 0 ≤ weight z) (hs : ∑ z ∈ seeds, weight z = 1)
    (out : Ω → Cube P.b → α) (code : α → Fin m → Bool) (inj : Function.Injective code)
    (cap : m ≤ w) (bits : ∀ z ∈ seeds, ∀ j, Gate (edges P) w d (fun x => code (out z x) j = true))
    (S : Ω → Finset α) {K : ℕ} (bound : ∀ z ∈ seeds, (S z).card ≤ K) :
    (∑ z ∈ seeds, weight z * switchSuccessProb (event (out z) (S z))) ≤ 1/2 + K * δ / 2 := by
  let B : ℝ := 1/2 + K * δ / 2
  have each (z : Ω) (hz : z ∈ seeds) : switchSuccessProb (event (out z) (S z)) ≤ B := by
    have h := (le_abs_self _).trans (event_bias hp (out z) code inj cap (bits z hz) (S z))
    have hk := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound z hz) :
      ((S z).card : ℝ) ≤ K) hδ
    rw [switchSuccessProb_eq P.b_pos]
    dsimp [B]
    linarith
  refine (sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (each z hz) (hn z hz)).trans ?_
  rw [← sum_mul, hs, one_mul]

#print axioms event_bias
#check ladder_depth_bias
#print axioms ladder_depth_bias
#print axioms randomized_advantage
end Multi.DepthLadder
