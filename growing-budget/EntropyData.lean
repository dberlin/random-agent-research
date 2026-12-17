import GroupScale
import RestrictedLabels

/-! The simultaneous restricted law, in bits, before choosing any deletion mask. -/
noncomputable section
namespace GrowingBudget
open Finset Real RestrictionEnvelope
open scoped Classical
variable {m r w : ℕ} {L : Lists m r w}
namespace Law

abbrev prob (μ : Law L) (_ : ↥μ.X) : ℝ := (μ.X.card:ℝ)⁻¹

def labels (μ : Law L) (I : Finset (Fin r)) (x : ↥μ.X) := fun i : Fin r =>
  if i ∈ I then some (L.first x.val i) else none

def tc (μ : Law L) (I : Finset (Fin r)) :=
  (∑ j ∈ μ.live, conditionalEntropy μ.prob (fun x => x.val j) (μ.labels I)) -
    conditionalEntropy μ.prob (fun x => x.val) (μ.labels I)

end Law

def smallRate (K : ℝ) : ℝ := 1 / (2:ℝ)^(8*cap K)
def unitCost (K : ℝ) (M : ℕ) : ℝ := (⌈K+1⌉₊:ℝ)*M/segments K

structure CutLaw {m w : ℕ} {K : ℝ} (L : Lists m (segments K) w) (s : Scale)
    (E : Finset (Input m)) (V : Finset (Finset (Fin (segments K)))) where
  μ : Law L
  nonempty : μ.X.Nonempty
  lo : s.p*m/2 ≤ μ.live.card
  hi : (μ.live.card:ℝ) ≤ 2*s.p*m
  deficiency : (μ.live.card:ℝ) - entropy μ.prob (fun x => x.val) ≤ smallRate K * μ.live.card
  tc : ∀ I ∈ groups V (D K), μ.tc I ≤ smallRate K * μ.live.card
  cost : ∀ i, entropy μ.prob (fun x => L.first x.val i) ≤ 35*unitCost K μ.live.card
  good : Finset (Input m)
  marked : good ⊆ μ.X
  outside : Disjoint good E
  bad : ((μ.X \ good).card:ℝ) ≤ 2*smallRate K*μ.X.card
  width : ∀ x ∈ good, ∀ i, ((μ.live ∩ L.touched x i).card:ℝ) ≤ 8*unitCost K μ.live.card

end GrowingBudget
