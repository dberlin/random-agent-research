module

public import CertifiedGrowth
public import CertifiedJointClock

@[expose] public section
namespace ThresholdCounting.Certified.Panel
open ProductPanel Finset

variable {I F : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)] [Fintype F] [DecidableEq F] [Nonempty F]
    {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d e : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)
    (D U : ∀ i, K i → ℕ) (he : 0 < ε)

/-- Theorem 5 under the two growth regimes of Theorem 1. Each family may
use either regime at its own length. Only the common power bound `e`
is needed; the cost of retrieving families is still paid separately. -/
theorem growing_families (hd : ∀ i, Clears (frac (f i) (a i)) (D i))
    (hu : ∀ i y k, (scores (cleared (frac (f i) (a i)) (D i)) y k).natAbs ≤ U i k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1)
    (growth : ∀ i, WidthGrowth (U i)
      (input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε) e) :
    let L := largest w letters io ko js f a D U ε
    widest U ≤ L^e ∧ (run w letters io ko js fo f a D U he).cost ≤
      (Fintype.card F + 1)^60 * (L + ⌈1/ε⌉₊)^((e+2)*(374410*2^d)) := by
  intro L
  let size := fun i => input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε
  have le (i : F) : size i ≤ L := le_sup (f:=size) (mem_univ i)
  have raw (i : F) : tableInputSize w letters io (ko i) (js i) (f i) (a i) ε ≤ size i := by
    unfold size input
    omega
  have big (i : F) : 2 ≤ size i :=
    (tis_two w letters io (ko i) (js i) (f i) (a i) ε).trans (raw i)
  have width : widest U ≤ L^e := by
    refine Finset.sup_le fun i _ => ?_
    have rows : Fintype.card (K i) ≤ size i := by
      rw [← (ko i).length]
      exact (tis_ko w letters io (ko i) (js i) (f i) (a i) ε).trans (raw i)
    exact ((growth i).width_power (big i) rows).trans (Nat.pow_le_pow_left (le i) e)
  obtain ⟨i⟩ := ‹Nonempty F›
  refine ⟨width,(run_cost w letters io ko js fo f a D U he hd hu hw total).trans
    (Nat.mul_le_mul_left _ ?_)⟩
  unfold familySize
  rw [Nat.add_right_comm _ (widest U)]
  exact growth_cost ((big i).trans (le i)) width

end ThresholdCounting.Certified.Panel
