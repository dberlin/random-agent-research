module

public import TriMeanFibre
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.TriMean
open Classical Module

variable {F X Y Z : Type} [Field F] [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
    (T : X →ₗ[F] Y →ₗ[F] Dual F Z)

def Vanishes (U : Submodule F X) (V : Submodule F Y) (W : Submodule F Z) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W, T x y z = 0

variable [Fintype X] [Fintype Y]

/-- For each y use a uniform grid with one block per x in the kernel.
Thus uniform sampling preserves exactly the y marginal of the zero fibre. -/
abbrev Sample := Σ y : Y, Fin (mesh F Y Z * Fintype.card (LinearMap.ker (T.flip y)))

private theorem disintegrate (g : Sample T → ℕ) (f : Fibre T → ℕ)
    (h : ∀ y, (∑ i, g ⟨y,i⟩) = mesh F Y Z * ∑ x, f ⟨y,x⟩) :
    mean (fun p => (g p : ℝ)) = mean (fun p => (f p : ℝ)) := by
  have pos : 0 < (mesh F Y Z : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have sums : (∑ p, g p) = mesh F Y Z * ∑ p, f p := by
    rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => h y
  have card : Fintype.card (Sample T) = mesh F Y Z * Fintype.card (Fibre T) := by
    simp only [Sample, Fibre, Fintype.card_sigma, Fintype.card_fin, Finset.mul_sum]
  unfold mean
  rw [← Nat.cast_sum, sums, card, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ pos.ne',
    Nat.cast_sum]

variable [Fintype F] [FiniteDimensional F Z]

/-- Theorem 29. The pushforward of a single finite uniform law is supported
on annihilating triples. The three expectations are the two rank means,
with the first and second marginal interchanged. -/
theorem distribution :
    Nonempty (Sample T) ∧
    ∃ (U : Sample T → Submodule F X) (V : Sample T → Submodule F Y)
      (W : Sample T → Submodule F Z),
      (∀ p, Vanishes T (U p) (V p) (W p)) ∧
      let a := mean (fun p => (codim (U p) : ℝ))
      let b := mean (fun p => (codim (V p) : ℝ))
      let c := mean (fun p => (codim (W p) : ℝ))
      a = mean (fun p : Fibre T => (s T p.1 : ℝ)) ∧
      b = mean (fun p : Fibre T => (r T p.2 : ℝ)) ∧ c = b ∧
      a ≤ analyticRank T ∧ b ≤ analyticRank T ∧ c ≤ analyticRank T ∧
      (T ≠ 0 → a < analyticRank T ∧ b < analyticRank T ∧ c < analyticRank T) := by
  let K := fun y => LinearMap.ker (T.flip y)
  let S := fun y => T.comp (K y).subtype
  choose V W vanish vcost wcost using fun y => uniform_costs (S y)
  let U' := fun p : Sample T => K p.1
  let V' := fun p : Sample T => V p.1 p.2
  let W' := fun p : Sample T => W p.1 p.2
  have left : mean (fun p => (codim (U' p) : ℝ)) = mean (fun p : Fibre T => (s T p.1 : ℝ)) := by
    apply disintegrate T (fun p => codim (U' p)) (fun p => s T p.1)
    intro y
    have dim : codim (K y) = s T y := Nat.add_right_cancel
      ((K y).finrank_quotient_add_finrank.trans (T.flip y).finrank_range_add_finrank_ker.symm)
    simp only [U', dim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_assoc, K]
  have mid := disintegrate T (fun p => codim (V' p)) (fun p => r T p.2) vcost
  have last := disintegrate T (fun p => codim (W' p)) (fun p => r T p.2) wcost
  obtain ⟨hm, hn, strict⟩ := rank_means T
  refine ⟨⟨⟨0, ⟨0, Nat.mul_pos (Nat.factorial_pos _) Fintype.card_pos⟩⟩⟩,
    U', V', W', ?_, left, mid, last.trans mid.symm, left.le.trans hn,
    mid.le.trans hm, last.le.trans hm, ?_⟩
  · exact fun p x hx => vanish p.1 p.2 ⟨x,hx⟩
  · intro ht
    obtain ⟨hr, hs⟩ := strict ht
    exact ⟨left.trans_lt hs, mid.trans_lt hr, last.trans_lt hr⟩

private theorem below_mean {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    ∃ i, f i ≤ mean f := by
  have hp : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  refine ⟨i, (le_div_iff₀ hp).mpr ?_⟩
  have h := Finset.sum_le_sum hi
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at h
  exact h

/-- Arbitrary nonnegative prices, with strict improvement for a nonzero
form whenever the total price is positive. -/
theorem weighted (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ (U : Submodule F X) (V : Submodule F Y) (W : Submodule F Z),
      Vanishes T U V W ∧
      let cost := a * codim U + b * codim V + c * codim W
      cost ≤ (a+b+c) * analyticRank T ∧
        (0 < a+b+c → T ≠ 0 → cost < (a+b+c) * analyticRank T) := by
  obtain ⟨hne, U,V,W,vanish,_,_,_,hu,hv,hw,strict⟩ := distribution T
  let f := fun p => a * codim (U p) + b * codim (V p) + c * codim (W p)
  obtain ⟨i, hi⟩ := below_mean f
  let x := mean (fun p => (codim (U p) : ℝ))
  let y := mean (fun p => (codim (V p) : ℝ))
  let z := mean (fun p => (codim (W p) : ℝ))
  have avg : mean f = a*x + b*y + c*z := by
    simp only [mean, f, x, y, z, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have upper (d : ℝ) (hx : x ≤ d) (hy : y ≤ d) (hz : z ≤ d) : f i ≤ (a+b+c)*d := by
    rw [add_mul, add_mul]
    exact (hi.trans_eq avg).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)) (mul_le_mul_of_nonneg_left hz hc))
  refine ⟨U i,V i,W i,vanish i,upper _ hu hv hw,fun hp ht => ?_⟩
  obtain ⟨hx,hy,hz⟩ := strict ht
  exact (upper (max (max x y) z) (le_max_of_le_left (le_max_left _ _))
    (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)).trans_lt
    (mul_lt_mul_of_pos_left (max_lt (max_lt hx hy) hz) hp)

#check distribution
#print axioms distribution
#check weighted
#print axioms weighted
end SliceCore.TriMean
end
