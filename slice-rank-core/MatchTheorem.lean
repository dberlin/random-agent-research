module

public import MatchCritical
public import MatchLevel

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Design
open Classical Finset Filter LevelMatch

/-- Theorem 26. All alphabets and the supports of the zero–one tables
are chosen before the field, the partition family and the coefficients.
The same threshold covers all family sizes and both rank cutoffs. -/
theorem matching_lower {r L : ℕ} {α : ℝ} (hr : 3 ≤ r) (hL : 0 < L) (hα : 0 < α)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, q-1 < q ∧ ∀ k : ℕ, k = q ∨ k = q-1 →
      ∃ (t : ℕ) (U G D : Type) (u : Fintype U) (g : Fintype G) (d : Fintype D)
        (P : Design r t U G D),
        letI := u
        letI := g
        letI := d
        ∀ (J : Type) [Fintype J] (F : Type) [Field F],
          (∀ (j : J) x, P.data F hr j x = 0 ∨ P.data F hr j x = 1) ∧
          ∀ (R : Set (Pattern (Option (Fin r)))) (hR : R.Nonempty),
            (∀ p ∈ R, 1 < p.parts.card) → HasCuts R →
            let lower := (Fintype.card J : ℝ) * (coefficient r L α - ε) * ((q : ℝ)/r)^r
            (∀ (E : Type) [Field E] (f : F →+* E) (w : J → E), w ≠ 0 →
              rank hR (fun x => ∑ j, w j * f (P.data F hr j x)) = k) ∧
            (∀ S : ∀ i, Finset (Alphabet r t U G D J i),
              (∀ j, k ≤ rank hR (Rect.keep S (P.data F hr j))) → lower ≤ (S none).card) ∧
            (∀ W : Submodule F (J × Label r t G D → F), P.ContainsMinima hR hr W →
              lower ≤ Module.finrank F W) := by
  obtain ⟨N,hN⟩ := scaled_level_theorem (show 2 ≤ r by omega) hL hα
  filter_upwards [hN ε hε] with q hq
  refine ⟨hq.1,fun k hk => ?_⟩
  obtain ⟨pad,scale⟩ := hq.2 k hk
  obtain ⟨U,G,D,u,g,d,b,P,price,mark,number,total⟩ := padded_design hr hL pad
  have ht : 1 ≤ rankSide r k := pad.2.2.1
  refine ⟨rankSide r k,U,G,D,u,g,d,P,?_⟩
  intro J _ F _
  refine ⟨P.binary F hr,fun R hR proper cuts => ?_⟩
  intro lower
  have bound : lower ≤ ((Fintype.card J * #P.marked : ℕ) : ℝ) := by
    rw [number]
    exact scale _
  refine ⟨?_,?_,?_⟩
  · intro E _ f w hw
    rw [P.combine hr f w]
    exact (P.exact_rank hR proper cuts hr ht price mark hw).trans total
  · intro S keep
    apply bound.trans
    apply Nat.cast_le.mpr
    apply P.output_count hR proper cuts hr ht price F S
    intro j
    rw [P.data_rank hR proper cuts hr ht price mark F j,total]
    exact keep j
  · intro W h
    exact bound.trans (Nat.cast_le.mpr (P.dimension hR proper cuts hr ht price W h))

#check matching_lower
#print axioms matching_lower
end SliceCore.Block.Rectangular.MonomialCover.Design
