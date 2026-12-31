module

public import DenseHCAugmentRound

@[expose] public section

namespace DenseHC.Factor.Phase
open Finset
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {d : Phase V I} {Q : DGraph V}
  {C κ L : ℝ} {p : I} {r a R K : ℕ}

/-- Enough rounds rule out closure of a positive-deficit cut. -/
theorem Room.not_closed (h : d.Room Q C κ L R) (hq : Partial Q)
    {S : I → Prop} (hd : 0 < deficit d.child Q S) (reached : ∀ v, S v → d.Reach Q p r v)
    (ha : 2 < a * κ) (lim : r + 1 + 2 * a ≤ R)
    (closed : ∀ v, d.Reach Q p (r + 1 + 2 * a) v → S v) : False := by
  let M := max (size (d.Out Q S)) L
  have mp : 0 < M := h.large.trans_le (le_max_right _ _)
  have many : ∀ t ≤ a, (t : ℝ) * (κ * M / 2) ≤ d.exposed Q p S (r + 1 + 2 * t) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Nat.cast_zero,zero_mul]
      exact size_nonneg _
    | succ t ih =>
      intro ht
      have step := h.growth hq hd reached closed lim t ht
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add (ih (Nat.le_of_succ_le ht)) le_rfl).trans step
  have endBound : d.exposed Q p S (r + 1 + 2 * a) ≤ M :=
    (size_mono (Y := d.Out Q S) fun _ he => he.1).trans (le_max_left _ _)
  linarith only [(many a le_rfl).trans endBound,mul_lt_mul_of_pos_right ha mp]

/-- Deficit positivity on every reached set that has avoided negative labels. -/
theorem reached_positive (valid : d.Valid Q) (hp : 0 < charge d.child Q p)
    (none : ∀ v, d.Reach Q p r v → 0 ≤ charge d.child Q v) :
    0 < deficit d.child Q (d.Reach Q p r) := by
  rw [deficit_sum]
  apply sum_pos'
  · intro i _
    split
    · rename_i hi; exact none _ hi
    · exact le_rfl
  · refine ⟨p,mem_univ _,?_⟩
    rw [ite_eq_left (show d.Reach Q p r p from ⟨_,Witness.self valid p r⟩)]
    exact hp

/-- One unit changes the signed deficits only at the chosen positive and
negative children. The final forest is the selected history, not a union. -/
theorem Room.unit (h : d.Room Q C κ L R) (valid : d.Valid Q) (hp : 0 < charge d.child Q p)
    (ha : 2 < a * κ) (hk : Fintype.card I ≤ K) (lim : K * (1 + 2 * a) ≤ R) :
    ∃ v W, charge d.child Q v < 0 ∧ d.Witness Q p v R W := by
  by_contra hn
  have none : ∀ m ≤ R, ∀ v, d.Reach Q p m v → 0 ≤ charge d.child Q v := by
    rintro m le v ⟨W,w⟩
    exact le_of_not_gt fun neg => hn ⟨v,W,neg,w.mono le⟩
  let step := 1 + 2 * a
  let S := fun t : ℕ => univ.filter (d.Reach Q p (t * step))
  have grows : ∀ t < K, S t ⊂ S (t + 1) := by
    intro t ht
    have count : t * step + 1 + 2 * a ≤ R := by
      rw [Nat.add_assoc]
      change t * step + step ≤ R
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ ht).trans lim
    refine ⟨?_,?_⟩
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.mono (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    · intro back
      have pos := reached_positive valid hp (none (t * step) (by omega))
      apply h.not_closed valid.forest.toPartial pos (fun _ hv => hv) ha count
      intro v hv
      have eq : (t + 1) * step = t * step + 1 + 2 * a := by rw [Nat.succ_mul]; unfold step; omega
      have vs : v ∈ S (t + 1) := mem_filter.mpr ⟨mem_univ _,hv.mono eq.ge⟩
      exact (mem_filter.mp (back vs)).2
  have count : ∀ t ≤ K, t + 1 ≤ (S t).card := by
    intro t
    induction t with
    | zero =>
      intro _
      exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,_,Witness.self valid p _⟩⟩
    | succ t ih =>
      intro ht
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le ht)).trans_lt (card_lt_card (grows t ht)))
  exact Nat.not_succ_le_self K ((count K le_rfl).trans ((card_le_univ _).trans hk))

end DenseHC.Factor.Phase
