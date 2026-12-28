module

public import PowerPassiveInitial

/-! Finite, ordered trials. Remove the passive labels as well, but test
avoidance only against the active labels. The schedule and member choice
are independent of any later residual box. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset

variable {L J I : Type} {X : I → Type} {Y : J → Type}

def activeLabels [Fintype I] (a : ∀ i, X i → L) (S : ∀ i, Finset (X i)) :=
  univ.biUnion fun i => (S i).image (a i)

def tupleLabels [Fintype J] (b : ∀ j, Y j → L) (p : ∀ j, Y j) :=
  univ.image fun j => b j (p j)

theorem activeLabels_card [Fintype I] (a : ∀ i, X i → L) (S : ∀ i, Finset (X i)) :
    (activeLabels a S).card ≤ ∑ i, (S i).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem tupleLabels_card [Fintype J] (b : ∀ j, Y j → L) (p : ∀ j, Y j) :
    (tupleLabels b p).card ≤ Fintype.card J := card_image_le.trans (card_univ.le)

structure Footprint (L : Type) where
  active : Finset L
  extra : Finset L

def Footprint.all (f : Footprint L) := f.active ∪ f.extra

variable {D : Type} (use : D → Footprint L) (choose : Finset L → D)

def past : ℕ → Finset L
  | 0 => ∅
  | n+1 => past n ∪ (use (choose (past n))).all

theorem past_mono : Monotone (past use choose) :=
  monotone_nat_of_le_succ fun n => by rw [past]; exact subset_union_left

variable {g : ℕ}

def trial (i : Fin g) := choose (past use choose i.val)

theorem trial_removed (i : Fin g) : (use (trial use choose i)).all ⊆ past use choose g := by
  refine Subset.trans ?_ (past_mono use choose (show i.val+1 ≤ g from i.isLt))
  rw [past]
  exact subset_union_right

theorem past_card (n : ℕ) : (past use choose n).card ≤
    ∑ i ∈ range n, (use (choose (past use choose i))).all.card := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    rw [past, sum_range_succ]
    exact (card_union_le _ _).trans (Nat.add_le_add_right ih _)

theorem trial_disjoint
    (fresh : ∀ E, Disjoint (use (choose E)).active E) {i j : Fin g} (ne : i ≠ j) :
    Disjoint (use (trial use choose i)).active (use (trial use choose j)).active := by
  suffices ∀ k l : Fin g, k < l → Disjoint (use (trial use choose k)).active
      (use (trial use choose l)).active by
    rcases lt_or_gt_of_ne ne with h | h
    · exact this i j h
    · exact (this j i h).symm
  intro k l h
  refine (fresh (past use choose l.val)).symm.mono_left ?_
  refine Subset.trans ?_ (past_mono use choose (show k.val+1 ≤ l.val from h))
  rw [past]
  exact Subset.trans subset_union_left subset_union_right

variable [Fintype J] (b : ∀ j, Y j → L)

/-- A repeated passive label is harmless: blocked trials need distinct
passive coordinates, even if different axes use the same ambient labels. -/
theorem avoid_exists (fresh : ∀ E, Disjoint (use (choose E)).active E)
    (p : ∀ j, Y j) : ∃ i : Fin (Fintype.card J + 1),
      Disjoint (use (trial use choose i)).active (tupleLabels b p) := by
  by_contra! bad
  have blocked (i : Fin (Fintype.card J + 1)) : ∃ j, b j (p j) ∈ (use (trial use choose i)).active := by
    obtain ⟨x,hx,hp⟩ := not_disjoint_iff.mp (bad i)
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact ⟨j,hx⟩
  choose f hf using blocked
  have inj : Function.Injective f := by
    intro i j h
    by_contra ne
    exact disjoint_left.mp (trial_disjoint use choose fresh ne) (hf i) (by rw [h]; exact hf j)
  have := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at this
  omega

def allowed (p : ∀ j, Y j) : Finset (Fin (Fintype.card J + 1)) :=
  univ.filter fun i => Disjoint (use (trial use choose i)).active (tupleLabels b p)

theorem allowed_nonempty (fresh : ∀ E, Disjoint (use (choose E)).active E)
    (p : ∀ j, Y j) : (allowed use choose b p).Nonempty := by
  obtain ⟨i,hi⟩ := avoid_exists use choose b fresh p
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

variable (fresh : ∀ E, Disjoint (use (choose E)).active E)

def first (fresh : ∀ E, Disjoint (use (choose E)).active E) (p : ∀ j, Y j) :=
  (allowed use choose b p).min' (allowed_nonempty use choose b fresh p)

theorem first_avoids (p : ∀ j, Y j) :
    Disjoint (use (trial use choose (first use choose b fresh p))).active (tupleLabels b p) :=
  (mem_filter.mp ((allowed use choose b p).min'_mem (allowed_nonempty use choose b fresh p))).2

theorem first_le (p : ∀ j, Y j) {i : Fin (Fintype.card J + 1)}
    (avoid : Disjoint (use (trial use choose i)).active (tupleLabels b p)) :
    first use choose b fresh p ≤ i :=
  min'_le _ _ (mem_filter.mpr ⟨mem_univ _,avoid⟩ : i ∈ allowed use choose b p)

/-- Only the ambient label union is global: multiple occurrences in the
passive list are upper-bounded by counting every position. -/
def footprint [Fintype I] (a : ∀ i, X i → L) (b : ∀ j, Y j → L)
    (C P : ∀ i, Finset (X i)) (Q : Finset (∀ j, Y j)) : Footprint L :=
  ⟨activeLabels a C ∪ activeLabels a P, Q.biUnion (tupleLabels b)⟩

theorem footprint_card [Fintype I] (a : ∀ i, X i → L)
    (C P : ∀ i, Finset (X i)) (Q : Finset (∀ j, Y j)) {cap : ℕ}
    (side : ∀ i, (C i).card ≤ cap) (list : Q.card ≤ cap) :
    (footprint a b C P Q).all.card ≤
      (Fintype.card I + Fintype.card J)*cap + ∑ i, (P i).card := by
  have one := (activeLabels_card a C).trans (sum_le_sum (s:=univ) (fun i _ => side i))
  rw [sum_const, card_univ, smul_eq_mul] at one
  have two := (card_union_le (activeLabels a C) (activeLabels a P)).trans
    (Nat.add_le_add one (activeLabels_card a P))
  have three : (Q.biUnion (tupleLabels b)).card ≤ Fintype.card J * cap := by
    refine card_biUnion_le.trans ((sum_le_sum (s:=Q) (fun p _ => tupleLabels_card b p)).trans ?_)
    rw [sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ list
  unfold Footprint.all footprint
  apply (card_union_le _ _).trans
  simp only [add_mul]
  omega

#print axioms trial_disjoint
#print axioms past_card
#print axioms avoid_exists
#print axioms first_avoids
#print axioms first_le
#print axioms footprint_card
end SliceCore.TensorTransport.Power.Passive
