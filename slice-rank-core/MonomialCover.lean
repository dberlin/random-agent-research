module

public import MonomialCoverTransform
public import TwoListGuardBase

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover
open Classical Finset MvPolynomial

variable {I F : Type} [Field F] {A : I → Type} {R : Set (Pattern I)}

/-- Each output names one input tuple. Zero weights permit unused rows. -/
def table (o : I) (row : A o → ∀ i, A i) (w : A o → F) (x : ∀ i, A i) :=
  if x = row (x o) then w (x o) else 0

def Covers (o : I) (row : A o → ∀ i, A i) (w : A o → F) (S : Finset (Σ i, A i)) : Prop :=
  (∀ v ∈ S, v.1 ≠ o) ∧ ∀ z, w z ≠ 0 → ∃ i, (⟨i, row z i⟩ : Σ i, A i) ∈ S

/-- All bipartitions, with no preferred orientation. -/
def ordinary (I : Type) : Set (Pattern I) := {p | p.parts.card = 2}

variable [Fintype I]

theorem singleton (i j : I) (ne : i ≠ j) :
    ∃ p ∈ ordinary I, p.parts = {{i}, univ.erase i} := by
  let c := Joint.TwoList.single i j ne
  refine ⟨c.pat, c.two, ?_⟩
  have erase : univ \ {i} = univ.erase i := by ext; simp
  simp [c, Joint.TwoList.Cut.pat, Joint.TwoList.Cut.rest, Joint.TwoList.single, erase]

theorem available [Nontrivial I] : (ordinary I).Nonempty := by
  obtain ⟨i, j, ne⟩ := exists_pair_ne I
  obtain ⟨p, hp, _⟩ := singleton i j ne
  exact ⟨p, hp⟩

/-- Assign nonzero entries to covering vertices. Overwriting a vertex's
coordinate before reading its assigned entries gives a legal multiplier. -/
theorem admits_supported (S : Finset (Σ i, A i)) {T : (∀ i, A i) → F}
    (cuts : ∀ v ∈ S, ∃ p ∈ R, p.parts = {{v.1}, univ.erase v.1})
    (hit : ∀ x, T x ≠ 0 → ∃ i, (⟨i,x i⟩ : Σ i, A i) ∈ S) : Admits R T S.card := by
  have pick (x) (hx : T x ≠ 0) : ∃ v : S, x v.val.1 = v.val.2 := by
    obtain ⟨i, hi⟩ := hit x hx
    exact ⟨⟨⟨i,x i⟩,hi⟩, rfl⟩
  let piece (v : S) (x) := if h : T x ≠ 0 then
      (if v = (pick x h).choose then T x else 0) else 0
  let a (v : S) (u : A v.val.1) : F := if u = v.val.2 then 1 else 0
  let b (v : S) (x) := piece v (Function.update x v.val.1 v.val.2)
  have eq (v : S) (x : ∀ i, A i) : a v (x v.val.1) * b v x = piece v x := by
    by_cases hx : x v.val.1 = v.val.2
    · have update : Function.update x v.val.1 v.val.2 = x :=
        Function.update_eq_iff.mpr ⟨hx.symm, fun _ _ => rfl⟩
      simp [a,b,hx,update]
    rw [show a v (x v.val.1) = 0 from ite_eq_right hx, zero_mul]
    by_cases h : T x ≠ 0
    · have ne : v ≠ (pick x h).choose := fun e => hx (e.symm ▸ (pick x h).choose_spec)
      simp [piece,h,ne]
    · simp [piece,h]
  have total : T = fun x => ∑ v : S, a v (x v.val.1) * b v x := by
    funext x
    by_cases h : T x ≠ 0
    · simp [eq,piece,h]
    · simp [eq,piece,not_ne_iff.mp h]
  rw [total, ← Fintype.card_coe]
  apply admits_sum (fun v : S => fun x => a v (x v.val.1) * b v x)
  intro v
  apply admits_slice _ (cuts v.val v.property)
  intro x y same
  apply congrArg (piece v)
  exact Function.update_eq_iff.mpr ⟨by simp, fun i hi => by
    rw [Function.update_of_ne hi, same i hi]⟩

theorem admits_cover {o : I} {row : A o → ∀ i, A i} {w : A o → F}
    (cuts : ∀ i, i ≠ o → ∃ p ∈ R, p.parts = {{i}, univ.erase i})
    {S : Finset (Σ i, A i)} (h : Covers o row w S) : Admits R (table o row w) S.card := by
  apply admits_supported S (fun v hv => cuts _ (h.1 v hv))
  intro x hx
  unfold table at hx
  split at hx
  · rename_i e
    obtain ⟨i, hi⟩ := h.2 _ hx
    exact ⟨i, by rw [congrFun e i]; exact hi⟩
  · contradiction

variable [∀ i, Fintype (A i)] {o : I} {row : A o → ∀ i, A i} {w : A o → F}

theorem cover_of_admits (proper : ∀ p ∈ R, 1 < p.parts.card) (out : ∀ z, row z o = z)
    {m : ℕ} (h : Admits R (table o row w) m) :
    ∃ S, Covers o row w S ∧ S.card ≤ m := by
  cases isEmpty_or_nonempty (A o) with
  | inl empty => exact ⟨∅, ⟨by simp, fun z => isEmptyElim z⟩, Nat.zero_le _⟩
  | inr nonempty =>
    obtain ⟨z₀⟩ := nonempty
    obtain ⟨P, prime, mem, bound⟩ := row_prime_height o (row z₀) proper h
    have size := card_le_of_height bound
    let S := univ.filter (fun v : Σ i, A i => v.1 ≠ o ∧ X v ∈ P)
    refine ⟨S, ⟨fun v hv => (mem_filter.mp hv).2.1, ?_⟩,
      size S fun v hv => (mem_filter.mp hv).2.2⟩
    intro z hz
    have e : transform o z (table o row w) = C (w z) * monomialOn F (univ.erase o) (row z) := by
      unfold transform
      rw [sum_eq_single (row z)]
      · simp [table, out]
      · intro x _ ne
        by_cases hxo : x o = z <;> simp [table, hxo, ne]
      · simp
    have prod := (prime.mem_or_mem (e ▸ mem z : C (w z) * monomialOn F
      (univ.erase o) (row z) ∈ P)).resolve_left (P.notMem_of_isUnit ((isUnit_iff_ne_zero.mpr hz).map C))
    obtain ⟨i, hi, hv⟩ := Ideal.IsPrime.prod_mem_iff.mp prod
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hi).1, hv⟩⟩

/-- Theorem 25, including arbitrary families of nontrivial partitions
containing all the input singleton cuts. -/
theorem rank_eq_cover [Nonempty I] (hr : R.Nonempty)
    (proper : ∀ p ∈ R, 1 < p.parts.card)
    (cuts : ∀ i, i ≠ o → ∃ p ∈ R, p.parts = {{i}, univ.erase i})
    (out : ∀ z, row z o = z) (w : A o → F) :
    IsLeast {n | ∃ S, Covers o row w S ∧ S.card = n} (rank hr (table o row w)) := by
  have le {S} (hs : Covers o row w S) := rank_le hr (admits_cover cuts hs)
  obtain ⟨S, hs, bound⟩ := cover_of_admits proper out (ranked hr (table o row w))
  refine ⟨⟨S, hs, le_antisymm bound (le hs)⟩, ?_⟩
  rintro _ ⟨s, hit, rfl⟩
  exact le hit

theorem ordinary_rank [Nontrivial I] (out : ∀ z, row z o = z) (w : A o → F) :
    IsLeast {n | ∃ S, Covers o row w S ∧ S.card = n}
      (rank available (table o row w)) :=
  rank_eq_cover available (fun _ hp => by rw [show _ = 2 from hp]; decide)
    (fun i hi => singleton i o hi) out w

#check cover_of_admits
#print axioms cover_of_admits
#check rank_eq_cover
#print axioms rank_eq_cover
#check ordinary_rank
#print axioms ordinary_rank
end SliceCore.Block.Rectangular.MonomialCover
