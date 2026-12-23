import Dictionary

/-! The public indexed dictionary, allowing coincident blocks. Neither the
maximum load nor an auxiliary deduplication bound is supplied by the caller. -/
namespace IntersectionProtocol.Blocks
open Finset Layer
variable {α ι : Type*} [DecidableEq α]

noncomputable def maxLoad (P : Finset (Finset α)) (I : Finset ι) (C : ι → Finset α) : ℕ :=
  P.sup fun Z => ⌈∑ i ∈ I, mass (uniform id (C i)) Z⌉₊

structure Approximate (P : Finset (Finset α)) (I : Finset ι) (C : ι → Finset α)
    (g w q h : ℕ) : Prop where
  width : 0 < w
  order : 0 < q
  nonempty : ∀ i ∈ I, (C i).Nonempty
  freq : ∀ x, (I.filter (fun i => x ∈ C i)).card ≤ h
  approx : ∀ Z ∈ P, ∃ R ⊆ I, R.card ≤ w ∧ (∀ i ∈ R, C i ⊆ Z) ∧
    16*q*(Z \ R.biUnion C).card ≤ g+Z.card

variable {P : Finset (Finset α)} {I : Finset ι} {C : ι → Finset α} {g w q h : ℕ}

theorem Approximate.deduplicate (a : Approximate P I C g w q h) :
    Dictionary P (I.image C) g w q h (maxLoad P I C) := by
  classical
  refine ⟨a.width, a.order, ?_, ?_, ?_, ?_⟩
  · intro S hs
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    exact a.nonempty i hi
  · intro x
    have sub : (I.image C).filter (x ∈ ·) ⊆ (I.filter (fun i => x ∈ C i)).image C := by
      intro S hs
      obtain ⟨hm, hx⟩ := mem_filter.mp hs
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hx⟩, rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (a.freq x))
  · intro Z hz
    obtain ⟨R, sub, card, inc, miss⟩ := a.approx Z hz
    refine ⟨R.image C, image_mono C sub, card_image_le.trans card, ?_, ?_⟩
    · intro S hs
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
      exact inc i hi
    · have eq : (R.image C).biUnion id = R.biUnion C := by ext x; simp
      rwa [eq]
  · intro Z hz
    have le : ⌈∑ i ∈ I, mass (uniform id (C i)) Z⌉₊ ≤ maxLoad P I C :=
      le_sup (f := fun Z => ⌈∑ i ∈ I, mass (uniform id (C i)) Z⌉₊) hz
    refine le_trans ?_ ((Nat.le_ceil _).trans (Nat.cast_le.mpr le))
    exact sum_image_le_of_nonneg (fun S _ => sum_nonneg fun x _ => uniform_nn id S x)

variable [Fintype α]

/-- Theorem 9 for the original indexed blocks. `maxLoad` is the maximum of
the ceilings, and the logarithm can use the smaller number of distinct blocks. -/
theorem Approximate.core (a : Approximate P I C g w q h) (k : ℕ) (hg : Fintype.card α = 2*k+g) :
    ∃ t : Tree (Finset α) (Finset α) (Finset α),
      t.depth ≤ coreBits (maxLoad P I C) w q h (Nat.clog 2 (I.image C).card) (Nat.clog 2 P.card) ∧
      ∀ x y, x.card = k → y.card = k → x ∩ y ∈ P →
        t.eval x y ⊆ x ∩ y ∧ 2*q*((x ∩ y) \ t.eval x y).card ≤ g+(t.eval x y).card := by
  obtain ⟨t, ht, he⟩ := a.deduplicate.core k hg
  exact ⟨t, ht, fun x y hx hy hz => he x y ⟨hx, hy, hz⟩⟩

theorem indexed_protocol (P : Finset (Finset α)) (col : Finset α → Bool) (k g w h : ℕ)
    (I : Finset ι) (C : ι → Finset α) (hg : Fintype.card α = 2*k+g)
    (a : Approximate P I C g w (Core.order P col k g) h) :
    let q := Core.order P col k g
    let b := Nat.clog 2 P.card
    ∃ t : Tree (Finset α) (Finset α) Bool,
      t.depth ≤ 2*(b+1)*Core.bits q b + coreBits (maxLoad P I C) w q h (Nat.clog 2 (I.image C).card) b ∧
      ∀ x y, x.card = k → y.card = k → x ∩ y ∈ P → t.eval x y = col (x ∩ y) := by
  intro q b
  obtain ⟨t, ht, he⟩ := dictionary_protocol P _ col k g w h _ hg a.deduplicate
  exact ⟨t, ht, fun x y hx hy hz => he x y ⟨hx, hy, hz⟩⟩
end IntersectionProtocol.Blocks
