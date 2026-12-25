module

public import TwoListGuardTheorem

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

variable {I J D : Type} [Fintype I] {X : I → Type} {a b c o : I} {k B : ℕ}

/-- Data produced by the unmarked induction, before choosing the field.
Axes outside the prefix may be singletons. -/
structure Prefix (level : I → ℕ) (k B m : ℕ) where
  Y : I → Type
  finite : ∀ i, Fintype (Y i)
  populated : ∀ i, Nonempty (Y i)
  width : ∀ i, @Fintype.card _ (finite i) ≤ B * k ^ increment (level i)
  n : ℕ
  cost : n ≤ B*k^2
  cuts : Fin n → Cut I
  early : ∀ j, ∀ i ∈ (cuts j).fixed, level i < m
  p : Fin (points k m) → ∀ i, Y i
  primary : ∀ (F : Type) [Field F], Primary (univ.filter fun i => level i < m) F cuts p

/-- Each earlier marker has a distinct label. For the output, the same
label may be reused once in every group. -/
private theorem labels [Nonempty J] {T : Type} [Fintype T] {N : ℕ}
    (room : Fintype.card T ≤ N ∨ Nonempty (T ≃ J × Fin N)) :
    ∃ (f : T → Fin N) (live : J → T → Prop), (∀ w, ∃ j, live j w) ∧
      ∀ j z w, live j z → live j w → f z = f w → z = w := by
  rcases room with h | h
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card T ≤ Fintype.card (Fin N) by simpa using h)
    exact ⟨f,fun _ _ => True,fun _ => ⟨Classical.arbitrary J,trivial⟩,
      fun _ _ _ _ _ eq => f.injective eq⟩
  · obtain ⟨e⟩ := h
    exact ⟨fun z => (e z).2,fun j z => (e z).1 = j,fun w => ⟨_,rfl⟩,
      fun _ _ _ hz hw eq => e.injective (Prod.ext (hz.trans hw.symm) eq)⟩

/-- It suffices to pack disjoint copies of each old alphabet and one
additional block. The latter contains all the keys and the star. -/
theorem place_prefixes [Nonempty J] [∀ i, Fintype (X i)]
    (level : I → ℕ) (target : D → I)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ao : a ≠ o) (bo : b ≠ o) (co : c ≠ o)
    (cover : ∀ i, i = a ∨ i = b ∨ i = c ∨ ∃ d, i = target d)
    (early : ∀ d, level a < level (target d) ∧ level c < level (target d))
    (systems : ∀ d, Prefix level k B (level (target d)))
    (pack : ∀ i, (Option D × Fin (B * k ^ increment (level i))) ↪ X i)
    (starRoom : 0 < B * k ^ increment (level c))
    (keyRoom : Fintype.card (X c) ≤ B * k ^ increment (level a) * Fintype.card (X b))
    (labelRoom : Fintype.card (X a) * Fintype.card (X b) + 1 ≤ Fintype.card (X o))
    (room : ∀ d, Fintype.card (X (target d)) ≤ points k (level (target d)) ∨
      Nonempty (X (target d) ≃ J × Fin (points k (level (target d))))) :
    ∃ M : Layout X J D a b c o, Nonempty (∀ d, Copy (M.sector d) M.star) ∧
      ∀ d, (M.sector d).n ≤ B*k^2 := by
  choose label live owner inj using fun d => labels (room d)
  let slot (i : I) (d : Option D) : Fin (B * k ^ increment (level i)) ↪ X i :=
    ⟨fun j => pack i (d,j), fun _ _ h => (Prod.mk.inj ((pack i).injective h)).2⟩
  have unique (i : I) {d e : Option D} {j l} (h : slot i d j = slot i e l) : d = e :=
    (Prod.mk.inj ((pack i).injective h)).1
  let region (d : D) := fun x => x ∈ Set.range (slot a (some d))
  let star := slot c none ⟨0,starRoom⟩
  let embed (d : D) (i : I) : (systems d).Y i ↪ X i :=
    let _ := (systems d).finite i
    ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb ((systems d).width i))).trans (slot i (some d))
  let S (d : D) : Sector X J a c := {
    target := target d
    past := univ.filter fun i => level i < level (target d)
    ax := mem_filter.mpr ⟨mem_univ _,(early d).1⟩
    ac := mem_filter.mpr ⟨mem_univ _,(early d).2⟩
    later := fun h => lt_irrefl _ (mem_filter.mp h).2
    region := region d
    pt := fun z i => embed d i ((systems d).p (label d z) i)
    live := live d
    owner := owner d
    n := (systems d).n
    cuts := (systems d).cuts
    early := fun j i hi => mem_filter.mpr ⟨mem_univ _,(systems d).early j i hi⟩ }
  obtain ⟨keys⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (X c) ≤
      Fintype.card (Fin (B * k ^ increment (level a)) × X b) by simpa using keyRoom)
  obtain ⟨out⟩ := Function.Embedding.nonempty_of_card_le (show
      Fintype.card (Option (X a × X b)) ≤ Fintype.card (X o) by simpa using labelRoom)
  let key : X c ↪ X a × X b := ⟨fun x => (slot a none (keys x).1,(keys x).2), by
    intro x y h
    have e := Prod.mk.inj h
    exact keys.injective (Prod.ext ((slot a none).injective e.1) e.2)⟩
  let M : Layout X J D a b c o := {
    ab, ac, bc, ao, bo, co, star, key, level
    label := ⟨fun p => out (some p), fun _ _ h => Option.some.inj (out.injective h)⟩
    baseline := out none
    unused := fun _ h => by cases out.injective h
    sector := S
    away := by
      rintro d w ⟨i,hi⟩
      cases unique a (d := some d) (e := none) (j := i) (l := (keys w).1) hi
    disjoint := by
      rintro d e x ⟨i,rfl⟩ ⟨j,h⟩
      exact Option.some.inj (unique a h.symm)
    before := fun _ _ h => (mem_filter.mp h).2
    cover := cover }
  refine ⟨M,⟨fun d => ?_⟩,fun d => (systems d).cost⟩
  refine ⟨(systems d).Y,(systems d).populated,_,(systems d).p,embed d,?_,label d,inj d,
    fun _ _ _ => rfl,(systems d).primary⟩
  intro y
  refine ⟨⟨_,rfl⟩,?_⟩
  intro h
  have eq : (some d : Option D) = none := unique c (d := some d) (e := none)
    (j := Fin.castLE ((systems d).width c) (@Fintype.equivFin _ ((systems d).finite c) (y c)))
    (l := ⟨0,starRoom⟩) h
  contradiction

#check place_prefixes
#print axioms place_prefixes
end SliceCore.Block.Joint.TwoList
