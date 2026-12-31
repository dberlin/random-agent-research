module

public import DenseHCRelocateWires

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V I : Type} [Fintype V] {F G H : DGraph V} {p : Labels V I} {L : ℕ}

noncomputable def support (F : DGraph V) := univ.filter fun i => ¬ Isolate F i

noncomputable def cell (p : Labels V I) (a : V) :=
  univ.filter fun i => p.row i = p.row a ∧ p.col i = p.col a

theorem size_filter (X : V → Prop) : size X = ((univ.filter X).card : ℝ) := by
  rw [size_nat, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem support_card (h : arcCount F ≤ L) : (support F).card ≤ 2 * L := by
  have hu : size (fun i => ¬ Isolate F i) ≤ size (fun i => ¬ EndRow F i) +
      size (fun i => ¬ StartCol F i) := by
    apply size_union_le
    intro i hi
    by_cases he : EndRow F i
    · exact Or.inr fun hs => hi ⟨he,hs⟩
    · exact Or.inl he
  have le : size (fun i => ¬ Isolate F i) ≤ (2 : ℝ) * L := by
    linarith [occupied_rows F, occupied_cols F]
  rw [size_nat,Nat.card_eq_fintype_card,Fintype.card_subtype] at le
  unfold support
  exact_mod_cast le

theorem cell_available (h : arcCount F ≤ L) {a : V} (ha : 2 * L < (cell p a).card) :
    SupportedCell p F a := by
  have hsub : ¬ cell p a ⊆ support F := fun hs =>
    (not_lt_of_ge ((card_le_card hs).trans (support_card h))) ha
  obtain ⟨x,hx,hn⟩ := not_subset.mp hsub
  have hi : Isolate F x := Classical.byContradiction fun hh => hn (mem_filter.mpr ⟨mem_univ _,hh⟩)
  exact ⟨x,hi,(mem_filter.mp hx).2⟩

/-- An abundance condition used only on newly permitted, unequal positions. -/
def Rich (G : DGraph V) (p : Labels V I) (L : ℕ) (a b : I) :=
  ∀ B : Finset V, B.card ≤ 2 * L → ∃ x y, G x y ∧ x ∉ B ∧ y ∉ B ∧
    p.row x = a ∧ p.col y = b ∧ 2 * L < (cell p x).card ∧ 2 * L < (cell p y).card

noncomputable def alien (G F : DGraph V) :=
  univ.filter fun e : V × V => F e.1 e.2 ∧ ¬ G e.1 e.2

private theorem alien_decreases {i j x y : V} (old : F i j) (miss : ¬ G i j) (he : G x y) :
    (alien G (move F i j x y)).card < (alien G F).card := by
  apply card_lt_card
  constructor
  · rintro ⟨a,b⟩ h
    obtain ⟨_,ha,hn⟩ := mem_filter.mp h
    rcases ha with ⟨ho,_⟩|eq
    · exact mem_filter.mpr ⟨mem_univ _,ho,hn⟩
    · change (a,b) = (x,y) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact (hn he).elim
  · intro back
    have orig : (i,j) ∈ alien G F := mem_filter.mpr ⟨mem_univ _,old,miss⟩
    have h := (mem_filter.mp (back orig)).2.1
    rcases h with ⟨_,ne⟩|eq
    · exact ne rfl
    · change (i,j) = (x,y) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact miss he

theorem materialize (legal : Legal false G) (sub : Contains H G)
    (more : ∀ i j, H i j → p.row i ≠ p.col j → ¬ G i j → Rich G p L (p.row i) (p.col j))
    (h : CertificateForest H p L F) : ∃ Q, CertificateForest G p L Q := by
  suffices descend : ∀ m : ℕ, ∀ D, CertificateForest H p L D → (alien G D).card = m →
      ∃ Q, CertificateForest G p L Q from descend _ F h rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro D hd hm
    by_cases all : Contains G D
    · exact ⟨D,hd.forest,all,hd.unequal,hd.small,hd.balance,hd.wired⟩
    simp only [Contains, not_forall] at all
    obtain ⟨i,j,edge,miss⟩ := all
    obtain ⟨x,y,he,hx,hy,hr,hc,cx,cy⟩ := more i j (hd.actual _ _ edge)
      (hd.unequal _ _ edge) miss (support D) (support_card hd.small)
    have free : ∀ v ∉ support D, Isolate D v := fun v hv =>
      Classical.byContradiction fun h' => hv (mem_filter.mpr ⟨mem_univ _,h'⟩)
    have mv : Relocation p D i j x y :=
      ⟨hd.forest,edge,free x hx,free y hy,fun e => legal.1 y (e ▸ he),hr.symm,hc.symm⟩
    have small := mv.arc_count.trans_le hd.small
    have next := hd.relocate mv (sub _ _ he) (cell_available small cx) (cell_available small cy)
    exact ih _ ((alien_decreases edge miss he).trans_eq hm) _ next rfl

end DenseHC.Factor
