module

public import Counting

@[expose] public section
noncomputable section
namespace Multi.OrderedFamily
open Finset Classical

variable {a b c n : ℕ}

/-- For each left vertex and right block, select one of the b right vertices. -/
abbrev Choices (c a b : ℕ) := Fin c × Fin a → Fin b
abbrev Labels (c a b n : ℕ) := (Fin c ⊕ Fin a × Fin b) ≃ Fin n

def pair (v : Labels c a b n) (f : Choices c a b) (p : Fin c × Fin a) : Finset (Fin n) :=
  {v (.inl p.1), v (.inr (p.2, f p))}

def edges (v : Labels c a b n) (f : Choices c a b) := univ.image (pair v f)

private theorem identify {v : Labels c a b n} {f g : Choices c a b} {p q : Fin c × Fin a}
    (eq : pair v f p = pair v g q) : p = q ∧ f p = g q := by
  have hl : v (.inl p.1) ∈ pair v g q := eq ▸ (by simp [pair] : v (.inl p.1) ∈ pair v f p)
  have hr : v (.inr (p.2, f p)) ∈ pair v g q :=
    eq ▸ (by simp [pair] : v (.inr (p.2, f p)) ∈ pair v f p)
  simp [pair] at hl hr
  exact ⟨Prod.ext hl hr.1, hr.2⟩

theorem simple (v : Labels c a b n) (f : Choices c a b) : Graph (edges v f) := by
  intro t ht
  obtain ⟨p, _, rfl⟩ := mem_image.mp ht
  simp [pair]

theorem size (v : Labels c a b n) (f : Choices c a b) : (edges v f).card = c * a := by
  have inj : Function.Injective (pair v f) := fun _ _ eq => (identify eq).1
  rw [edges, card_image_of_injective _ inj, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

private theorem recover (v : Labels c a b n) : Function.Injective (edges v) := by
  intro f g eq
  funext p
  have h : pair v f p ∈ edges v g := eq ▸ (mem_image_of_mem _ (mem_univ p) : pair v f p ∈ edges v f)
  obtain ⟨q, _, e⟩ := mem_image.mp h
  obtain ⟨rfl, val⟩ := identify e
  exact val.symm

/-- Two equal target sets force equality of the graphs: the union cannot add a column. -/
theorem targets_injective {V D : Type} {S : V → Finset D} (hs : Separates S)
    (A : Finset (Finset D)) {E G : Finset (Finset V)} (he : Graph E) (hg : Graph G)
    (h : targets S A E = targets S A G) : E = G := by
  have both : Graph (E ∪ G) := by
    intro t ht
    exact (mem_union.mp ht).elim (he t) (hg t)
  have eq : targets S A (E ∪ G) = targets S A G := by
    rw [show targets S A (E ∪ G) = targets S A E ∪ targets S A G by
      ext t; simp only [targets, image_union, mem_union]; tauto, h, union_idempotent]
  have sz := congrArg Finset.card eq
  rw [count_targets hs both, count_targets hs hg] at sz
  have same := congrArg Finset.card h
  rw [count_targets hs he, count_targets hs hg] at same
  exact (eq_of_subset_of_card_le subset_union_left (by omega : (E ∪ G).card ≤ E.card)).trans
    (eq_of_subset_of_card_le subset_union_right (by omega : (E ∪ G).card ≤ G.card)).symm

def width (n c a : ℕ) := (aux n).card + c * a

def family (v : Labels c a b n) (f : Choices c a b) := targets (code n) (aux n) (edges v f)

theorem distinct (v : Labels c a b n) : Function.Injective (family v) := by
  intro f g h
  exact recover v (targets_injective (code_separates n) (aux n) (simple v f) (simple v g) h)

theorem affordable (hn : 2 ≤ n) (v : Labels c a b n) (f : Choices c a b) :
    Fits (family v f) (width n c a + c) := by
  apply (exact_cost (code_separates n) (simple v f) (aux_spec hn).1 _).mpr
  refine ⟨univ.image (fun i : Fin c => v (.inl i)), ?_, ?_⟩
  · intro t ht
    obtain ⟨p, _, rfl⟩ := mem_image.mp ht
    exact ⟨v (.inl p.1), by simp [pair], mem_image.mpr ⟨p.1,mem_univ _,rfl⟩⟩
  · rw [size]
    exact Nat.add_le_add_left (card_image_le.trans (by simp)) _

def order (v : Labels c a b n) (f : Choices c a b) :
    Fin (width n c a) ≃ ↥(family v f) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, family, count_targets (code_separates n) (simple v f), size, width])).symm

abbrev Index (c a b m : ℕ) := Choices c a b × Equiv.Perm (Fin m)

def orderedColumns (v : Labels c a b n) (x : Index c a b (width n c a))
    (i : Fin (width n c a)) := (order v x.1 (x.2 i)).val

theorem section_set (v : Labels c a b n) (x : Index c a b (width n c a)) :
    univ.image (orderedColumns v x) = family v x.1 := by
  ext t
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact (order v x.1 (x.2 i)).property
  · intro h
    exact mem_image.mpr ⟨x.2.symm ((order v x.1).symm ⟨t,h⟩), mem_univ _, by simp [orderedColumns]⟩

theorem faithful (v : Labels c a b n) : Function.Injective (orderedColumns v) := by
  rintro ⟨f,p⟩ ⟨g,q⟩ eq
  have same : f = g := distinct v (by
    rw [← show univ.image (orderedColumns v (f,p)) = family v f from section_set v (f,p),
      ← show univ.image (orderedColumns v (g,q)) = family v g from section_set v (g,q), eq])
  subst g
  have perm : p = q := by
    apply Equiv.ext
    intro i
    exact (order v f).injective (Subtype.ext (congrFun eq i))
  rw [perm]

theorem population (c a b m : ℕ) : Fintype.card (Index c a b m) = b ^ (c*a) * m.factorial := by
  simp only [Index, Choices, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm]

#check affordable
#check faithful
#print axioms affordable
#print axioms faithful
#print axioms population
end Multi.OrderedFamily
