module

public import DenseHCAcyclicCount

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

def budget (K b : ℕ) := K ^ 3 + (K - 1) * (b + K ^ 3)

/-- A witness for virtual completion. `Wired` tests only labels incident to
wires. Later applications guarantee large shores separately. -/
structure CertificateForest {V I : Type} (G : DGraph V) (p : Labels V I)
    (L : ℕ) (F : DGraph V) : Prop where
  forest : Forest F
  actual : Contains G F
  unequal : ∀ i j, F i j → p.row i ≠ p.col j
  small : arcCount F ≤ L
  balance : Balanced p F
  wired : Wired p F

variable {V I : Type} [Fintype V] [Nontrivial V] [Fintype I] {G : DGraph V}
  {p : Labels V I} {f : V → V} {K b L : ℕ}

theorem Minimal.bound (h : Minimal G p f) (hk : Fintype.card I ≤ K) (hb : Imbalance p b) :
    (bad p f).card ≤ budget K b := by
  have high := dag_bound (h.no_live hk) (highSet K p f) p.row (p.col ∘ f)
    (fun _ hi => (mem_filter.mp hi).2) _ (initial_bound h.1.2 hb) univ
    (fun _ _ _ _ => mem_univ _)
  simp only [mem_univ, and_self, filter_true, card_univ] at high
  have hr := rare_bound hk p f
  have sub : bad p f ⊆ rare K p f ∪ highSet K p f := by
    intro i hi
    by_cases hm : i ∈ highSet K p f
    · exact mem_union_right _ hm
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hm⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add hr (high.trans (Nat.mul_le_mul (Nat.sub_le_sub_right hk 1)
      (Nat.add_le_add_left hr b))))

/-- No accuracy or support assumption on the labels or on the tour. All and
only unequal transitions of the minimizing tour are retained. -/
theorem thin (hk : Fintype.card I ≤ K) (hb : Imbalance p b)
    (hbudget : budget K b ≤ L) (hn : L < Fintype.card V) (ht : Hamiltonian (virtual G p)) :
    ∃ F, CertificateForest G p L F := by
  obtain ⟨g,hg⟩ := choose_minimal _ ht
  have bound := (hg.bound hk hb).trans hbudget
  let S := univ.filter fun i => p.row i = p.col (g i)
  have cut_iff : ∀ i, i ∉ S ↔ p.row i ≠ p.col (g i) := by simp [S]
  have ne : S.Nonempty := by
    by_contra he
    have all : bad p g = univ := by
      apply eq_univ_of_forall
      exact fun i => mem_filter.mpr ⟨mem_univ _,(cut_iff i).mp (fun hi => he ⟨i,hi⟩)⟩
    rw [all,card_univ] at bound
    exact (not_lt_of_ge bound) hn
  refine ⟨cut g S, cut.forest hg.1.2 ne, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i _ ⟨hi,rfl⟩
    exact (hg.1.1 i).resolve_right (fun h => (cut_iff i).mp hi h.2)
  · rintro i _ ⟨hi,rfl⟩; exact (cut_iff i).mp hi
  · rw [cut.count, size_nat, Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Nat.cast_le.mpr
    simpa only [cut_iff, bad] using bound
  · apply cut.balance hg.1.2
    intro a
    have eq : (fun i => i ∈ S ∧ p.row i = a) = (fun i => i ∈ S ∧ p.col (g i) = a) := by
      funext i
      apply propext
      apply and_congr_right
      intro hi
      rw [(mem_filter.mp hi).2]
    exact congrArg (fun P : V → Prop => Nat.card (Subtype P)) eq
  · intro P labels fixed ends starts v w hv
    refine hg.1.2 P ?_ v hv w
    intro i hi
    by_cases h : i ∈ S
    · have hl := (ends i ((cut.end_iff _ _ _).mpr h)).mp hi
      have eq : p.row i = p.col (g i) := (mem_filter.mp h).2
      exact (starts _ ((cut.start_iff hg.1.2.inj _ _).mpr h)).mpr (eq ▸ hl)
    · exact (fixed _ _ ⟨h,rfl⟩).mp hi

theorem virtual_iff (hk : Fintype.card I ≤ K) (hb : Imbalance p b)
    (hbudget : budget K b ≤ L) (hn : L < Fintype.card V) :
    Hamiltonian (virtual G p) ↔ ∃ F, CertificateForest G p L F := by
  refine ⟨thin hk hb hbudget hn, ?_⟩
  rintro ⟨F,h⟩
  exact virtual_of_wires h.actual h.forest.toPartial h.balance h.wired

end DenseHC.Factor
