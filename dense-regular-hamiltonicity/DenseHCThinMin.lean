module

public import DenseHCTypeCycle

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V I : Type} [Fintype V] {G : DGraph V} {p : Labels V I} {f : V → V} {K : ℕ}

noncomputable def bad (p : Labels V I) (f : V → V) :=
  univ.filter fun i => p.row i ≠ p.col (f i)

def heavy (K : ℕ) (p : Labels V I) (f : V → V) : DGraph I := fun a b =>
  a ≠ b ∧ K + 1 ≤ (univ.filter fun i => arcType p f i = (a,b)).card

def Minimal (G : DGraph V) (p : Labels V I) (f : V → V) :=
  Tour (virtual G p) f ∧ ∀ g, Tour (virtual G p) g → (bad p f).card ≤ (bad p g).card

theorem choose_minimal (p : Labels V I) (h : Hamiltonian (virtual G p)) :
    ∃ f, Minimal G p f := by
  let T := univ.filter (Tour (virtual G p))
  obtain ⟨g,hg⟩ := h
  have hn : T.Nonempty := ⟨g,mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  obtain ⟨f,hf,hm⟩ := exists_min_image T (fun g => (bad p g).card) hn
  exact ⟨f,(mem_filter.mp hf).2, fun g ht => hm _ (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

theorem Minimal.no_cut [Nontrivial V] (h : Minimal G p f) {S : Finset V}
    (ne : S.Nonempty) (sub : S ⊆ bad p f) (hb : Balanced p (cut f S)) :
    ¬ Wired p (cut f S) := by
  intro hw
  have hp := cut.partialPerm h.1.2.inj S
  obtain ⟨g,hg,hc⟩ := hw.join hb hp
  have agree : ∀ i ∉ S, g i = f i := fun i hi => hg.fixed ⟨hi,rfl⟩ hp
  have fresh : ∀ i ∈ S, i ≠ g i ∧ p.row i = p.col (g i) := by
    intro i hi
    refine ⟨?_, ((hg.2 i).resolve_left (fun he => he.1 hi)).2.2⟩
    intro e
    obtain ⟨j,hj⟩ := exists_ne i
    exact hj (hc (fun x => x = i) (fun x eq => by rw [eq, ← e]) i rfl j)
  have tour : Tour (virtual G p) g := by
    refine ⟨?_,hc⟩
    intro i
    by_cases hi : i ∈ S
    · exact Or.inr (fresh _ hi)
    · rw [agree _ hi]; exact h.1.1 i
  have strict : bad p g ⊂ bad p f := by
    constructor
    · intro i hi
      have hne := (mem_filter.mp hi).2
      have hs : i ∉ S := fun hs => hne (fresh _ hs).2
      rw [agree _ hs] at hne
      exact mem_filter.mpr ⟨mem_univ _,hne⟩
    · intro back
      obtain ⟨i,hi⟩ := ne
      exact (mem_filter.mp (back (sub hi))).2 (fresh _ hi).2
  exact (not_lt_of_ge (h.2 g tour)) (card_lt_card strict)

omit [Fintype V] in
private theorem filter_bound {s : Finset V} {P : V → Prop} {a b : DecidablePred P} {m : ℕ}
    (le : m ≤ (@Finset.filter V P a s).card) : m ≤ (@Finset.filter V P b s).card := by
  rw [Subsingleton.elim b a]
  exact le

theorem Minimal.no_live [Nontrivial V] [Fintype I] (h : Minimal G p f)
    (hk : Fintype.card I ≤ K) (A : Finset I) : ¬ Live (heavy K p f) A := by
  intro hl
  obtain ⟨d⟩ := hl.cycle
  obtain ⟨o⟩ := Listing.exists_of_cycle h.1.2
  have many : ∀ t ∈ d.types, d.types.card + 1 ≤
      (univ.filter fun x => 0 ≤ o.rank x ∧ arcType p f x = t).card := by
    rintro ⟨a,b⟩ ht
    have le := Nat.succ_le_succ (d.types_card.trans hk)
    simp only [Nat.zero_le, true_and]
    exact le.trans (d.types_edge ht).2
  obtain ⟨S,hs,_⟩ := mark_pairs o.injective (arcType p f) d.types 0 (by
    intro t ht
    exact filter_bound (many t ht))
  obtain ⟨t,ht⟩ := d.types_nonempty
  obtain ⟨a,_,ha,_⟩ := hs.pair t ht
  apply h.no_cut (S := S) ⟨a,ha⟩ _ (d.balance h.1.2 hs) (cut.wired_paired h.1.2 o hs)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(d.types_edge (hs.only _ hi)).1⟩

end DenseHC.Factor
