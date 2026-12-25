module

public import OrderReversal

@[expose] public section
noncomputable section
namespace Multi.OrderReversal
open Finset Classical

/-- The comparison graph before connecting components: one K₄ per residue. -/
def cliqueGraph (a : ℕ) : Finset (Finset (Fin 4 × Fin a)) :=
  ((univ : Finset (Fin 4 × Fin 4 × Fin a)).filter fun t => t.1 ≠ t.2.1).image
    fun t => {(t.1, t.2.2), (t.2.1, t.2.2)}

variable {a : ℕ}

theorem mem_cliqueGraph {e : Finset (Fin 4 × Fin a)} :
    e ∈ cliqueGraph a ↔ ∃ x y : Fin 4 × Fin a, x.2 = y.2 ∧ x.1 ≠ y.1 ∧ e = {x, y} := by
  constructor
  · intro h
    obtain ⟨⟨i, j, r⟩, ht, rfl⟩ := mem_image.mp h
    exact ⟨(i, r), (j, r), rfl, (mem_filter.mp ht).2, rfl⟩
  · rintro ⟨⟨i, r⟩, ⟨j, s⟩, hrs, hne, rfl⟩
    change r = s at hrs
    subst s
    exact mem_image.mpr ⟨(i, j, r), mem_filter.mpr ⟨mem_univ _, hne⟩, rfl⟩

theorem pair_mem_cliqueGraph {x y : Fin 4 × Fin a} :
    {x, y} ∈ cliqueGraph a ↔ x.2 = y.2 ∧ x.1 ≠ y.1 := by
  refine ⟨fun h => ?_, fun h => mem_cliqueGraph.mpr ⟨x, y, h.1, h.2, rfl⟩⟩
  obtain ⟨p, q, hpq, hne, he⟩ := mem_cliqueGraph.mp h
  have hp : p ∈ ({x, y} : Finset _) := he.symm ▸ mem_insert_self _ _
  have hq : q ∈ ({x, y} : Finset _) := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨hpq, hne⟩
  · exact ⟨hpq.symm, hne.symm⟩
  · exact (hne rfl).elim

theorem cliqueGraph_graph (a : ℕ) : Graph (cliqueGraph a) := by
  intro e he
  obtain ⟨x, y, _, hne, rfl⟩ := mem_cliqueGraph.mp he
  exact card_pair fun h => hne (congrArg Prod.fst h)

theorem cliqueGraph_degree (x : Fin 4 × Fin a) :
    #{e ∈ cliqueGraph a | x ∈ e} = 3 := by
  let f (i : Fin 4) : Finset (Fin 4 × Fin a) := {x, (i, x.2)}
  have inc : (cliqueGraph a).filter (x ∈ ·) = (univ.erase x.1).image f := by
    ext e
    constructor
    · intro h
      obtain ⟨he, hx⟩ := mem_filter.mp h
      obtain ⟨p, q, hpq, hne, rfl⟩ := mem_cliqueGraph.mp he
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_image.mpr ⟨q.1, mem_erase.mpr ⟨hne.symm, mem_univ _⟩, by simp [f, hpq]⟩
      · exact mem_image.mpr ⟨p.1, mem_erase.mpr ⟨hne, mem_univ _⟩, by
          simp [f, ← hpq, pair_comm]⟩
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨pair_mem_cliqueGraph.mpr ⟨rfl, (mem_erase.mp hi).1.symm⟩,
        mem_insert_self _ _⟩
  have inj : Set.InjOn f ↑(univ.erase x.1) := by
    intro i hi j _ hij
    have h : (i, x.2) ∈ f j := hij ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp h with h | h
    · exact ((mem_erase.mp hi).1 (congrArg Prod.fst h)).elim
    · exact congrArg Prod.fst (mem_singleton.mp h)
  rw [inc, card_image_of_injOn inj, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem cliqueGraph_card (a : ℕ) : (cliqueGraph a).card = 6*a := by
  have count : (∑ x : Fin 4 × Fin a, #{e ∈ cliqueGraph a | x ∈ e}) =
      ∑ e ∈ cliqueGraph a, e.card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter, filter_mem_eq_inter, univ_inter]
  rw [sum_congr rfl (fun e he => cliqueGraph_graph a e he)] at count
  simp only [cliqueGraph_degree, sum_const, smul_eq_mul, card_univ, Fintype.card_prod,
    Fintype.card_fin] at count
  omega

/-- A cover can omit at most one vertex at each residue; omitting layer zero attains this. -/
theorem cliqueGraph_cover (a k : ℕ) :
    (∃ C, Cover (cliqueGraph a) C ∧ C.card ≤ k) ↔ 3*a ≤ k := by
  constructor
  · rintro ⟨C, hC, hk⟩
    have inj : Set.InjOn (Prod.snd : Fin 4 × Fin a → Fin a) ↑(univ \ C) := by
      intro x hx y hy hxy
      by_cases h : x.1 = y.1
      · exact Prod.ext h hxy
      obtain ⟨v, hv, hvC⟩ := hC _ (pair_mem_cliqueGraph.mpr ⟨hxy, h⟩)
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ((mem_sdiff.mp hx).2 hvC).elim
      · exact ((mem_sdiff.mp hy).2 hvC).elim
    have bound := card_le_univ ((univ \ C).image Prod.snd)
    rw [card_image_of_injOn inj, Fintype.card_fin] at bound
    have total := card_sdiff_add_card_eq_card (subset_univ C)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at total
    omega
  · intro hk
    refine ⟨(univ.erase (0 : Fin 4)) ×ˢ (univ : Finset (Fin a)), ?_, ?_⟩
    · intro e he
      obtain ⟨x, y, _, hne, rfl⟩ := mem_cliqueGraph.mp he
      by_cases h : x.1 = 0
      · refine ⟨y, by simp, ?_⟩
        exact mem_product.mpr ⟨mem_erase.mpr ⟨h ▸ hne.symm, mem_univ _⟩, mem_univ _⟩
      · exact ⟨x, mem_insert_self _ _, mem_product.mpr
          ⟨mem_erase.mpr ⟨h, mem_univ _⟩, mem_univ _⟩⟩
    · rw [card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ,
        Fintype.card_fin, Fintype.card_fin]
      exact hk

theorem cliqueGraph_mark (x : Fin 4 × Fin a) :
    x = (0, x.2) ∨ {x, (0, x.2)} ∈ cliqueGraph a := by
  by_cases h : x.1 = 0
  · exact Or.inl (Prod.ext h rfl)
  · exact Or.inr (pair_mem_cliqueGraph.mpr ⟨rfl, h⟩)

#check mem_cliqueGraph
#check pair_mem_cliqueGraph
#check cliqueGraph_graph
#check cliqueGraph_degree
#check cliqueGraph_card
#check cliqueGraph_cover
#check cliqueGraph_mark
#print axioms mem_cliqueGraph
#print axioms pair_mem_cliqueGraph
#print axioms cliqueGraph_graph
#print axioms cliqueGraph_degree
#print axioms cliqueGraph_card
#print axioms cliqueGraph_cover
#print axioms cliqueGraph_mark
end Multi.OrderReversal
