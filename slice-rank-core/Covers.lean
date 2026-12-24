module

public import Antichain
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
namespace SliceCore.Support

open Classical
variable {I V : Type} {G : Support I V} {C : Finset V} {k : ℕ} (F : Type) [Field F]

/-- Assign each edge to one covering vertex. In a slice for `v`, overwrite its
slot before consulting the assignment, so the partner ignores that slot. -/
theorem Covers.decompose (h : G.Covers C) (size : C.card = k) :
    ∃ D : Decomp (G.table F) k, ∀ v ∈ C, ∃ j, D.slot j = G.part v ∧
      D.factor j = fun u => if u = v then 1 else 0 := by
  let e : Fin k ≃ ↥C := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let v (j : Fin k) : V := e j
  have hit (x : I → V) (hx : x ∈ G.edges) : ∃ j, x (G.part (v j)) = v j := by
    obtain ⟨i, hi⟩ := h x hx
    obtain ⟨j, hj⟩ := e.surjective ⟨x i, hi⟩
    have eq : v j = x i := congrArg Subtype.val hj
    exact ⟨j, by rw [eq, G.placed x hx i]⟩
  let assigned (j : Fin k) (x : I → V) : F :=
    if hx : x ∈ G.edges then if j = (hit x hx).choose then 1 else 0 else 0
  let i (j : Fin k) := G.part (v j)
  let update (j : Fin k) (x : I → V) (s : I) := if s = i j then v j else x s
  refine ⟨⟨i, fun j u => if u = v j then 1 else 0, fun j x => assigned j (update j x),
    ?_, ?_⟩, ?_⟩
  · intro j x y hxy
    apply congrArg (assigned j)
    funext s
    by_cases hs : s = i j
    · simp [update, hs]
    · simp [update, hs, hxy s hs]
  · intro x
    have term (j : Fin k) : (if x (i j) = v j then (1 : F) else 0) *
        assigned j (update j x) = assigned j x := by
      by_cases hj : x (i j) = v j
      · have hu : update j x = x := by
          funext s
          by_cases hs : s = i j <;> simp [update, hs, hj]
        rw [hu, ite_eq_left hj, one_mul]
      · rw [ite_eq_right hj, zero_mul]
        unfold assigned
        split
        · rename_i hx
          have ne : j ≠ (hit x hx).choose := by
            intro he
            apply hj
            rw [he]
            exact (hit x hx).choose_spec
          exact (ite_eq_right ne).symm
        · rfl
    simp only [term]
    by_cases hx : x ∈ G.edges <;> simp [table, assigned, hx]
  · intro u hu
    obtain ⟨j, hj⟩ := e.surjective ⟨u, hu⟩
    have he : v j = u := congrArg Subtype.val hj
    exact ⟨j, congrArg G.part he, by dsimp; rw [he]⟩

/-- Zero extension of the restriction to a box of original positions. -/
def box (G : Support I V) (S : I → Finset V) : Support I V where
  part := G.part
  edges := G.edges.filter fun x => ∀ i, x i ∈ S i
  placed x hx := G.placed x (Finset.mem_filter.mp hx).1

theorem Critical.required {v : V} (h : G.Critical k v) (S : I → Finset V)
    (rank : HasRank ((G.box S).table F) k) : v ∈ S (G.part v) := by
  obtain ⟨C, size, cover, hv, _⟩ := h
  by_contra missing
  have small : (G.box S).Covers (C.erase v) := by
    intro x hx
    obtain ⟨edge, inside⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, hi⟩ := cover x edge
    refine ⟨i, Finset.mem_erase.mpr ⟨?_, hi⟩⟩
    intro he
    apply missing
    rw [← he, G.placed x edge i]
    exact inside i
  obtain ⟨D, _⟩ := small.decompose F rfl
  exact (Finset.card_erase_lt_of_mem hv).not_ge (size.le.trans (rank.2 _ ⟨D⟩))

/-- All critical vertices in a part force independent point masses into the
same space, even if each requires a different minimum decomposition. -/
theorem critical_dimension [Fintype V] {A : Type} [Fintype A] (a : A → V)
    (inj : Function.Injective a) (s : I) (part : ∀ t, G.part (a t) = s)
    (crit : ∀ t, G.Critical k (a t)) :
    Fintype.card A ≤ Module.finrank F (common (G.table F) k s) := by
  let W := common (G.table F) k s
  let f (t : A) (u : V) : F := if u = a t then 1 else 0
  have mem (t : A) : f t ∈ W := by
    obtain ⟨C, size, cover, hv, _⟩ := crit t
    obtain ⟨D, hD⟩ := cover.decompose F size
    obtain ⟨j, hj, he⟩ := hD (a t) hv
    exact Submodule.subset_span ⟨D, j, hj.trans (part t), he⟩
  let b (t : A) : W := ⟨f t, mem t⟩
  have li : LinearIndependent F b := by
    apply linearIndependent_iff'.mpr
    intro S g h t ht
    have ev := congrArg (fun z : W => (z : V → F) (a t)) h
    simp [Finset.sum_apply, b, f, inj.eq_iff, ht] at ev
    exact ev
  exact li.fintype_card_le_finrank

theorem sharp_of_critical [Finite I] [Fintype V] {A : Type} [Fintype A] [Nonempty A]
    (ord : G.Ordered) (lower : ∀ C, G.Covers C → k ≤ C.card)
    (a : A → V) (inj : Function.Injective a) (s : I) (part : ∀ t, G.part (a t) = s)
    (crit : ∀ t, G.Critical k (a t)) :
    HasRank (G.table F) k ∧
    Fintype.card A ≤ Module.finrank F (common (G.table F) k s) ∧
    ∀ S : I → Finset V, HasRank ((G.box S).table F) k → Fintype.card A ≤ (S s).card := by
  obtain ⟨t⟩ := ‹Nonempty A›
  obtain ⟨C, size, cover, _⟩ := crit t
  obtain ⟨D, _⟩ := cover.decompose F size
  refine ⟨⟨⟨D⟩, ?_⟩, critical_dimension F a inj s part crit, ?_⟩
  · rintro l ⟨D'⟩
    obtain ⟨B, price, hit⟩ := ord.exists_cover D'
    exact (lower B hit).trans price
  · intro S rank
    have sub : Set.MapsTo a (↑(Finset.univ : Finset A)) ↑(S s) := by
      intro u _
      rw [← part u]
      exact (crit u).required F S rank
    simpa using Finset.card_le_card_of_injOn a sub inj.injOn

#print axioms Covers.decompose
#print axioms Critical.required
#print axioms critical_dimension
#print axioms sharp_of_critical

end SliceCore.Support
