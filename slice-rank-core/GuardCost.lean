module

public import Support
public import GuardEdges
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
namespace SliceCore.Guard
open Finset

variable {r n p : ℕ}

/-- A matching contributes one vertex per index; selected vertices from a
third, disjoint row count in addition. -/
private lemma count_rows {α : Type} [DecidableEq α] (D : Finset α) (s : Finset (Fin n))
    (a b c : Fin n → α) (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (hab : ∀ j l, a j ≠ b l)
    (hac : ∀ j l, a j ≠ c l) (hbc : ∀ j l, b j ≠ c l)
    (hm : ∀ j, a j ∈ D ∨ b j ∈ D) (hs : ∀ j ∈ s, c j ∈ D) :
    n + s.card ≤ D.card := by
  let f := fun j => if a j ∈ D then a j else b j
  have hinj : Function.Injective f := by
    intro j l h
    unfold f at h
    split at h <;> split at h
    · exact ha h
    · exact (hab _ _ h).elim
    · exact (hab _ _ h.symm).elim
    · exact hb h
  have hd : Disjoint (univ.image f) (s.image c) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    obtain ⟨l, _, h⟩ := mem_image.mp hy
    unfold f at h
    split at h
    · exact hac _ _ h.symm
    · exact hbc _ _ h.symm
  have hsub : univ.image f ∪ s.image c ⊆ D := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      unfold f
      split
      · assumption
      · exact (hm j).resolve_left (by assumption)
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact hs j hj
  simpa [card_union_of_disjoint hd, card_image_of_injective _ hinj,
    card_image_of_injective _ hc] using card_le_card hsub

def owner : V r n p → Option (Fin r)
  | .inl (.x i _) | .inl (.a i _) | .inl (.b i _) => some i
  | _ => none

def block (D : Finset (V r n p)) (i : Fin r) := D.filter (fun v => owner v = some i)

variable {D : Finset (V r n p)}

@[simp] lemma mem_block {v : V r n p} {i : Fin r} :
    v ∈ block D i ↔ v ∈ D ∧ owner v = some i := mem_filter

lemma Costs.full (h : Costs D) (i : Fin r) (hx : ∀ j, Sum.inl (.x i j) ∈ D) :
    2 * n ≤ (block D i).card := by
  rw [two_mul]
  have hh := count_rows (block D i) univ
    (fun j => .inl (.a i j)) (fun j => .inl (.b i j)) (fun j => .inl (.x i j))
    (by intro j l; simp) (by intro j l; simp) (by intro j l; simp)
    (by simp) (by simp) (by simp)
    (fun j => by simpa [owner] using h.pair (.ab i j))
    (fun j _ => by simp [owner, hx])
  simpa using hh

/-- With two different holes every B is forced, including the two
positions of the holes themselves. The X–A matching is disjoint from B. -/
lemma Costs.two_holes (h : Costs D) (i : Fin r) {j k : Fin n} (ne : j ≠ k)
    (hj : Sum.inl (.x i j) ∉ D) (hk : Sum.inl (.x i k) ∉ D) :
    2*n ≤ (block D i).card := by
  rw [two_mul]
  have hh := count_rows (block D i) univ
    (fun l => .inl (.x i l)) (fun l => .inl (.a i l)) (fun l => .inl (.b i l))
    (by intro s t; simp) (by intro s t; simp) (by intro s t; simp)
    (by simp) (by simp) (by simp)
    (fun l => by simpa [owner] using h.pair (.xa i l))
    (fun l _ => by
      by_cases e : j = l
      · subst l
        simpa [owner] using (h.pair (.xb i k j ne.symm)).resolve_left hk
      simpa [owner] using (h.pair (.xb i j l e)).resolve_left hj)
  simpa using hh

#check Costs.two_holes
#print axioms Costs.two_holes

lemma Costs.baseline (h : Costs D) (i : Fin r) : 2*n-1 ≤ (block D i).card := by
  by_cases hx : ∀ j, Sum.inl (.x i j) ∈ D
  · exact (Nat.sub_le _ _).trans (h.full i hx)
  obtain ⟨j, hj⟩ := not_forall.mp hx
  have hh := count_rows (block D i) (univ.erase j)
    (fun l => .inl (.x i l)) (fun l => .inl (.a i l)) (fun l => .inl (.b i l))
    (by intro s t; simp) (by intro s t; simp) (by intro s t; simp)
    (by simp) (by simp) (by simp)
    (fun l => by simpa [owner] using h.pair (.xa i l))
    (fun l hl => by
      have hb := (h.pair (.xb i j l (mem_erase.mp hl).1.symm)).resolve_left hj
      simpa [owner] using hb)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hh
  omega

def pads (r n p : ℕ) : Finset (V r n p) := univ.image (fun j => .inl (.pad j))

@[simp] lemma card_pads : (pads r n p).card = p := by
  unfold pads
  rw [card_image_of_injective _ (by intro i j; simp)]
  simp

private lemma block_sum (D : Finset (V r n p)) :
    ((univ.biUnion (block D)) ∪ pads r n p).card = (∑ i, (block D i).card) + p := by
  have hd : Disjoint (univ.biUnion (block D)) (pads r n p) := by
    rw [disjoint_left]
    intro v hv hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    simp [owner] at hi
  rw [card_union_of_disjoint hd, card_pads, card_biUnion]
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro v hv hw
  exact hij (Option.some.inj ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2))

/-- At baseline cost every gadget has an omitted X; their tuple forces W. -/
lemma Costs.lower (h : Costs D) (hn : 1 ≤ n) : r * (2*n-1) + 1 + p ≤ D.card := by
  let U := (univ.biUnion (block D)) ∪ pads r n p
  have hsub : U ⊆ D := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hi).1
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hv
      exact h.pad j
  have hc : U.card = (∑ i, (block D i).card) + p := block_sum D
  have hcst : ∑ _i : Fin r, (2*n-1) = r * (2*n-1) := by simp
  by_cases hm : ∀ i, ∃ j, Sum.inl (.x i j) ∉ D
  · choose e he using hm
    have hw := (h.prim e).resolve_left (by rintro ⟨i, hi⟩; exact he i hi)
    have hnew : W e ∉ U := by simp [U, owner, W, pads]
    have hh := card_le_card (insert_subset hw hsub)
    rw [card_insert_of_notMem hnew, hc] at hh
    have hbase := sum_le_sum (s := univ) (fun i _ => h.baseline i)
    rw [hcst] at hbase
    omega
  · obtain ⟨i, hi⟩ := not_forall.mp hm
    have hx : ∀ j, Sum.inl (.x i j) ∈ D := by simpa using hi
    have hlt := sum_lt_sum (s := univ) (fun j _ => h.baseline j)
      ⟨i, mem_univ _, lt_of_lt_of_le (by omega) (h.full i hx)⟩
    rw [hcst] at hlt
    have hh := card_le_card hsub
    omega

lemma lower {hr : 2 ≤ r} (hn : 1 ≤ n) {C : Finset (V r n p)} (h : (graph hr).Covers C) :
    r * (2*n-1) + 1 + p ≤ C.card :=
  ((costs_of_cover h).lower hn).trans card_image_le

end SliceCore.Guard
