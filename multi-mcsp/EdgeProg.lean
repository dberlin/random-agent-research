module

public import AuxProg
public import GraphProg
public import OrderedProg

@[expose] public section
namespace Multi.Exec
noncomputable section
open scoped Classical
open Finset

variable {X : Type} {Γ : X → Env} {m j : X → ℕ} {s a : ℕ}

private def ends {n : ℕ} (k : Fin (n*n)) : Fin n × Fin n := finProdFinEquiv.symm k

private def pair {n : ℕ} (k : Fin (n*n)) : Finset (Fin n) := {(ends k).1, (ends k).2}

private theorem canonical {n : ℕ} {e : Finset (Fin n)} (he : e.card = 2) :
    ∃ k : Fin (n*n), (ends k).1 < (ends k).2 ∧ pair k = e := by
  obtain ⟨i, j, h, rfl⟩ := Finset.card_eq_two.mp he
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨finProdFinEquiv (i,j), by simp [ends, h], by simp [pair, ends]⟩
  · exact ⟨finProdFinEquiv (j,i), by simp [ends, h], by simp [pair, ends, pair_comm]⟩

private theorem pair_inj {n : ℕ} {k l : Fin (n*n)}
    (hk : (ends k).1 < (ends k).2) (hl : (ends l).1 < (ends l).2)
    (h : pair k = pair l) : k = l := by
  have h₁ : (ends k).1 ∈ pair l := h ▸ (by simp [pair] : (ends k).1 ∈ pair k)
  have h₂ : (ends k).2 ∈ pair l := h ▸ (by simp [pair] : (ends k).2 ∈ pair k)
  simp only [pair, mem_insert, mem_singleton] at h₁ h₂
  apply finProdFinEquiv.symm.injective
  change ends k = ends l
  exact Prod.ext (by grind) (by grind)

private theorem liftReads {w : ∀ x, SignedRepair.Word (m x)} (h : Reads Γ w) (u : X → ℕ) :
    Reads (ext Γ u) (fun y => w y.1) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p+1, fun y i => hp y.1 i⟩

private theorem graphCount (M : SignedRepair.Machine s a) (d : ℕ)
    (w : ∀ x, SignedRepair.Word (m x)) (hm : N Γ m) (hw : Reads Γ w)
    (E : ∀ x, Finset (Finset (Fin (order s a d (m x)))))
    (sub : ∀ x, E x ⊆ graphOf M d (w x))
    (test : let n := fun x => order s a d (m x)
            let u := fun x => n x * n x
            P (ext Γ u) (fun y => pair y.2 ∈ graphOf M d (w y.1)) →
            P (ext Γ u) (fun y => pair y.2 ∈ E y.1)) : N Γ (fun x => (E x).card) := by
  let n := fun x => order s a d (m x)
  let u := fun x => n x * n x
  have hn := orderN hm s a d
  have hi := (N.idx Γ u).div (hn.up u)
  have hl := (N.idx Γ u).mod (hn.up u)
  have hc := conflictBit (Γ := ext Γ u) M d (fun y => w y.1) (hm.up u) (liftReads hw u)
    (fun y => (ends y.2).1) (fun y => (ends y.2).2) hi hl
  have he := test hc
  refine ((hn.mul hn).count (fun x k => (ends k).1 < (ends k).2 ∧ pair k ∈ E x)
    ((hi.lt hl).and he)).congr fun x => ?_
  refine card_bij (fun k _ => pair k) ?_ ?_ ?_
  · simp only [mem_filter, mem_univ, true_and]
    exact fun _ h => h.2
  · simp only [mem_filter, mem_univ, true_and]
    exact fun _ h _ h' => pair_inj h.1 h'.1
  intro e he
  obtain ⟨k,hk,rfl⟩ := canonical (conflicts_graph _ e (sub x he))
  exact ⟨k, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hk,he⟩, rfl⟩

theorem sizeEdges (M : SignedRepair.Machine s a) (d : ℕ)
    (w : ∀ x, SignedRepair.Word (m x)) (hm : N Γ m) (hw : Reads Γ w) :
    N Γ (fun x => (graphOf M d (w x)).card) :=
  graphCount M d w hm hw _ (fun _ => Subset.rfl) id

private theorem memPair {n : X → ℕ} (i l : ∀ x, Fin (n x))
    (hi : N Γ (fun x => (i x).val)) (hl : N Γ (fun x => (l x).val)) :
    P (ext Γ n) (fun y => y.2 ∈ ({i y.1,l y.1} : Finset _)) := by
  have hk := N.idx Γ n
  exact ((hk.eq (hi.up n)).or (hk.eq (hl.up n))).congr fun _ => by simp [Fin.val_inj]

private theorem edgeRank (M : SignedRepair.Machine s a) (d : ℕ)
    (w : ∀ x, SignedRepair.Word (m x)) (hm : N Γ m) (hw : Reads Γ w)
    (i l : ∀ x, Fin (order s a d (m x)))
    (hi : N Γ (fun x => (i x).val)) (hl : N Γ (fun x => (l x).val)) :
    N Γ (fun x => ((graphOf M d (w x)).filter (fun b => before Fin.val b {i x,l x})).card) := by
  refine graphCount M d w hm hw _ (fun _ => filter_subset ..) ?_
  intro _ _ hc
  let n := fun x => order s a d (m x)
  let u := fun x => n x * n x
  have hn := orderN hm s a d
  have ha := memPair (Γ := ext Γ u) (n := fun y => n y.1)
    (fun y => (ends y.2).1) (fun y => (ends y.2).2)
    ((N.idx Γ u).div (hn.up u)) ((N.idx Γ u).mod (hn.up u))
  have hb := memPair (Γ := ext Γ u) (fun y => i y.1) (fun y => l y.1) (hi.up u) (hl.up u)
  have h := beforeP (hn.up u) (fun y => Equiv.refl (Fin (n y.1)))
    (fun y => pair y.2) (fun y => {i y.1,l y.1}) ha hb
  exact (hc.and h).congr fun y =>
    (mem_filter (p := fun b => before Fin.val b {i y.1,l y.1})
      (s := graphOf M d (w y.1)) (a := pair y.2)).symm

private theorem pairBit {n : ℕ} (k : Fin (n*n)) (g : Bool) (r : Mask n) :
    printBits (edge (code n) (pair k)) (g,r) = true ↔
      g = true ∧ code n (ends k).1 ⊆ r ∧ code n (ends k).2 ⊆ r := by
  simp [printBits, edge, both, guard, mono, pair, biUnion_insert, union_subset_iff]

private theorem edgeAt_iff {n : ℕ} {E : Finset (Finset (Fin n))} (hE : Graph E)
    (j : ℕ) (g : Bool) (r : Mask n) :
    (∃ k : Fin (n*n), (ends k).1 < (ends k).2 ∧
      (ordered Fin.val E)[j]? = some (pair k) ∧
      printBits (edge (code n) (pair k)) (g,r) = true) ↔
    ∃ u, ((ordered Fin.val E).map (fun e => printBits (edge (code n) e)))[j]? = some u ∧
      u (g,r) = true := by
  simp only [List.getElem?_map]
  constructor
  · rintro ⟨k,_,hk,hbit⟩
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨_,hk,rfl⟩, hbit⟩
  · rintro ⟨b,hb,hbit⟩
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hb
    have hmem := ((ordered_at Fin.val Fin.val_injective _ _ _).mp he).1
    obtain ⟨k,hk,rfl⟩ := canonical (hE e hmem)
    exact ⟨k,hk,he,hbit⟩

theorem edgeAt (M : SignedRepair.Machine s a) (d : ℕ)
    (w : ∀ x, SignedRepair.Word (m x)) (hm : N Γ m) (hw : Reads Γ w) (hj : N Γ j)
    (r : ∀ x, Finset (CodeBit (order s a d (m x))))
    (hr : N Γ (fun x => (maskEquiv (coord (order s a d (m x))) (r x)).val))
    (g : X → Bool) (hg : P Γ (fun x => g x = true)) :
    P Γ (fun x => ∃ u, ((ordered Fin.val (graphOf M d (w x))).map
      (fun e => printBits (edge (code (order s a d (m x))) e)))[j x]? = some u ∧
      u (g x,r x) = true) := by
  let n := fun x => order s a d (m x)
  let u := fun x => n x * n x
  let i := fun y : Σ x, Fin (u x) => (ends y.2).1
  let l := fun y : Σ x, Fin (u x) => (ends y.2).2
  have hn := orderN hm s a d
  have h2 (y : Σ x, Fin (u x)) : 2 ≤ n y.1 :=
    (order_bounds s a d _).1.trans (order_bounds s a d _).2
  have hi := (N.idx Γ u).div (hn.up u)
  have hl := (N.idx Γ u).mod (hn.up u)
  have hc := conflictBit (Γ := ext Γ u) M d (fun y => w y.1) (hm.up u) (liftReads hw u) i l hi hl
  have rank := edgeRank (Γ := ext Γ u) M d (fun y => w y.1) (hm.up u) (liftReads hw u) i l hi hl
  have left := labelSubset (hn.up u) h2 i (fun y => r y.1) hi (hr.up u)
  have right := labelSubset (hn.up u) h2 l (fun y => r y.1) hl (hr.up u)
  refine ((hn.mul hn).ex (fun x k => (ends k).1 < (ends k).2 ∧
    (ordered Fin.val (graphOf M d (w x)))[j x]? = some (pair k) ∧
    printBits (edge (code (n x)) (pair k)) (g x,r x) = true) ?_).congr ?_
  · refine ((hi.lt hl).and ((hc.and (rank.eq (hj.up u))).and
      ((hg.up u).and (left.and right)))).congr fun y => ?_
    exact and_congr Iff.rfl (and_congr
      (ordered_at Fin.val Fin.val_injective (graphOf M d (w y.1)) (j y.1) (pair y.2)).symm
      (pairBit y.2 (g y.1) (r y.1)).symm)
  · exact fun x => edgeAt_iff (E := graphOf M d (w x)) (conflicts_graph _) (j x) (g x) (r x)

end
end Multi.Exec
