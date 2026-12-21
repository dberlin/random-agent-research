import Mathlib
import Words
import Rectangle

/-!
# The restricted word (Section 3)

The skeleton of the restricted input word: a list of cells, each of which is a constant, a
copy of a row bit, or one of the two kinds of buffer bits.
-/

namespace DepthThree

/-- A cell of the skeleton: what a position of the restricted word reads. -/
inductive Cell (G : Type) (k q : ℕ) : Type
  | const (g : G)
  | row (i : Fin k) (u : G) (τ : ℕ)
  | sbit (i : Fin k) (j : Fin q) (u : G)
  | tbit (i : Fin k) (j : Fin q) (u : G)

/-- Which of the three arguments a position depends on. -/
inductive Kind : Type
  | X | S | T
  deriving DecidableEq

namespace Cell

variable {G : Type} {k q : ℕ}

/-- The letter at a cell, given the offset `r`, the row label `x` and the buffers `s`, `t`. -/
def eval [One G] (r : ℕ) (x : Fin k → Bool) (s t : Fin k → Fin q → Bool) : Cell G k q → G
  | const g => g
  | row i u τ => if τ = r then (if x i = true then u else 1) else 1
  | sbit i j u => if s i j = true then u else 1
  | tbit i j u => if t i j = true then u else 1

/-- The slot index of a row cell. -/
def rowIdx : Cell G k q → Option ℕ
  | row _ _ τ => some τ
  | _ => none

/-- The kind of a cell at offset `r`. -/
def kind (r : ℕ) : Cell G k q → Kind
  | row _ _ τ => if τ = r then Kind.X else Kind.S
  | tbit _ _ _ => Kind.T
  | _ => Kind.S

theorem kind_eq_X_iff (r : ℕ) (c : Cell G k q) : c.kind r = Kind.X ↔ c.rowIdx = some r := by
  cases c with
  | row i u τ => by_cases h : τ = r <;> simp [kind, rowIdx, h]
  | const g => simp [kind, rowIdx]
  | sbit i j u => simp [kind, rowIdx]
  | tbit i j u => simp [kind, rowIdx]

theorem eval_of_X [One G] {r : ℕ} {c : Cell G k q} (h : c.kind r = Kind.X)
    (x : Fin k → Bool) (s t s' t' : Fin k → Fin q → Bool) :
    eval r x s t c = eval r x s' t' c := by
  cases c with
  | row i u τ => rfl
  | const g => rfl
  | sbit i j u => simp [kind] at h
  | tbit i j u => simp [kind] at h

theorem eval_of_S [One G] {r : ℕ} {c : Cell G k q} (h : c.kind r = Kind.S)
    (x x' : Fin k → Bool) (s t t' : Fin k → Fin q → Bool) :
    eval r x s t c = eval r x' s t' c := by
  cases c with
  | row i u τ =>
    by_cases hτ : τ = r
    · simp [kind, hτ] at h
    · simp [eval, hτ]
  | const g => rfl
  | sbit i j u => rfl
  | tbit i j u => simp [kind] at h

theorem eval_of_T [One G] {r : ℕ} {c : Cell G k q} (h : c.kind r = Kind.T)
    (x x' : Fin k → Bool) (s s' t : Fin k → Fin q → Bool) :
    eval r x s t c = eval r x' s' t c := by
  cases c with
  | row i u τ =>
    by_cases hτ : τ = r
    · simp [kind, hτ] at h
    · simp [kind, hτ] at h
  | const g => simp [kind] at h
  | sbit i j u => simp [kind] at h
  | tbit i j u => rfl

end Cell

/-- A read of the conjunction word together with the split of its label into two
involutions, each a commutator. -/
structure Read (G : Type) (k : ℕ) where
  i : Fin k
  v : G
  w : G
  av : G
  bv : G
  aw : G
  bw : G

/-- The algebraic properties of a read record. -/
def Read.Good {G : Type} [Group G] {k : ℕ} (rd : Read G k) : Prop :=
  rd.v * rd.v = 1 ∧ rd.w * rd.w = 1 ∧ rd.av * rd.bv * rd.av⁻¹ * rd.bv⁻¹ = rd.v ∧
    rd.aw * rd.bw * rd.aw⁻¹ * rd.bw⁻¹ = rd.w

theorem exists_reads {G : Type} [Group G] {C : Set G} (hC : GoodClass G C) {k : ℕ}
    (word : List (G × Fin k)) (hw : ∀ p ∈ word, p.1 ∈ C) :
    ∃ reads : List (Read G k), reads.length = word.length ∧ (∀ rd ∈ reads, rd.Good) ∧
      ∀ z : Fin k → Bool,
        (reads.map (fun rd => if z rd.i = true then rd.v * rd.w else 1)).prod =
          (word.map (fun p => if z p.2 = true then p.1 else 1)).prod := by
  induction word with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons p word ih =>
    obtain ⟨reads, hlen, hgood, hprod⟩ := ih (fun p' hp' => hw p' (List.mem_cons_of_mem _ hp'))
    obtain ⟨v, w, av, bv, aw, bw, huv, hv, hw', hcv, hcw⟩ := hC.split p.1 (hw p List.mem_cons_self)
    refine ⟨⟨p.2, v, w, av, bv, aw, bw⟩ :: reads, by simp [hlen], ?_, ?_⟩
    · intro rd hrd
      rcases List.mem_cons.1 hrd with rfl | hrd
      · exact ⟨hv, hw', hcv, hcw⟩
      · exact hgood rd hrd
    · intro z
      simp only [List.map_cons, List.prod_cons, hprod z, huv]

section Skeleton

variable {G : Type} {k q : ℕ}

/-- One half of a block: the involution `v`, the row slot, and the column slot. -/
def half [Inv G] (ρ : ℕ) (i : Fin k) (v a b : G) : List (Cell G k q) :=
  Cell.const v :: ((List.range ρ).map (fun τ => Cell.row i v τ) ++
    (List.finRange q).flatMap
      (fun j => [Cell.sbit i j a, Cell.tbit i j b, Cell.sbit i j a⁻¹, Cell.tbit i j b⁻¹]))

/-- The block of a read. -/
def block [Inv G] (ρ : ℕ) (rd : Read G k) : List (Cell G k q) :=
  half ρ rd.i rd.v rd.av rd.bv ++ half ρ rd.i rd.w rd.aw rd.bw

/-- The skeleton of the restricted word. -/
def skel [Inv G] [One G] (ρ : ℕ) (g : G) (reads : List (Read G k)) (pad : ℕ) :
    List (Cell G k q) :=
  Cell.const g :: (reads.flatMap (block ρ) ++ List.replicate pad (Cell.const 1))

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, hf, Nat.succ_mul, Nat.add_comm]

theorem prod_flatMap' {α M : Type} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map (fun a => (f a).prod)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem length_half [Inv G] (ρ : ℕ) (i : Fin k) (v a b : G) :
    (half ρ i v a b : List (Cell G k q)).length = 1 + ρ + 4 * q := by
  unfold half
  rw [List.length_cons, List.length_append, List.length_map, List.length_range,
    length_flatMap_const _ _ 4 (fun _ => rfl), List.length_finRange]
  omega

theorem length_block [Inv G] (ρ : ℕ) (rd : Read G k) :
    (block ρ rd : List (Cell G k q)).length = 2 + 2 * ρ + 8 * q := by
  unfold block
  rw [List.length_append, length_half, length_half]
  omega

theorem length_skel [Inv G] [One G] (ρ : ℕ) (g : G) (reads : List (Read G k)) (pad : ℕ) :
    (skel ρ g reads pad : List (Cell G k q)).length =
      1 + reads.length * (2 + 2 * ρ + 8 * q) + pad := by
  unfold skel
  rw [List.length_cons, List.length_append,
    length_flatMap_const _ _ _ (fun rd => length_block ρ rd), List.length_replicate]
  omega

variable [Group G]

theorem prod_row_slot (ρ r : ℕ) (x : Fin k → Bool) (s t : Fin k → Fin q → Bool) (i : Fin k)
    (v : G) :
    (((List.range ρ).map (fun τ => (Cell.row i v τ : Cell G k q))).map
      (Cell.eval r x s t)).prod = if r < ρ then (if x i = true then v else 1) else 1 := by
  induction ρ with
  | zero => simp
  | succ ρ ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ih]
    by_cases h1 : r < ρ
    · have h2 : ρ ≠ r := by omega
      have h3 : r < ρ + 1 := by omega
      simp [Cell.eval, h1, h2, h3]
    · by_cases h2 : ρ = r
      · simp [Cell.eval, h2]
      · have h3 : ¬ r < ρ + 1 := by omega
        simp [Cell.eval, h1, h2, h3]

theorem prod_map_ite_sq {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (v : G)
    (hv : v * v = 1) :
    (l.map (fun j => if p j then v else 1)).prod =
      if Odd (l.filter (fun j => decide (p j))).length then v else 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases ha : p a
    · by_cases ho : Odd (l.filter (fun j => decide (p j))).length
      · have : ¬ Odd ((l.filter (fun j => decide (p j))).length + 1) := by
          rw [Nat.odd_add_one]; exact not_not.2 ho
        simp [ha, ho, this, hv]
      · have : Odd ((l.filter (fun j => decide (p j))).length + 1) := by
          rw [Nat.odd_add_one]; exact ho
        simp [ha, ho, this]
    · simp [ha]

theorem card_filter_univ_fin (p : Fin q → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ((List.finRange q).filter (fun j => decide (p j))).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange q).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  simp

theorem prod_col_slot (r : ℕ) (x : Fin k → Bool) (s t : Fin k → Fin q → Bool) (i : Fin k)
    (v a b : G) (hv : v * v = 1) (hab : a * b * a⁻¹ * b⁻¹ = v) :
    (((List.finRange q).flatMap (fun j =>
      [(Cell.sbit i j a : Cell G k q), Cell.tbit i j b, Cell.sbit i j a⁻¹,
        Cell.tbit i j b⁻¹])).map (Cell.eval r x s t)).prod =
      if label s t i = true then v else 1 := by
  have h1 : ((List.finRange q).flatMap (fun j =>
      [(Cell.sbit i j a : Cell G k q), Cell.tbit i j b, Cell.sbit i j a⁻¹,
        Cell.tbit i j b⁻¹])).map (Cell.eval r x s t) =
      (List.finRange q).flatMap (fun j =>
        [(if s i j = true then a else 1), (if t i j = true then b else 1),
          (if s i j = true then a⁻¹ else 1), (if t i j = true then b⁻¹ else 1)]) := by
    rw [List.map_flatMap]
    rfl
  rw [h1, prod_flatMap']
  have h2 : (List.finRange q).map (fun j => ([(if s i j = true then a else 1),
      (if t i j = true then b else 1), (if s i j = true then a⁻¹ else 1),
      (if t i j = true then b⁻¹ else 1)] : List G).prod) =
      (List.finRange q).map (fun j => if (s i j = true ∧ t i j = true) then v else 1) := by
    refine List.map_congr_left (fun j _ => ?_)
    by_cases hs : s i j = true <;> by_cases ht : t i j = true
    · simp [hs, ht, ← hab, mul_assoc]
    · simp [hs, ht]
    · simp [hs, ht]
    · simp [hs, ht]
  rw [h2, prod_map_ite_sq _ _ v hv, ← card_filter_univ_fin]
  simp [label]

theorem prod_half (ρ r : ℕ) (hr : r < ρ) (x : Fin k → Bool) (s t : Fin k → Fin q → Bool)
    (i : Fin k) (v a b : G) (hv : v * v = 1) (hab : a * b * a⁻¹ * b⁻¹ = v) :
    ((half ρ i v a b : List (Cell G k q)).map (Cell.eval r x s t)).prod =
      v * (if x i = true then v else 1) * (if label s t i = true then v else 1) := by
  unfold half
  rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append, prod_row_slot,
    prod_col_slot r x s t i v a b hv hab, ite_eq_left hr, mul_assoc]
  rfl

theorem prod_block (ρ r : ℕ) (hr : r < ρ) (x : Fin k → Bool) (s t : Fin k → Fin q → Bool)
    (rd : Read G k) (hrd : rd.Good) :
    ((block ρ rd : List (Cell G k q)).map (Cell.eval r x s t)).prod =
      if decide (x rd.i = label s t rd.i) = true then rd.v * rd.w else 1 := by
  obtain ⟨hv, hw, hcv, hcw⟩ := hrd
  unfold block
  rw [List.map_append, List.prod_append, prod_half ρ r hr x s t _ _ _ _ hv hcv,
    prod_half ρ r hr x s t _ _ _ _ hw hcw]
  cases hx : x rd.i <;> cases hl : label s t rd.i
  · simp
  · simp [hv, hw]
  · simp [hv, hw]
  · simp [hv, hw]

theorem prod_blocks (ρ r : ℕ) (hr : r < ρ) (x : Fin k → Bool) (s t : Fin k → Fin q → Bool)
    (reads : List (Read G k)) (hgood : ∀ rd ∈ reads, rd.Good) :
    ((reads.flatMap (block ρ) : List (Cell G k q)).map (Cell.eval r x s t)).prod =
      (reads.map (fun rd =>
        if decide (x rd.i = label s t rd.i) = true then rd.v * rd.w else 1)).prod := by
  induction reads with
  | nil => simp
  | cons rd reads ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append,
      prod_block ρ r hr x s t rd (hgood rd List.mem_cons_self),
      ih (fun rd' h => hgood rd' (List.mem_cons_of_mem _ h)), List.map_cons, List.prod_cons]

theorem prod_skel (ρ r : ℕ) (hr : r < ρ) (x : Fin k → Bool) (s t : Fin k → Fin q → Bool)
    (g : G) (reads : List (Read G k)) (hgood : ∀ rd ∈ reads, rd.Good) (pad : ℕ) :
    ((skel ρ g reads pad : List (Cell G k q)).map (Cell.eval r x s t)).prod =
      g * (reads.map (fun rd =>
        if decide (x rd.i = label s t rd.i) = true then rd.v * rd.w else 1)).prod := by
  unfold skel
  rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append,
    prod_blocks ρ r hr x s t reads hgood]
  simp [Cell.eval]

end Skeleton

theorem ofFn_getElem_map {α β : Type} (F : α → β) (l : List α) {n : ℕ} (hl : l.length = n) :
    List.ofFn (fun p : Fin n => F (l[p.1]'(by omega))) = l.map F := by
  subst hl
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

end DepthThree
