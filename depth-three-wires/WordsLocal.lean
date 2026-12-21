import Mathlib
import Words
import Layout
import Cylinder
import Kinds

/-!
# The restricted word for local input wires

The skeleton of `Layout.lean` with `h` buffer parties in place of the two sides.  A column slot
holds, for every place `j`, a word that evaluates to an involution `v` when all `h` parties have
a one at that place and to the identity otherwise; it is built from two conjunction words, since
every involution used is a product of two labels.
-/

namespace DepthThree

/-- Every label is a product of two involutions, each of which is a product of two labels. -/
def SplitTwo (G : Type) [Group G] (C : Set G) : Prop :=
  ∀ u ∈ C, ∃ v w c₁ c₂ c₃ c₄ : G, u = v * w ∧ v * v = 1 ∧ w * w = 1 ∧
    c₁ ∈ C ∧ c₂ ∈ C ∧ c₃ ∈ C ∧ c₄ ∈ C ∧ c₁ * c₂ = v ∧ c₃ * c₄ = w

/-! ### The five-cycles of `A₅` -/

namespace A5Local

open Equiv Equiv.Perm A5Data

def p1 : Perm (Fin 5) := mk5 ![2, 3, 1, 4, 0] ![4, 2, 0, 1, 3] (by decide) (by decide)
def p2 : Perm (Fin 5) := mk5 ![2, 4, 1, 0, 3] ![3, 2, 0, 4, 1] (by decide) (by decide)
def p3 : Perm (Fin 5) := mk5 ![1, 3, 4, 2, 0] ![4, 0, 3, 1, 2] (by decide) (by decide)
def p4 : Perm (Fin 5) := mk5 ![4, 3, 0, 2, 1] ![2, 4, 3, 1, 0] (by decide) (by decide)

theorem p12 : p1 * p2 = pv := by decide
theorem p34 : p3 * p4 = pw := by decide

theorem sign_p1 : sign p1 = 1 := by decide
theorem sign_p2 : sign p2 = 1 := by decide
theorem sign_p3 : sign p3 = 1 := by decide
theorem sign_p4 : sign p4 = 1 := by decide

theorem cycleType_p1 : p1.cycleType = {5} := cycleType_eq_five p1 (by decide) (by decide)
theorem cycleType_p2 : p2.cycleType = {5} := cycleType_eq_five p2 (by decide) (by decide)
theorem cycleType_p3 : p3.cycleType = {5} := cycleType_eq_five p3 (by decide) (by decide)
theorem cycleType_p4 : p4.cycleType = {5} := cycleType_eq_five p4 (by decide) (by decide)

def d1 := mkA p1 sign_p1
def d2 := mkA p2 sign_p2
def d3 := mkA p3 sign_p3
def d4 := mkA p4 sign_p4

theorem d12 : d1 * d2 = v0 := Subtype.ext p12
theorem d34 : d3 * d4 = w0 := Subtype.ext p34

end A5Local

open A5Data A5Local in
/-- In `A₅` every five-cycle is a product of two involutions, each a product of two
five-cycles. -/
theorem splitTwo_A5 :
    SplitTwo (alternatingGroup (Fin 5)) {g | (g : Equiv.Perm (Fin 5)).cycleType = {5}} := by
  intro u hu
  obtain ⟨φ, hφ, hct⟩ := exists_aut u hu
  refine ⟨φ v0, φ w0, φ d1, φ d2, φ d3, φ d4, ?_, ?_, ?_, (hct d1).trans cycleType_p1,
    (hct d2).trans cycleType_p2, (hct d3).trans cycleType_p3, (hct d4).trans cycleType_p4,
    ?_, ?_⟩
  · rw [← hφ, ← map_mul, split0]
  · rw [← map_mul, v0_sq, map_one]
  · rw [← map_mul, w0_sq, map_one]
  · rw [← map_mul, d12]
  · rw [← map_mul, d34]

/-! ### Party words -/

/-- A word on `h` parties of length `pell lv * 2 ^ lv` whose value is the label `c` when all
parties are true and the identity otherwise. -/
theorem exists_party_word {G : Type} [Group G] {C : Set G} (hC : GoodClass G C) (h lv : ℕ)
    (hh : 1 ≤ h) (hlv : h ≤ pell lv) (c : G) (hc : c ∈ C) :
    ∃ word : List (G × Fin h), word.length = pell lv * 2 ^ lv ∧
      ∀ y : Fin h → Bool, evalWord y word = if (∀ l, y l = true) then c else 1 := by
  obtain ⟨word, hlen, -, hev⟩ := exists_conj_word hC lv c hc
  let π : Fin (pell lv) → Fin h := fun t => ⟨min t.1 (h - 1), by omega⟩
  refine ⟨mapWord π word, by rw [length_mapWord, hlen], fun y => ?_⟩
  rw [evalWord_mapWord]
  have key : evalWord (fun t => y (π t)) word = if (∀ t, y (π t) = true) then c else 1 :=
    hev (fun t => y (π t))
  rw [key]
  by_cases hy : ∀ l, y l = true
  · rw [ite_eq_left hy, ite_eq_left (fun t => hy (π t))]
  · rw [ite_eq_right hy, ite_eq_right]
    intro H
    apply hy
    intro l
    have hl : l.1 < pell lv := lt_of_lt_of_le l.2 hlv
    have e : π ⟨l.1, hl⟩ = l := Fin.ext (by
      show min l.1 (h - 1) = l.1
      have := l.2
      omega)
    have := H ⟨l.1, hl⟩
    rwa [e] at this

/-- A word on `h` parties of length `2 * (pell lv * 2 ^ lv)` whose value is `v = c₁ c₂` when all
parties are true and the identity otherwise. -/
theorem exists_inv_word {G : Type} [Group G] {C : Set G} (hC : GoodClass G C) (h lv : ℕ)
    (hh : 1 ≤ h) (hlv : h ≤ pell lv) (c₁ c₂ v : G) (h1 : c₁ ∈ C) (h2 : c₂ ∈ C)
    (hv : c₁ * c₂ = v) :
    ∃ word : List (G × Fin h), word.length = 2 * (pell lv * 2 ^ lv) ∧
      ∀ y : Fin h → Bool, evalWord y word = if (∀ l, y l = true) then v else 1 := by
  obtain ⟨w1, hl1, he1⟩ := exists_party_word hC h lv hh hlv c₁ h1
  obtain ⟨w2, hl2, he2⟩ := exists_party_word hC h lv hh hlv c₂ h2
  refine ⟨w1 ++ w2, by rw [List.length_append, hl1, hl2]; ring, fun y => ?_⟩
  rw [evalWord_append, he1, he2]
  by_cases hy : ∀ l, y l = true
  · rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hy, hv]
  · rw [ite_eq_right hy, ite_eq_right hy, ite_eq_right hy, mul_one]

/-! ### Cells -/

/-- A cell of the skeleton with `h` buffer parties. -/
inductive LCell (G : Type) (h k q : ℕ) : Type
  | const (g : G)
  | row (i : Fin k) (u : G) (τ : ℕ)
  | bit (l : Fin h) (i : Fin k) (j : Fin q) (u : G)

/-- The letter at a cell, given the offset `r`, the row label `x` and the buffers `y`. -/
def LCell.eval {G : Type} {h k q : ℕ} [One G] (r : ℕ) (x : Fin k → Bool)
    (y : Fin h → Fin k → Fin q → Bool) : LCell G h k q → G
  | .const g => g
  | .row i u τ => if τ = r then (if x i = true then u else 1) else 1
  | .bit l i j u => if y l i j = true then u else 1

/-- The kind of a cell. -/
def LCell.cls {G : Type} {h k q : ℕ} : LCell G h k q → PKind h k q
  | .const _ => PKind.const
  | .row _ _ τ => PKind.row τ
  | .bit l i j _ => PKind.bit l i j

/-! ### Reads -/

/-- A read of the conjunction word together with the split of its label into two involutions
and a party word for each. -/
structure LRead (G : Type) (h k : ℕ) where
  i : Fin k
  v : G
  w : G
  wv : List (G × Fin h)
  ww : List (G × Fin h)

/-- The properties of a read record; `Q` is the common length of the two party words. -/
def LRead.Good {G : Type} [Group G] {h k : ℕ} (Q : ℕ) (rd : LRead G h k) : Prop :=
  rd.v * rd.v = 1 ∧ rd.w * rd.w = 1 ∧ rd.wv.length = Q ∧ rd.ww.length = Q ∧
    (∀ y : Fin h → Bool, evalWord y rd.wv = if (∀ l, y l = true) then rd.v else 1) ∧
    (∀ y : Fin h → Bool, evalWord y rd.ww = if (∀ l, y l = true) then rd.w else 1)

theorem exists_lreads {G : Type} [Group G] {C : Set G} (hC : GoodClass G C) (hS : SplitTwo G C)
    (h lv : ℕ) (hh : 1 ≤ h) (hlv : h ≤ pell lv) {k : ℕ}
    (word : List (G × Fin k)) (hw : ∀ p ∈ word, p.1 ∈ C) :
    ∃ reads : List (LRead G h k), reads.length = word.length ∧
      (∀ rd ∈ reads, rd.Good (2 * (pell lv * 2 ^ lv))) ∧
      ∀ z : Fin k → Bool,
        (reads.map (fun rd => if z rd.i = true then rd.v * rd.w else 1)).prod =
          (word.map (fun p => if z p.2 = true then p.1 else 1)).prod := by
  induction word with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons p word ih =>
    obtain ⟨reads, hlen, hgood, hprod⟩ := ih (fun p' hp' => hw p' (List.mem_cons_of_mem _ hp'))
    obtain ⟨v, w, c₁, c₂, c₃, c₄, huv, hv, hw', h1, h2, h3, h4, h12, h34⟩ :=
      hS p.1 (hw p List.mem_cons_self)
    obtain ⟨wv, hlwv, hev⟩ := exists_inv_word hC h lv hh hlv c₁ c₂ v h1 h2 h12
    obtain ⟨ww, hlww, hew⟩ := exists_inv_word hC h lv hh hlv c₃ c₄ w h3 h4 h34
    refine ⟨⟨p.2, v, w, wv, ww⟩ :: reads, by simp [hlen], ?_, ?_⟩
    · intro rd hrd
      rcases List.mem_cons.1 hrd with rfl | hrd
      · exact ⟨hv, hw', hlwv, hlww, hev, hew⟩
      · exact hgood rd hrd
    · intro z
      simp only [List.map_cons, List.prod_cons, hprod z, huv]

/-! ### The skeleton -/

section LSkeleton

variable {G : Type} {h k q : ℕ}

/-- One half of a block: the involution `v`, the row slot, and the column slot. -/
def lhalf (ρ : ℕ) (i : Fin k) (v : G) (wv : List (G × Fin h)) : List (LCell G h k q) :=
  LCell.const v :: ((List.range ρ).map (fun τ => LCell.row i v τ) ++
    (List.finRange q).flatMap (fun j => wv.map (fun p => LCell.bit p.2 i j p.1)))

/-- The block of a read. -/
def lblock (ρ : ℕ) (rd : LRead G h k) : List (LCell G h k q) :=
  lhalf ρ rd.i rd.v rd.wv ++ lhalf ρ rd.i rd.w rd.ww

/-- The skeleton of the restricted word. -/
def lskel [One G] (ρ : ℕ) (g : G) (reads : List (LRead G h k)) (pad : ℕ) :
    List (LCell G h k q) :=
  LCell.const g :: (reads.flatMap (lblock ρ) ++ List.replicate pad (LCell.const 1))

theorem length_flatMap_mem {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hf a List.mem_cons_self,
      ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)), List.length_cons]
    ring

theorem length_lhalf (ρ : ℕ) (i : Fin k) (v : G) (wv : List (G × Fin h)) :
    (lhalf ρ i v wv : List (LCell G h k q)).length = 1 + ρ + q * wv.length := by
  unfold lhalf
  rw [List.length_cons, List.length_append, List.length_map, List.length_range,
    length_flatMap_const _ _ wv.length (fun _ => List.length_map _), List.length_finRange]
  omega

theorem length_lblock [Group G] (Q ρ : ℕ) (rd : LRead G h k) (hrd : rd.Good Q) :
    (lblock ρ rd : List (LCell G h k q)).length = 2 + 2 * ρ + 2 * (q * Q) := by
  obtain ⟨-, -, hlv, hlw, -, -⟩ := hrd
  unfold lblock
  rw [List.length_append, length_lhalf, length_lhalf, hlv, hlw]
  omega

theorem length_lskel [Group G] (Q ρ : ℕ) (g : G) (reads : List (LRead G h k))
    (hgood : ∀ rd ∈ reads, rd.Good Q) (pad : ℕ) :
    (lskel ρ g reads pad : List (LCell G h k q)).length =
      1 + reads.length * (2 + 2 * ρ + 2 * (q * Q)) + pad := by
  unfold lskel
  rw [List.length_cons, List.length_append,
    length_flatMap_mem _ _ _ (fun rd hrd => length_lblock Q ρ rd (hgood rd hrd)),
    List.length_replicate]
  omega

variable [Group G]

theorem lprod_row_slot (ρ r : ℕ) (x : Fin k → Bool) (y : Fin h → Fin k → Fin q → Bool)
    (i : Fin k) (v : G) :
    (((List.range ρ).map (fun τ => (LCell.row i v τ : LCell G h k q))).map
      (LCell.eval r x y)).prod = if r < ρ then (if x i = true then v else 1) else 1 := by
  induction ρ with
  | zero => simp
  | succ ρ ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ih]
    by_cases h1 : r < ρ
    · have h2 : ρ ≠ r := by omega
      have h3 : r < ρ + 1 := by omega
      simp [LCell.eval, h1, h2, h3]
    · by_cases h2 : ρ = r
      · simp [LCell.eval, h2]
      · have h3 : ¬ r < ρ + 1 := by omega
        simp [LCell.eval, h1, h2, h3]

theorem lprod_col_slot (r : ℕ) (x : Fin k → Bool) (y : Fin h → Fin k → Fin q → Bool)
    (i : Fin k) (v : G) (wv : List (G × Fin h)) (hv : v * v = 1)
    (hwv : ∀ y' : Fin h → Bool, evalWord y' wv = if (∀ l, y' l = true) then v else 1) :
    (((List.finRange q).flatMap (fun j =>
      wv.map (fun p => (LCell.bit p.2 i j p.1 : LCell G h k q)))).map
        (LCell.eval r x y)).prod =
      if glabel (fun _ _ => true) y i = true then v else 1 := by
  have h1 : ((List.finRange q).flatMap (fun j =>
      wv.map (fun p => (LCell.bit p.2 i j p.1 : LCell G h k q)))).map (LCell.eval r x y) =
      (List.finRange q).flatMap (fun j =>
        wv.map (fun p => if y p.2 i j = true then p.1 else 1)) := by
    rw [List.map_flatMap]
    refine congrArg (fun f => List.flatMap f (List.finRange q)) (funext (fun j => ?_))
    rw [List.map_map]
    rfl
  rw [h1, prod_flatMap']
  have h2 : (List.finRange q).map (fun j =>
      (wv.map (fun p => if y p.2 i j = true then p.1 else 1)).prod) =
      (List.finRange q).map (fun j => if (∀ l, y l i j = true) then v else 1) := by
    refine List.map_congr_left (fun j _ => ?_)
    exact hwv (fun l => y l i j)
  rw [h2, prod_map_ite_sq _ _ v hv, ← card_filter_univ_fin]
  simp [glabel]

theorem lprod_half (ρ r : ℕ) (hr : r < ρ) (x : Fin k → Bool)
    (y : Fin h → Fin k → Fin q → Bool) (i : Fin k) (v : G) (wv : List (G × Fin h))
    (hv : v * v = 1)
    (hwv : ∀ y' : Fin h → Bool, evalWord y' wv = if (∀ l, y' l = true) then v else 1) :
    ((lhalf ρ i v wv : List (LCell G h k q)).map (LCell.eval r x y)).prod =
      v * (if x i = true then v else 1) *
        (if glabel (fun _ _ => true) y i = true then v else 1) := by
  unfold lhalf
  rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append, lprod_row_slot,
    lprod_col_slot r x y i v wv hv hwv, ite_eq_left hr, mul_assoc]
  rfl

theorem lprod_block (Q ρ r : ℕ) (hr : r < ρ) (x : Fin k → Bool)
    (y : Fin h → Fin k → Fin q → Bool) (rd : LRead G h k) (hrd : rd.Good Q) :
    ((lblock ρ rd : List (LCell G h k q)).map (LCell.eval r x y)).prod =
      if decide (x rd.i = glabel (fun _ _ => true) y rd.i) = true then rd.v * rd.w else 1 := by
  obtain ⟨hv, hw, -, -, hev, hew⟩ := hrd
  unfold lblock
  rw [List.map_append, List.prod_append, lprod_half ρ r hr x y _ _ _ hv hev,
    lprod_half ρ r hr x y _ _ _ hw hew]
  cases hx : x rd.i <;> cases hl : glabel (fun _ _ => true) y rd.i
  · simp
  · simp [hv, hw]
  · simp [hv, hw]
  · simp [hv, hw]

theorem lprod_blocks (Q ρ r : ℕ) (hr : r < ρ) (x : Fin k → Bool)
    (y : Fin h → Fin k → Fin q → Bool) (reads : List (LRead G h k))
    (hgood : ∀ rd ∈ reads, rd.Good Q) :
    ((reads.flatMap (lblock ρ) : List (LCell G h k q)).map (LCell.eval r x y)).prod =
      (reads.map (fun rd =>
        if decide (x rd.i = glabel (fun _ _ => true) y rd.i) = true
          then rd.v * rd.w else 1)).prod := by
  induction reads with
  | nil => simp
  | cons rd reads ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append,
      lprod_block Q ρ r hr x y rd (hgood rd List.mem_cons_self),
      ih (fun rd' h' => hgood rd' (List.mem_cons_of_mem _ h')), List.map_cons, List.prod_cons]

theorem lprod_skel (Q ρ r : ℕ) (hr : r < ρ) (x : Fin k → Bool)
    (y : Fin h → Fin k → Fin q → Bool) (g : G) (reads : List (LRead G h k))
    (hgood : ∀ rd ∈ reads, rd.Good Q) (pad : ℕ) :
    ((lskel ρ g reads pad : List (LCell G h k q)).map (LCell.eval r x y)).prod =
      g * (reads.map (fun rd =>
        if decide (x rd.i = glabel (fun _ _ => true) y rd.i) = true
          then rd.v * rd.w else 1)).prod := by
  unfold lskel
  rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append,
    lprod_blocks Q ρ r hr x y reads hgood]
  simp [LCell.eval]

end LSkeleton

/-- The restricted word: `n` cells such that, for every offset `r < ρ`, the product of the
letters is `g c` when the row label equals the label of the buffers and `g` otherwise. -/
theorem exists_skeleton {G : Type} [Group G] {C : Set G} (hC : GoodClass G C) (hS : SplitTwo G C)
    (H h lv ρ q n : ℕ) (hh : 1 ≤ h) (hlv : h ≤ pell lv)
    (hn : 1 + pell H * 2 ^ H * (2 + 2 * ρ + 2 * (q * (2 * (pell lv * 2 ^ lv)))) ≤ n)
    (g c : G) (hc : c ∈ C) :
    ∃ cell : Fin n → LCell G h (pell H) q, ∀ r < ρ, ∀ (x : Fin (pell H) → Bool)
        (y : Fin h → Fin (pell H) → Fin q → Bool),
      (List.ofFn (fun p => (cell p).eval r x y)).prod =
        g * if x = glabel (fun _ _ => true) y then c else 1 := by
  obtain ⟨word, hwlen, hwC, hword⟩ := exists_conj_word hC H c hc
  obtain ⟨reads, hrlen, hgood, hreads⟩ := exists_lreads hC hS h lv hh hlv word hwC
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (pell lv * 2 ^ lv) := ⟨_, rfl⟩
  rw [← hQ] at hn hgood
  have hlen : (lskel ρ g reads (n - (1 + pell H * 2 ^ H * (2 + 2 * ρ + 2 * (q * Q)))) :
      List (LCell G h (pell H) q)).length = n := by
    rw [length_lskel Q ρ g reads hgood, hrlen, hwlen]
    omega
  generalize hsk : (lskel ρ g reads (n - (1 + pell H * 2 ^ H * (2 + 2 * ρ + 2 * (q * Q)))) :
      List (LCell G h (pell H) q)) = sk at hlen
  refine ⟨fun p => sk[p.1]'(by rw [hlen]; exact p.2), fun r hr x y => ?_⟩
  have e1 := ofFn_getElem_map (LCell.eval r x y) sk hlen
  have e2 := hreads (fun i => decide (x i = glabel (fun _ _ => true) y i))
  have e3 := hword (fun i => decide (x i = glabel (fun _ _ => true) y i))
  refine (congrArg List.prod e1).trans ?_
  rw [← hsk, lprod_skel Q ρ r hr x y g reads hgood, e2, e3]
  congr 1
  refine if_congr ?_ rfl rfl
  simp [funext_iff]

end DepthThree

#print axioms DepthThree.exists_skeleton
#print axioms DepthThree.splitTwo_A5
