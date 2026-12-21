import Mathlib
import S4Word
import TRestrict

/-!
# The restricted words

A restricted input is a list of *cells*.  A cell is a constant letter, a row position of some
slot `τ` (it holds a letter depending on the row if `τ` is the chosen offset and the identity
otherwise), or a buffer position holding a letter that depends on one buffer bit.  This file builds
the list of cells of Section 4 of the paper and computes its product (`ev_prog`) and its length
(`length_prog`).
-/

namespace DepthThree

open Finset

/-- A position of a restricted input. -/
inductive Cell (X : Type) (h k q : ℕ) : Type
  | const (g : S4)
  | row (τ : ℕ) (t : X → S4)
  | bit (l : Fin h) (i : Fin k) (j : Fin q) (g : Bool → S4)

namespace Cell

variable {X : Type} {h k q : ℕ}

/-- The kind of a cell. -/
def kind : Cell X h k q → PKind h k q
  | const _ => PKind.const
  | row τ _ => PKind.row τ
  | bit l i j _ => PKind.bit l i j

/-- The letter held by a cell for the offset `r`, the row `x` and the buffers `z`. -/
def eval (r : ℕ) (x : X) (z : Fin h → Fin k → Fin q → Bool) : Cell X h k q → S4
  | const g => g
  | row τ t => if τ = r then t x else 1
  | bit l i j g => g (z l i j)

theorem eval_of_const {c : Cell X h k q} (hc : c.kind = PKind.const) (r r' : ℕ) (x x' : X)
    (z z' : Fin h → Fin k → Fin q → Bool) : c.eval r x z = c.eval r' x' z' := by
  cases c <;> simp_all [kind, eval]

theorem eval_of_row {c : Cell X h k q} {τ : ℕ} (hc : c.kind = PKind.row τ) (r : ℕ) (x : X)
    (z z' : Fin h → Fin k → Fin q → Bool) : c.eval r x z = c.eval r x z' := by
  cases c <;> simp_all [kind, eval]

theorem eval_of_row_ne {c : Cell X h k q} {τ : ℕ} (hc : c.kind = PKind.row τ) (r : ℕ)
    (hτ : τ ≠ r) (x x' : X) (z z' : Fin h → Fin k → Fin q → Bool) :
    c.eval r x z = c.eval r x' z' := by
  cases c <;> simp_all [kind, eval]

theorem eval_of_bit {c : Cell X h k q} {l : Fin h} {i : Fin k} {j : Fin q}
    (hc : c.kind = PKind.bit l i j) (r : ℕ) (x x' : X) (z z' : Fin h → Fin k → Fin q → Bool)
    (hz : z l i j = z' l i j) : c.eval r x z = c.eval r x' z' := by
  cases c <;> simp_all [kind, eval]

end Cell

section Eval

variable {X : Type} {h k q : ℕ}

/-- The product of the letters of a list of cells. -/
def ev (r : ℕ) (x : X) (z : Fin h → Fin k → Fin q → Bool) (L : List (Cell X h k q)) : S4 :=
  (L.map (Cell.eval r x z)).prod

variable (r : ℕ) (x : X) (z : Fin h → Fin k → Fin q → Bool)

@[simp] theorem ev_nil : ev r x z ([] : List (Cell X h k q)) = 1 := rfl

@[simp] theorem ev_cons (c : Cell X h k q) (L : List (Cell X h k q)) :
    ev r x z (c :: L) = c.eval r x z * ev r x z L := by
  simp [ev]

@[simp] theorem ev_append (L L' : List (Cell X h k q)) :
    ev r x z (L ++ L') = ev r x z L * ev r x z L' := by
  simp [ev]

theorem ev_flatMap {α : Type} (L : List α) (f : α → List (Cell X h k q)) :
    ev r x z (L.flatMap f) = (L.map (fun a => ev r x z (f a))).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

theorem prod_map_rot {α : Type} (L : List α) (f : α → ZMod 3) :
    (L.map (fun a => rot (f a))).prod = rot (L.map f).sum := by
  induction L with
  | nil => simp [rot_zero]
  | cons a L ih => simp [ih, rot_add]

theorem length_flatMap_const {α β : Type} (L : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a, (f a).length = c) : (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih, hf, Nat.succ_mul, Nat.add_comm]

/-- The cell at position `p` of a list of cells padded with identities. -/
def cellAt (cells : List (Cell X h k q)) (p : ℕ) : Cell X h k q := cells.getD p (Cell.const 1)

theorem prod_ofFn_cellAt (cells : List (Cell X h k q)) (n : ℕ) (hlen : cells.length ≤ n) :
    (List.ofFn (fun p : Fin n => (cellAt cells p).eval r x z)).prod = ev r x z cells := by
  have e : List.ofFn (fun p : Fin n => (cellAt cells p).eval r x z) =
      cells.map (Cell.eval r x z) ++ List.replicate (n - cells.length) 1 := by
    apply List.ext_getElem
    · simp
      omega
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_map, List.getElem_map,
        List.getElem_replicate]
      split_ifs with hi
      · simp [cellAt, List.getElem?_eq_getElem hi]
      · simp [cellAt, List.getElem?_eq_none (by omega : cells.length ≤ i), Cell.eval]
  rw [e, List.prod_append, List.prod_replicate, one_pow, mul_one]
  rfl

end Eval

/-! ### The blocks -/

section Blocks

variable {X : Type} {d k q : ℕ}

/-- The conjunction block: a word for `rot (c · z₀ · ∏_{u ∈ us} z_u)` on the bits of the place
`(i, j)`, every letter depending on one bit. -/
def andBlock (i : Fin k) (j : Fin q) : List (Fin (d + 1)) → ZMod 3 → List (Cell X (d + 1) k q)
  | [], c => [Cell.bit 0 i j (fun b => rot (c * ind b))]
  | u :: us, c =>
      andBlock i j us (-c) ++ [Cell.bit u i j tpow] ++ andBlock i j us c ++ [Cell.bit u i j tpow]

/-- The parties other than the first. -/
def parties (d : ℕ) : List (Fin (d + 1)) := (List.finRange d).map Fin.succ

variable (r : ℕ) (x : X) (z : Fin (d + 1) → Fin k → Fin q → Bool)

theorem ev_andBlock (i : Fin k) (j : Fin q) (us : List (Fin (d + 1))) : ∀ c : ZMod 3,
    ev r x z (andBlock (X := X) i j us c) =
      rot (c * (ind (z 0 i j) * (us.map (fun u => ind (z u i j))).prod)) := by
  induction us with
  | nil => intro c; simp [andBlock, Cell.eval]
  | cons u us ih =>
    intro c
    simp only [andBlock, ev_append, ev_cons, ev_nil, mul_one, Cell.eval, ih, List.map_cons,
      List.prod_cons]
    rw [neg_mul, and_step]
    congr 1
    ring

theorem length_andBlock (i : Fin k) (j : Fin q) (us : List (Fin (d + 1))) : ∀ c : ZMod 3,
    (andBlock (X := X) i j us c).length + 2 = 3 * 2 ^ us.length := by
  induction us with
  | nil => intro c; simp [andBlock]
  | cons u us ih =>
    intro c
    have h1 := ih c
    have h2 := ih (-c)
    simp only [andBlock, List.length_append, List.length_cons, List.length_nil, pow_succ]
    omega

theorem prod_parties (g : Fin (d + 1) → ZMod 3) :
    g 0 * ((parties d).map g).prod = ∏ l, g l := by
  rw [Fin.prod_univ_succ, parties, List.map_map, ← List.ofFn_eq_map, List.prod_ofFn]
  rfl

theorem prod_ind (i : Fin k) (j : Fin q) :
    ∏ l, ind (z l i j) = if ∀ l, z l i j = true then 1 else 0 := by
  unfold ind
  rw [Finset.prod_boole]
  simp

theorem tlabel_true (i : Fin k) :
    tlabel (fun _ _ => true) z i = ∑ j, ∏ l, ind (z l i j) := by
  simp only [prod_ind, tlabel, true_and]
  rw [Finset.sum_boole]

/-- The length of a conjunction block for `d + 1` parties. -/
def Qlen (d : ℕ) : ℕ := 3 * 2 ^ d - 2

/-- A column slot: `q` conjunction blocks, with product `rot (c · Y i)`. -/
def colSlot (c : ZMod 3) (i : Fin k) : List (Cell X (d + 1) k q) :=
  (List.finRange q).flatMap (fun j => andBlock i j (parties d) c)

theorem ev_colSlot (c : ZMod 3) (i : Fin k) :
    ev r x z (colSlot (X := X) c i) = rot (c * tlabel (fun _ _ => true) z i) := by
  unfold colSlot
  rw [ev_flatMap]
  have hp : ∀ j, ind (z 0 i j) * ((parties d).map (fun u => ind (z u i j))).prod =
      ∏ l, ind (z l i j) := fun j => prod_parties (fun l => ind (z l i j))
  simp only [ev_andBlock, hp]
  rw [prod_map_rot, tlabel_true, Finset.mul_sum, ← List.sum_ofFn, List.ofFn_eq_map]

theorem length_colSlot (c : ZMod 3) (i : Fin k) :
    (colSlot (X := X) (d := d) (q := q) c i).length = q * Qlen d := by
  unfold colSlot
  rw [length_flatMap_const _ _ (Qlen d), List.length_finRange]
  intro j
  have := length_andBlock (X := X) i j (parties d) c
  have hl : (parties d).length = d := by simp [parties]
  rw [hl] at this
  unfold Qlen
  omega

variable (hit : X → Fin k → Bool) (ρ : ℕ)

/-- A row slot: `ρ` positions, of which the one with the chosen offset holds `TT` if the row hits
the index `i`. -/
def rowSlot (i : Fin k) : List (Cell X (d + 1) k q) :=
  (List.range ρ).map (fun τ => Cell.row τ (fun x => tpow (hit x i)))

theorem prod_range_ite (g : S4) : ∀ ρ : ℕ,
    ((List.range ρ).map (fun τ => if τ = r then g else 1)).prod = if r < ρ then g else 1 := by
  intro ρ
  induction ρ with
  | zero => simp
  | succ ρ ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    by_cases h1 : r < ρ
    · have h2 : ρ ≠ r := by omega
      have h3 : r < ρ + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : ρ = r
      · subst h2
        simp
      · have h3 : ¬ r < ρ + 1 := by omega
        simp [h1, h2, h3]

theorem ev_rowSlot (hr : r < ρ) (i : Fin k) :
    ev r x z (rowSlot (d := d) (q := q) hit ρ i) = tpow (hit x i) := by
  unfold rowSlot ev
  rw [List.map_map]
  have := prod_range_ite r (tpow (hit x i)) ρ
  rw [if_pos hr] at this
  rw [← this]
  rfl

theorem length_rowSlot (i : Fin k) : (rowSlot (d := d) (q := q) hit ρ i).length = ρ := by
  simp [rowSlot]

/-- A lookup gate for the index `i`. -/
def gate (c : ZMod 3) (i : Fin k) : List (Cell X (d + 1) k q) :=
  rowSlot hit ρ i ++ colSlot c i ++ rowSlot hit ρ i ++ colSlot (-c) i

theorem ev_gate (hr : r < ρ) (c : ZMod 3) (i : Fin k) :
    ev r x z (gate hit ρ c i) =
      rot (c * (ind (hit x i) * tlabel (fun _ _ => true) z i)) := by
  unfold gate
  simp only [ev_append, ev_rowSlot r x z hit ρ hr, ev_colSlot]
  rw [neg_mul, gate_step]
  congr 1
  ring

theorem length_gate (c : ZMod 3) (i : Fin k) :
    (gate (d := d) (q := q) hit ρ c i).length = 2 * ρ + 2 * (q * Qlen d) := by
  simp only [gate, List.length_append, length_rowSlot, length_colSlot]
  omega

/-- The lookup for a list of indices. -/
def lookup (c : ZMod 3) (is : List (Fin k)) : List (Cell X (d + 1) k q) :=
  is.flatMap (gate hit ρ c)

theorem ev_lookup (hr : r < ρ) (c : ZMod 3) (is : List (Fin k)) :
    ev r x z (lookup hit ρ c is) =
      rot (c * (is.map (fun i => ind (hit x i) * tlabel (fun _ _ => true) z i)).sum) := by
  unfold lookup
  rw [ev_flatMap]
  simp only [ev_gate r x z hit ρ hr]
  rw [prod_map_rot, List.sum_map_mul_left]

theorem length_lookup (c : ZMod 3) (is : List (Fin k)) :
    (lookup (d := d) (q := q) hit ρ c is).length = is.length * (2 * ρ + 2 * (q * Qlen d)) :=
  length_flatMap_const _ _ _ (length_gate hit ρ c)

variable {b : ℕ} (chunks : Fin b → List (Fin k))

/-- The trit read by the row `x` in chunk `i`. -/
def chunkVal (i : Fin b) : ZMod 3 :=
  ((chunks i).map (fun κ => ind (hit x κ) * tlabel (fun _ _ => true) z κ)).sum

/-- A word for `rot (∑ i, a i (1 - chunkVal i))`. -/
def rhalf (a : Fin b → ZMod 3) : List (Cell X (d + 1) k q) :=
  (List.finRange b).flatMap (fun i => Cell.const (rot (a i)) :: lookup hit ρ (-a i) (chunks i))

theorem ev_rhalf (hr : r < ρ) (a : Fin b → ZMod 3) :
    ev r x z (rhalf hit ρ chunks a) = rot (∑ i, a i * (1 - chunkVal x z hit chunks i)) := by
  unfold rhalf
  rw [ev_flatMap]
  simp only [ev_cons, ev_lookup r x z hit ρ hr, Cell.eval, ← rot_add]
  rw [prod_map_rot, ← List.sum_ofFn, List.ofFn_eq_map]
  congr 2
  refine List.map_congr_left (fun i _ => ?_)
  unfold chunkVal
  ring

theorem length_rhalf (J : ℕ) (hJ : ∀ i, (chunks i).length = J) (a : Fin b → ZMod 3) :
    (rhalf (d := d) (q := q) hit ρ chunks a).length =
      b * (1 + J * (2 * ρ + 2 * (q * Qlen d))) := by
  unfold rhalf
  rw [length_flatMap_const _ _ (1 + J * (2 * ρ + 2 * (q * Qlen d))), List.length_finRange]
  intro i
  rw [List.length_cons, length_lookup, hJ]
  omega

/-- The block of the vector `a`: a word for the translation by `ω ^ (a · (1 - chunkVal))`. -/
def blockA (a : Fin b → ZMod 3) : List (Cell X (d + 1) k q) :=
  rhalf hit ρ chunks a ++ [Cell.const vv] ++ rhalf hit ρ chunks (-a)

theorem ev_blockA (hr : r < ρ) (a : Fin b → ZMod 3) :
    ev r x z (blockA hit ρ chunks a) = kv (∑ i, a i * (1 - chunkVal x z hit chunks i)) := by
  unfold blockA
  simp only [ev_append, ev_cons, ev_nil, mul_one, ev_rhalf r x z hit ρ chunks hr, Cell.eval]
  unfold kv
  congr 2
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp)

theorem length_blockA (J : ℕ) (hJ : ∀ i, (chunks i).length = J) (a : Fin b → ZMod 3) :
    (blockA (d := d) (q := q) hit ρ chunks a).length =
      2 * (b * (1 + J * (2 * ρ + 2 * (q * Qlen d)))) + 1 := by
  simp only [blockA, List.length_append, length_rhalf hit ρ chunks J hJ, List.length_cons,
    List.length_nil]
  omega

/-- The whole restricted word: a prefix, the blocks of all `a ∈ F₃^b`, and a suffix. -/
noncomputable def prog (l s : S4) : List (Cell X (d + 1) k q) :=
  Cell.const l ::
    (((Finset.univ : Finset (Fin b → ZMod 3)).toList).flatMap (blockA hit ρ chunks) ++
      [Cell.const s])

/-- **The product of the restricted word.** -/
theorem ev_prog (hr : r < ρ) (l s : S4) :
    ev r x z (prog hit ρ chunks l s) =
      l * (if (fun i => 1 - chunkVal x z hit chunks i) = 0 then vv else 1) * s := by
  unfold prog
  rw [ev_cons, ev_append, ev_flatMap]
  simp only [ev_blockA r x z hit ρ chunks hr, ev_cons, ev_nil, mul_one, Cell.eval]
  rw [prod_kv (fun i => 1 - chunkVal x z hit chunks i), mul_assoc]

theorem length_prog (J : ℕ) (hJ : ∀ i, (chunks i).length = J) (l s : S4) :
    (prog (d := d) (q := q) hit ρ chunks l s).length =
      2 + 3 ^ b * (2 * (b * (1 + J * (2 * ρ + 2 * (q * Qlen d)))) + 1) := by
  unfold prog
  rw [List.length_cons, List.length_append,
    length_flatMap_const _ _ _ (length_blockA hit ρ chunks J hJ), Finset.length_toList,
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [List.length_cons, List.length_nil]
  omega

end Blocks

end DepthThree
