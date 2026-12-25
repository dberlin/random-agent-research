module

public import ColumnHits
public import BlockCode
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace AdaptiveMCSP
open Finset

abbrev ColumnPayload (G L r t : ℕ) := Fin G × Fin L → Fin r → Fin t → Bool

variable {G L r t Y : ℕ}

/-- The product of signs is negative precisely for odd parity. -/
def columnParity (a m : ColumnWord t) : Bool := decide (columnSign a m ≠ 1)

def columnVector (s : ColumnSelector G L t Y) (A : ColumnPayload G L r t)
    (y : Fin Y) (j : Fin (G * r)) : Bool :=
  let p := finProdFinEquiv.symm j
  columnParity (A (p.1, (s y p.1).1) p.2) (s y p.1).2

theorem columnVector_apply (s : ColumnSelector G L t Y) (A : ColumnPayload G L r t)
    (y : Fin Y) (g : Fin G) (i : Fin r) :
    columnVector s A y (finProdFinEquiv (g, i)) =
      columnParity (A (g, (s y g).1) i) (s y g).2 := by
  simp [columnVector]

private theorem columnSign_xor (a b m : ColumnWord t) :
    columnSign (fun i => a i ^^ b i) m = columnSign a m * columnSign b m := by
  unfold columnSign
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases ha : a i <;> cases hb : b i <;> cases m i <;> simp [ha, hb, sign]

private theorem columnParity_pass (a b m : ColumnWord t) (h : columnParity a m = columnParity b m) :
    columnSign (fun i => a i ^^ b i) m = 1 := by
  have sq (v : ColumnWord t) : columnSign v m * columnSign v m = 1 := by
    rw [← columnSign_xor]
    simp [columnSign]
  have casesSign (v : ColumnWord t) : columnSign v m = 1 ∨ columnSign v m = -1 := by
    exact sq_eq_one_iff.mp (by rw [pow_two]; exact sq v)
  rw [columnSign_xor]
  unfold columnParity at h
  rcases casesSign a with ha | ha <;> rcases casesSign b with hb | hb <;>
    simp [ha, hb] at h ⊢

/-- Mark one differing row in each selected cell, independently of the seed. -/
private theorem column_mark (s : ColumnSelector G L t Y) (A B : ColumnPayload G L r t)
    (S : ColumnMarks G L) (hs : S ⊆ blockDiff A B) :
    ∃ w : S → ColumnLabel t,
      (univ.filter fun y => columnVector s A y = columnVector s B y) ⊆ columnMissSeeds s S w := by
  have diff (c : S) : ∃ i j, A c.val i j ≠ B c.val i j := by
    by_contra! h
    exact mem_blockDiff.mp (hs c.property) (funext fun i => funext (h i))
  choose i j hij using diff
  let w (c : S) : ColumnLabel t := ⟨fun k => A c.val (i c) k ^^ B c.val (i c) k, by
    refine ⟨j c, ?_⟩
    dsimp only
    have h := hij c
    revert h
    cases A c.val (i c) (j c) <;> cases B c.val (i c) (j c) <;> decide⟩
  refine ⟨w, fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_columnMiss S w (s y)).mpr ?_⟩⟩
  intro g
  unfold columnPass
  split
  next hc =>
    have he := congrFun (mem_filter.mp hy).2 (finProdFinEquiv (g, i ⟨_, hc⟩))
    rw [columnVector_apply, columnVector_apply] at he
    exact columnParity_pass _ _ _ he
  next => trivial

theorem exists_columnCode (G L r t Y d q : ℕ) (hq : 1 ≤ q) (hL : 0 < L)
    (hu : ((G * L).choose d : ℝ) * 2 ^ (t * d) * (Y.choose ⌈1 / (q : ℝ) * Y⌉₊ : ℝ) *
      Real.exp (-(⌈1 / (q : ℝ) * Y⌉₊ : ℝ) * d / (2 * L)) < 1) :
    ∃ s : ColumnSelector G L t Y, ∃ C : Finset (ColumnPayload G L r t),
      2 ^ (t * r * (G * L)) ≤ C.card * 2 ^ (G * L + t * r * d) ∧
      ∀ A ∈ C, ∀ B ∈ C, A ≠ B →
        q * (univ.filter fun y => columnVector s A y = columnVector s B y).card ≤ Y := by
  obtain ⟨s, hit⟩ := exists_columnSelector_rate G L t Y d (1 / q) hL hu
  obtain ⟨C, sep, size⟩ := existsGroupedBlockCode G L r t d
  refine ⟨s, C, size, fun A ha B hb hne => ?_⟩
  obtain ⟨S, hS⟩ := powersetCard_nonempty.mpr (sep A ha B hb hne)
  obtain ⟨hs, hd⟩ := mem_powersetCard.mp hS
  obtain ⟨w, hw⟩ := column_mark s A B S hs
  refine (Nat.mul_le_mul_left q (card_le_card hw)).trans ?_
  have h := hit S hd w
  rw [div_mul_eq_mul_div, one_mul] at h
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  rw [mul_comm]
  exact_mod_cast ((lt_div_iff₀ hp).mp h).le

#check exists_columnCode
#print axioms exists_columnCode
end AdaptiveMCSP
