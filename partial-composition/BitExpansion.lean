module
public import BitRow
public import BitLayout
public import PathAccess

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead
open OrderedFiber Finset
variable {N t : ℕ} {l : List ℕ}

/-- One occurrence, using fixed fields of the tape and one row of the directory.
    The second output counts pairs of Boolean AND and XOR operations. -/
def cell (T : Table N) (j : Group N) (old : ℕ) (b : ℕ → Bool) (s : ℕ)
    (t : ℕ) (l : List ℕ) : ℕ × ℕ :=
  let u := 2*t+23
  let h := u*groups N
  let k := groups N-labels N
  let row := rowBit T j old (readField b (s+h) k)
  (finish t l j (readField b (s+(h+k)) (weightBits (bits N) l))
    (readField b (s+u*j.val) u) row.1, row.2)

/-- The entire preceding vector is shared by all its children. The tape starts
    at the current stage; stripping that block is fixed wiring. -/
def expandBits (T : Table N) : (l : List ℕ) → (ℕ → Bool) →
    Bool × Vector ℕ (groups N ^ l.length) × ℕ
  | [], b => (b 0, Vector.ofFn fun _ => (b 0).toNat, 0)
  | t :: l, b =>
    let prev := expandBits T l (fun i => b (block N t l + i))
    let cells := Vector.ofFn fun j : Fin (groups N ^ (t :: l).length) =>
      let p := position N (t :: l) j
      let old := prev.2.1[((position N l).symm p.1).val]
      cell T p.2 old b (start N t l p.1) t l
    (prev.1, cells.map Prod.fst, prev.2.2 + ∑ j : Fin (groups N ^ (t :: l).length), cells[j.val].2)

private theorem cell_eq (v : Valid N) (p : Place N l) (j : Group N) (old : ℕ)
    (i : Fin (termCount N (t :: l))) :
    cell (table v) j old (stream i.val) (start N t l p) t l =
      let a := (unpack N (t :: l) i).2 p
      ((flatten N t (weight (bits N) l) ((a.1,()),j,symbol v t old a.2 j)).val, groups N) := by
  obtain ⟨slot,pat,low⟩ := fields i p j
  have read (a w : ℕ) : readField (stream i.val) a w = window i.val a w := readField_spec _ _ _
  simp only [cell, read, ← slot, ← pat, ← low, rowBit_spec]
  exact Prod.ext (assemble_eq v j old ((unpack N (t :: l) i).2 p)) rfl

theorem expand_stream (v : Valid N) (l : List ℕ) (i : Fin (termCount N l)) :
    expandBits (table v) l (stream i.val) =
      (colorAt N l (unpack N l i), (materialize v l (unpack N l i)).1,
       lookups N l * groups N) := by
  induction l with
  | nil =>
    have e : stream i.val 0 = finTwoEquiv i :=
      (by decide : ∀ a : Fin 2, stream a.val 0 = finTwoEquiv a) i
    simp only [expandBits, e, materialize, colorAt, unpack, lookups, Nat.zero_mul]
    rfl
  | cons t l ih =>
    have shift : (fun j => stream i.val (block N t l+j)) = stream (parent i).val := by
      funext j
      rw [parent_val, stream, stream, Nat.div_div_eq_div_mul, pow_add]
    have prev : unpack N l (parent i) = (unpack N (t :: l) i).1 := rfl
    rw [expandBits, shift, ih, prev, materialize, colorAt, lookups, Nat.add_mul]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · apply Vector.ext
      intro j hj
      simp only [Vector.getElem_map, Vector.getElem_ofFn, cell_eq v _ _ _ i]
    · simp only [Vector.getElem_ofFn, cell_eq v _ _ _ i, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, List.length_cons]

private theorem tape_eq (b : Fin (indexBits N l) → Bool) :
    extend b = stream (bitIndex N l b).val := by
  funext j
  by_cases h : j < indexBits N l
  · have bit := window_bit b ⟨j,h⟩
    change (bitIndex N l b).val / 2^j % 2 = _ at bit
    rw [extend, dite_eq_left h, stream, bit]
    cases b ⟨j,h⟩ <;> rfl
  · have bound : (bitIndex N l b).val < 2^j :=
      (bitIndex N l b).isLt.trans_le ((termCount_dyadic N l).le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
    simp [extend, h, stream, Nat.div_eq_of_lt bound]

/-- In the fixed-wiring model the matrix is shared across all stages.
    Count one AND and one XOR per bit pair, including the zero accumulator. -/
theorem shared_expansion (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :
    let out := expandBits (table (valid large)) (plan N) (extend b)
    let term := emitTerm N large (bitIndex N (plan N) b)
    out.1 = term.1 ∧ out.2.1 = term.2.1 ∧ out.2.2 = term.2.2 * groups N ∧
    out.2.2 ≤ 2 * groups N ^ (plan N).length * groups N := by
  obtain ⟨_,_,_,_,_,total,_⟩ := plan_spec large
  dsimp only
  rw [tape_eq (l:=plan N), expand_stream]
  exact ⟨rfl, rfl, congrArg (· * groups N)
    (materialize_spec (valid large) (plan N) (unpack N (plan N) (bitIndex N (plan N) b))).1.symm,
    Nat.mul_le_mul_right _ (lookup_bound large total.le).1⟩

#check shared_expansion
#print axioms shared_expansion
#check expand_stream
#print axioms expand_stream
end PartialComposition.Secret.Linear.LocalRead
