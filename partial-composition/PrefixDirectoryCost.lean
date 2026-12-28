module
public import PrefixBorrow
public import PrefixGenerate

@[expose] public section
namespace PartialComposition.Secret.Linear.PrefixRank.Borrow
open Sweep.BitTime OrderedFiber LocalRead Finset
variable {N m k j : ℕ}

/- Fixed schedule for N, in the random-access model of IndexedBitTime.
   Charge gates and address/data transfers, not projections, fan-out or
   concatenation. In particular, a padded count address is the row field
   followed by the syndrome field. This is not sequential tape time or a
   bound for uniformly synthesizing the schedule. -/

/-- Read the sign history at the sweep width, complement its bits and
    write the binary columns at the address width used by `descend`. -/
def generateColumns (N : ℕ) : Vector (Label N) (groups N) × ℕ :=
  let m := labels N
  let k := groups N
  let data := machine m k k
  let cols := Vector.ofFn fun j : Group N =>
    let x := address 0 data.2.1[j.val]
    (x.1, (2*k+1+m) + x.2 + (k+1+m))
  (cols.map Prod.fst, data.2.2 + ∑ j : Group N, cols[j.val].2)

def columnCost (m k : ℕ) := work m k k + k*((2*k+1+m) + 2*m + (k+1+m))

theorem generateColumns_spec (N : ℕ) :
    generateColumns N = (columns N, columnCost (labels N) (groups N)) := by
  have data := machine_spec (labels N) (le_refl (groups N))
  have hist := congrArg (fun p => p.2.1) data
  have cost := congrArg (fun p => p.2.2) data
  dsimp only at hist cost
  rw [← Sweep.columns_eq]
  simp only [generateColumns, hist, cost, Vector.getElem_ofFn, address_spec, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, columnCost]
  refine Prod.ext ?_ rfl
  apply Vector.ext
  intro i hi
  simp only [Sweep.columns, Vector.getElem_map, Vector.getElem_ofFn]

/-- Two reads of the previous row and one write of the new row. The
    displaced address uses one XOR per bit, the sum one ripple adder. -/
def writeCell {c : ℕ} (a : Sweep.BitTime.Row m c) (x s : Reg m) : Reg c × ℕ :=
  let t := (word m).symm fun i => word m x i ^^ word m s i
  let r := ripple false c a[s.val].val a[t.val].val false
  (Fin.ofNat _ r.1, 3*(c+m+c) + m + r.2.2)

def cellCost (m c : ℕ) := 3*(c+m+c) + m + 6*c

/-- The initial one and zeroes are fixed constants, written once. Each
    subsequent row shares a single column read across all its cells.
    Pushing retains the old rows in place for the descending queries. -/
def fill (d : Vector (Label N) (groups N)) :
    (j : ℕ) → j ≤ groups N → Vector (Sweep.BitTime.Row (labels N) (groups N+1)) (j+1) × ℕ
  | 0, _ =>
    let c := groups N+1
    let a := Vector.ofFn fun s : Label N => if 0 = s then 1 else 0
    (#v[a.map (Fin.ofNat (2^c))], 2^labels N*(c+labels N+c))
  | j+1, hj =>
    let prev := fill d j (Nat.le_of_succ_le hj)
    let cells := Vector.ofFn (writeCell prev.1[j] d[j])
    (prev.1.push (cells.map Prod.fst),
      prev.2 + ((groups N+1+labels N) + ∑ s : Label N, cells[s.val].2))

def cacheCost (m k j : ℕ) :=
  let c := k+1
  2^m*(c+m+c) + j*((c+m) + 2^m*cellCost m c)

private def packed (d : Vector (Label N) (groups N)) (j : ℕ) :=
  (rows 0 (next d) j).map fun row => row.map (Fin.ofNat (2^(groups N+1)))

private theorem writeCell_spec (d : Vector (Label N) (groups N)) (hj : j < groups N)
    (s : Label N) :
    writeCell (packed d j)[j] d[j] s =
      ((packed d (j+1))[j+1][s.val], cellCost (labels N) (groups N+1)) := by
  let C := entry 0 (next d)
  let t := next d j s
  have addr : (word (labels N)).symm (fun i => word (labels N) d[j] i ^^ word (labels N) s i) = t := by
    apply (word (labels N)).injective
    rw [Equiv.apply_symm_apply]
    exact (word_add d[j] s t (by simp [t, next, hj])).symm
  have read (q : Label N) : (packed d j)[j][q.val].val = C j q := by
    simp only [packed, Vector.getElem_map, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt ((entry_bound 0 (next d) j q).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega)))
  have sum : C (j+1) s = C j s + C j t := (entry_counts 0 (next d)).2 j s
  have fits : C j s + C j t < 2^(groups N+1) := by
    rw [← sum]
    exact (entry_bound 0 (next d) (j+1) s).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨_, cost, eq⟩ := ripple_spec false (groups N+1) (C j s) (C j t) false
    (by omega) (by omega)
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero] at eq
  have lo : (ripple false (groups N+1) (C j s) (C j t) false).1 = C (j+1) s := by
    cases h : (ripple false (groups N+1) (C j s) (C j t) false).2.1 <;> simp [h] at eq <;> omega
  simp only [writeCell, addr, read, lo, cost, cellCost]
  simp only [packed, Vector.getElem_map, C, entry]

private theorem fill_spec (d : Vector (Label N) (groups N)) (hj : j ≤ groups N) :
    fill d j hj = (packed d j, cacheCost (labels N) (groups N) j) := by
  induction j with
  | zero =>
    rw [fill]
    refine Prod.ext ?_ (by simp [cacheCost])
    apply Vector.ext
    intro i hi
    have e : i = 0 := by omega
    subst i
    simp only [packed, Vector.getElem_map, rows]
    rfl
  | succ j ih =>
    have lt : j < groups N := hj
    rw [fill, ih lt.le]
    refine Prod.ext ?_ ?_
    · apply Vector.ext
      intro i hi
      by_cases h : i < j+1
      · simp only [packed, rows, Vector.getElem_map, Vector.getElem_push_lt h]
      · have e : i = j+1 := by omega
        subst i
        simp only [Vector.getElem_push_eq]
        apply Vector.ext
        intro s hs
        rw [Vector.getElem_map, Vector.getElem_ofFn]
        exact congrArg Prod.fst (writeCell_spec d lt ⟨s,hs⟩)
    · simp only [Vector.getElem_ofFn, writeCell_spec d lt, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, cacheCost, Nat.succ_mul, Nat.add_assoc]

/-- No assumption on the columns. All counts through the terminal row
    fit; `stored_spec` recovers the natural-number table without truncation. -/
theorem cache_spec (d : Vector (Label N) (groups N)) :
    fill d (groups N) le_rfl = (stored d, cacheCost (labels N) (groups N) (groups N)) :=
  fill_spec d le_rfl

/-- The same generated columns feed the cache and both banks of queries.
    Only the ordered directory, not the cache or sweep, survives. -/
def construct (N : ℕ) : Table N × ℕ :=
  let d := generateColumns N
  let v := fill d.1 (groups N) le_rfl
  let out := directory d.1 v.1
  (out.1, d.2 + v.2 + out.2)

def directoryCost (m k : ℕ) :=
  columnCost m k + cacheCost m k k + k*(k*digitCost m (k+1) + (k+1+k))

theorem construct_spec (v : Valid N) :
    construct N = (table v, directoryCost (labels N) (groups N)) := by
  simp only [construct, generateColumns_spec, cache_spec, directory_spec v, directoryCost]

private theorem preparation_bound (mk : m ≤ k) (hk : 1 ≤ k) :
    columnCost m k + cacheCost m k k ≤ 128*k^2*2^m := by
  let w := 2*k+1
  let c := k+1
  have pos : 1 ≤ 2^m := Nat.two_pow_pos m
  have round : roundCost m w ≤ 2^m*(74*k) := by
    unfold roundCost scanCost
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.le_mul_of_pos_left (m+w) pos) (Nat.mul_le_mul_right _ (Nat.sub_le (2^m) 1)))
      le_rfl) (Nat.le_mul_of_pos_left (w+m) pos)).trans ?_
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by unfold w; omega)
  have start : m+w ≤ k*(4*k) :=
    le_trans (by unfold w; omega : _ ≤ 4*k) (Nat.le_mul_of_pos_left _ hk)
  have col : w+m + 2*m + (c+m) ≤ 2^m*(9*k) :=
    le_trans (by unfold w c; omega : _ ≤ 9*k) (Nat.le_mul_of_pos_left _ pos)
  have init : c+m+c ≤ k*(5*k) :=
    le_trans (by unfold c; omega : _ ≤ 5*k) (Nat.le_mul_of_pos_left _ hk)
  have row : c+m ≤ 2^m*(3*k) :=
    le_trans (by unfold c; omega : _ ≤ 3*k) (Nat.le_mul_of_pos_left _ pos)
  have cell : cellCost m c ≤ 28*k := by unfold cellCost c; omega
  calc
    _ ≤ 2^m*(k*(4*k)) + k*(2^m*(74*k)) + k*(2^m*(9*k)) +
        (2^m*(k*(5*k)) + k*(2^m*(3*k) + 2^m*(28*k))) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ start)
        (Nat.mul_le_mul_left _ round)) (Nat.mul_le_mul_left _ col))
        (Nat.add_le_add (Nat.mul_le_mul_left _ init) (Nat.mul_le_mul_left _
          (Nat.add_le_add row (Nat.mul_le_mul_left _ cell))))
    _ = 123*k^2*2^m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem construct_bound (v : Valid N) :
    (construct N).2 ≤ 128*groups N^2*2^labels N + 31*groups N^3 := by
  have query := directory_bound v
  rw [directory_spec v] at query
  rw [construct_spec v]
  exact Nat.add_le_add (preparation_bound v.le (Nat.two_pow_pos _)) query

private theorem combined_budget (large : 16 ≤ depth N) :
    (construct N).2 + 2*(2*groups N^(plan N).length*groups N) ≤
      2^31*N^8*(Nat.log 2 N+1)^2 := by
  obtain ⟨hs,hk,hw⟩ := Sweep.bit_scale large
  have paths := hw.trans (Nat.le_self_pow (by decide : 8 ≠ 0) N)
  have width := hk.trans (Nat.mul_le_mul_left 2048
    (Nat.le_self_pow (by decide : 2 ≠ 0) (Nat.log 2 N+1)))
  have kg : groups N ≤ N^8 := ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans
    (scale large).1).trans (Nat.le_self_pow (by decide : 8 ≠ 0) N)
  have sq := Nat.pow_le_pow_left hk 2
  refine (Nat.add_le_add (construct_bound (valid large)) le_rfl).trans ?_
  rw [pow_succ (groups N) 2]
  calc
    _ ≤ 128*(2048*(Nat.log 2 N+1))^2*(2*N^8) + 31*((2048*(Nat.log 2 N+1))^2*N^8) +
        2*(2*N^8*(2048*(Nat.log 2 N+1)^2)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ sq) hs)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul sq kg)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ paths) width))
    _ = ((128*2+31)*2048^2 + 4*2048)*N^8*(Nat.log 2 N+1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- From the parameters alone to the prescribed unit columns, in the
    original numerical order, including all preprocessing and writes. -/
theorem prescribed_directory (large : 16 ≤ depth N) :
    (construct N).1 = table (valid large) ∧
    (construct N).2 ≤ 2^31*N^8*(Nat.log 2 N+1)^2 :=
  ⟨congrArg Prod.fst (construct_spec (valid large)),
    (Nat.le_add_right _ _).trans (combined_budget large)⟩

/-- Optional consumer: expand the whole indexed term with the computed
    directory. Charge both gates of each AND-XOR pair; tape fields and
    output bits here are wires, not serialized input or output. -/
def indexed (N : ℕ) (b : Fin (indexBits N (plan N)) → Bool) :=
  let init := construct N
  let out := expandBits init.1 (plan N) (extend b)
  (out.1, out.2.1, init.2 + 2*out.2.2)

theorem indexed_spec (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :
    let out := indexed N b
    let term := emitTerm N large (bitIndex N (plan N) b)
    out.1 = term.1 ∧ out.2.1 = term.2.1 ∧
    out.2.2 = directoryCost (labels N) (groups N) + 2*(term.2.2*groups N) ∧
    out.2.2 ≤ 2^31*N^8*(Nat.log 2 N+1)^2 := by
  have same : (construct N).1 = PrefixRank.build N :=
    (prescribed_directory large).1.trans (build_eq (valid large)).symm
  have cost : (construct N).2 = directoryCost (labels N) (groups N) :=
    congrArg Prod.snd (construct_spec (valid large))
  obtain ⟨color, keys, pairs, bound⟩ := generate_spec large b
  simp only [indexed, same]
  exact ⟨color, keys, congrArg₂ Nat.add cost (congrArg (2*·) pairs),
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 2 bound)).trans (combined_budget large)⟩

#check generateColumns_spec
#print axioms generateColumns_spec
#check cache_spec
#print axioms cache_spec
#check construct_spec
#print axioms construct_spec
#check construct_bound
#print axioms construct_bound
#check prescribed_directory
#print axioms prescribed_directory
#check indexed_spec
#print axioms indexed_spec
end PartialComposition.Secret.Linear.PrefixRank.Borrow
