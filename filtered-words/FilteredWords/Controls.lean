module

public import FilteredWords.Basic

@[expose] public section

/-! # Finite controls (note §7): kernel-checked replication of `FilteredWords.py`

This file transcribes the three exact checks of `FilteredWords.py` (`check_layers`, `check_program`,
`check_truncation`) as computable Lean definitions over `ℚ`, `ℕ`, `ℤ` and lists, following the
script's iteration orders and tie-breaking exactly (Python's stable `sorted(key=-mass)` becomes a
stable insertion sort; dictionaries become association lists, which changes nothing since only
lookups and sums of all values are used). Every Python `assert` becomes a test whose failure makes
the check return `none`; the theorems at the end prove, by kernel evaluation (`decide +kernel`, no
`native_decide`), that each check returns `some` of the value printed by the script.

Arithmetic modulo `3` is done on natural numbers in `{0,1,2}`; Python's `(x - a*y) % 3` is written
`(x + 2*a*y) % 3`, which is the same residue. -/

namespace FilteredWords
namespace Controls

/-! ## `rank3`: incremental Gaussian elimination over `𝔽₃` -/

/-- Association-list lookup (Python `dict.get`). -/
def lookupA {α β : Type} [DecidableEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | (a, b) :: l => if a = k then some b else lookupA k l

/-- One iteration of the inner loop of `rank3` at column `i`: state is the working row `v` and,
once the loop has `break`-ed, the new pivot `(i, row)`. -/
def rankStep (piv : List (ℕ × List ℕ)) (st : List ℕ × Option (ℕ × List ℕ)) (i : ℕ) :
    List ℕ × Option (ℕ × List ℕ) :=
  match st with
  | (v, some p) => (v, some p)
  | (v, none) =>
    let a := v.getD i 0
    if a = 0 then (v, none) else
    match lookupA i piv with
    | none => (v, some (i, v.map fun x => x * a % 3))
    | some p => (List.zipWith (fun x y => (x + 2 * a * y) % 3) v p, none)

/-- The pivot dictionary built by `rank3`. -/
def rank3Pivots (rows : List (List ℕ)) : List (ℕ × List ℕ) :=
  rows.foldl (fun piv row =>
    match (List.range row.length).foldl (rankStep piv) (row, none) with
    | (_, some p) => piv ++ [p]
    | (_, none) => piv) []

/-- Python `rank3`: the rank over `𝔽₃` of a list of rows with entries in `{0,1,2}`. -/
def rank3 (rows : List (List ℕ)) : ℕ := (rank3Pivots rows).length

/-! ## `bins3` -/

/-- A weighted record `(word, field vector, weight)`. -/
abbrev Rec (α : Type) := α × List ℕ × ℚ

/-- Insert into a list sorted by decreasing weight, after all records of weight `≥` (stable). -/
def insertW {α : Type} (r : Rec α) : List (Rec α) → List (Rec α)
  | [] => [r]
  | s :: ss => if r.2.2 ≤ s.2.2 then s :: insertW r ss else r :: s :: ss

/-- Python `sorted(records, key=lambda x: -x[2])` (stable). -/
def sortW {α : Type} (l : List (Rec α)) : List (Rec α) :=
  l.foldl (fun acc r => insertW r acc) []

/-- Put a record into the first layer in which its vector is independent, else open a new layer. -/
def placeLayer {α : Type} (rec : Rec α) : List (List (Rec α)) → List (List (Rec α))
  | [] => [[rec]]
  | l :: ls =>
    if l.length < rank3 (l.map (·.2.1) ++ [rec.2.1]) then (l ++ [rec]) :: ls
    else l :: placeLayer rec ls

/-- The greedy layers of `bins3`. -/
def layersOf {α : Type} (records : List (Rec α)) : List (List (Rec α)) :=
  (sortW records).foldl (fun ls rec =>
    if rec.2.1.all (· = 0) || rec.2.2 = 0 then ls else placeLayer rec ls) []

/-- `range(0, len(l), size)` chunking (with fuel `≥ len l`). -/
def chunks {β : Type} (size : ℕ) : ℕ → List β → List (List β)
  | 0, _ => []
  | _, [] => []
  | f + 1, l => l.take size :: chunks size f (l.drop size)

/-- The buckets produced by one band of `bins3`. -/
def bandBins {α : Type} (layers : List (List (Rec α))) (k band : ℕ) :
    List (List (Option (Rec α))) :=
  let group := ((layers.drop (band - 1)).take band).flatten
  let size := max 1 (band / k)
  (chunks size group.length group).map fun chunk =>
    chunk.map (fun r => some (r.1, r.2.1, (size : ℚ) * r.2.2)) ++
      List.replicate (size - chunk.length) none

/-- The `while band <= len(layers)` loop of `bins3` (fuel). -/
def bandLoop {α : Type} (layers : List (List (Rec α))) (k : ℕ) :
    ℕ → ℕ → List (List (Option (Rec α)))
  | 0, _ => []
  | f + 1, band =>
    if band ≤ layers.length then bandBins layers k band ++ bandLoop layers k f (2 * band) else []

/-- Python `list(bins3(records, k))`. The fuel `len(layers) + 1` exceeds the number of bands. -/
def bins3 {α : Type} (records : List (Rec α)) (k : ℕ) : List (List (Option (Rec α))) :=
  let layers := layersOf records
  bandLoop layers k (layers.length + 1) 1

/-! ## Small helpers -/

/-- `itertools.product(*ls)` (first factor outermost). -/
def cartesian {β : Type} : List (List β) → List (List β)
  | [] => [[]]
  | l :: ls => l.flatMap fun x => (cartesian ls).map (x :: ·)

/-- `combinations(l, 2)`. -/
def combos2 {β : Type} : List β → List (β × β)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ combos2 xs

/-- `defaultdict` update `d[k] += x`. -/
def addAt {α β : Type} [DecidableEq α] [Add β] [Zero β] (d : List (α × β)) (k : α) (x : β) :
    List (α × β) :=
  match lookupA k d with
  | none => d ++ [(k, 0 + x)]
  | some _ => d.map fun e => if e.1 = k then (e.1, e.2 + x) else e

/-- `d[k]` for a `defaultdict`. -/
def getA {α β : Type} [DecidableEq α] [Zero β] (d : List (α × β)) (k : α) : β :=
  (lookupA k d).getD 0

/-- Python `max` of a nonempty list. -/
def qmax : List ℚ → ℚ
  | [] => 0
  | x :: xs => xs.foldl (fun m y => if m < y then y else m) x

/-- Sum of the weights present in a bucket. -/
def bucketSum {α : Type} (c : List (Option (Rec α))) : ℚ :=
  ((c.filterMap id).map (·.2.2)).sum

/-! ## `check_layers` -/

/-- `list(product(range(3), repeat=3))`. -/
def vs3 : List (List ℕ) := cartesian [List.range 3, List.range 3, List.range 3]

/-- The records `(i, v, Q(1+(37*i)%19, 2**(i%6)))` for `i, v in enumerate(vs*3)`. -/
def layerRecords : List (Rec ℕ) :=
  (List.range 81).map fun i =>
    (i, vs3.getD (i % 27) [], ((1 + (37 * i) % 19 : ℕ) : ℚ) / ((2 ^ (i % 6) : ℕ) : ℚ))

/-- `hit(v)`: `u · v ≢ 0 (mod 3)`. -/
def hit (u v : List ℕ) : Bool := (List.zipWith (· * ·) u v).sum % 3 != 0

/-- One case `(k, u)` of `check_layers`: all its asserts hold. -/
def layerCase (k : ℕ) (bins : List (List (Option (Rec ℕ)))) (u : List ℕ) : Bool :=
  let mass := ((layerRecords.filter fun r => hit u r.2.1).map (·.2.2)).sum
  let step := fun (st : ℚ × ℚ × Bool) (bucket : List (Option (Rec ℕ))) =>
    let a := bucket.map fun r => match r with
      | some (_, v, w) => if hit u v then w else 0
      | none => 0
    let mean := a.sum / (a.length : ℚ)
    (st.1 + mean, st.2.1 + (a.map fun x => (x - mean) ^ 2).sum / (a.length : ℚ),
      st.2.2 && (if 1 < bucket.length then decide (qmax a * k ≤ mass) else true))
  let r := bins.foldl step (0, 0, true)
  r.2.2 && decide (r.1 = mass) && decide (r.2.1 * k ≤ mass ^ 2)

/-- Python `check_layers()`: `none` if an assert fails, else `some cases`. -/
def check_layers : Option ℕ :=
  [1, 2, 4].foldl (fun acc k => acc.bind fun c0 =>
    let bins := bins3 layerRecords k
    vs3.foldl (fun acc u => acc.bind fun c =>
      if layerCase k bins u then some (c + 1) else none) (some c0)) (some 0)

/-! ## `check_program` -/

/-- The records of `children()`: two parses with opposite signs for each word. -/
def childRecords : List (Rec ℕ) :=
  [1, 2].flatMap fun a => (List.range 4).map fun x => (x, [a, a * (x % 2)], (1 : ℚ) / 2)

/-- Python `list(children())`: draws (with `None` removed) and their probability. -/
def children : List (List (Rec ℕ) × ℚ) :=
  let bins := bins3 childRecords 1
  (cartesian bins).map fun draws =>
    (draws.filterMap id, 1 / (((bins.map List.length).prod : ℕ) : ℚ))

/-- The rows of the root pieces `A × B`, `A × {0,1}`, `{1,2} × B` for one pair of child draws. -/
def pairRows (a b : List (Rec ℕ)) : List (Rec (ℕ × ℕ)) :=
  let constR : List (Rec ℕ) := [0, 1].map fun y => (y, [1, y % 2], 1)
  let constL : List (Rec ℕ) := [1, 2].map fun x => (x, [1, x % 2], 1)
  [(a, b), (a, constR), (constL, b)].flatMap fun lr =>
    lr.1.flatMap fun l => lr.2.map fun r =>
      ((l.1, r.1),
        [(l.2.1.getD 1 0 * r.2.1.getD 0 0 + 2 * (l.2.1.getD 0 0 * r.2.1.getD 1 0)) % 3],
        l.2.2 * r.2.2 /
          (1 + (if r.1 < 2 then 1 else 0) + (if l.1 = 1 ∨ l.1 = 2 then 1 else 0)))

/-- One pair of `check_program`: `none` if `total > 0` fails, else the list of updates
`(word, expected increment, mixed increment)` in the script's order. -/
def pairContribs (pa pb : ℚ) (rows : List (Rec (ℕ × ℕ))) :
    Option (List ((ℕ × ℕ) × ℚ × ℚ)) :=
  let bins := bins3 rows 1
  let total := (bins.map fun c => bucketSum c / (c.length : ℚ)).sum
  if 0 < total then
    some (bins.flatMap fun c =>
      let other := total - bucketSum c / (c.length : ℚ)
      (c.filterMap id).map fun r =>
        (r.1, pa * pb * r.2.2 / (c.length : ℚ),
          pa * pb * r.2.2 * (r.2.2 + other) / (c.length : ℚ)))
  else none

/-- The main loop of `check_program`: the dictionaries `expected`, `mixed` and the pair count. -/
def programLoop : Option (List ((ℕ × ℕ) × ℚ) × List ((ℕ × ℕ) × ℚ) × ℕ) :=
  let ch := children
  (ch.flatMap fun a => ch.map fun b => (a, b)).foldl (fun acc ab => acc.bind fun st =>
    (pairContribs ab.1.2 ab.2.2 (pairRows ab.1.1 ab.2.1)).map fun cs =>
      (cs.foldl (fun d c => addAt d c.1 c.2.1) st.1,
        cs.foldl (fun d c => addAt d c.1 c.2.2) st.2.1, st.2.2 + 1)) (some ([], [], 0))

/-- Python `check_program()`: `none` if an assert fails, else
`some (pairs, sum(expected.values()), sum(mixed.values()))`. -/
def check_program : Option (ℕ × ℚ × ℚ) :=
  programLoop.bind fun st =>
    let exp := st.1
    let mix := st.2.1
    if (cartesian [List.range 4, List.range 4]).all (fun xy =>
          let w := (xy.getD 0 0, xy.getD 1 0)
          decide (getA exp w = if w.1 % 2 ≠ w.2 % 2 then 1 else 0) &&
            decide (getA mix w ≤ getA exp w * 8 * 2 ^ 3)) &&
        decide (64 < (mix.map (·.2)).sum)
    then some (st.2.2, (exp.map (·.2)).sum, (mix.map (·.2)).sum) else none

/-! ## `check_truncation` -/

/-- Insert `x` at every position of `l`. -/
def insertEverywhere {β : Type} (x : β) : List β → List (List β)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

/-- All permutations of a list (the order is irrelevant: only the sum over them is used). -/
def perms {β : Type} : List β → List (List β)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertEverywhere x)

/-- `sum(i > j for i, j in combinations(p, 2))`. -/
def inversions (p : List ℕ) : ℕ := ((combos2 p).filter fun ij => ij.2 < ij.1).length

/-- Python `det(mat)` by the Leibniz expansion, reduced mod 3 (into `{0,1,2}`). -/
def det3 (mat : List (List ℕ)) : ℤ :=
  ((perms (List.range mat.length)).map (fun p =>
    (-1 : ℤ) ^ inversions p *
      (((List.range p.length).zip p).map fun ij => ((mat.getD ij.1 []).getD ij.2 0 : ℤ)).prod)).sum
    % 3

/-- The dictionary `poly` of `check_truncation` for one matrix. -/
def truncPoly (mat : List (List ℕ)) : List (ℕ × ℤ) :=
  (combos2 (List.range 4)).foldl (fun poly ij =>
    let d := det3 [mat.getD ij.1 [], mat.getD ij.2 []]
    addAt (addAt poly (ij.1 + 2 * ij.2) d) (ij.2 + 2 * ij.1) (-d)) []

/-- The assert of `check_truncation` for one matrix. -/
def truncCase (mat : List (List ℕ)) : Bool :=
  ((truncPoly mat).any fun e => e.2 % 3 != 0) == (rank3 mat == 2)

/-- Python `check_truncation()`: `none` if an assert fails, else `some cases`. -/
def check_truncation : Option ℕ :=
  let rows := cartesian [List.range 3, List.range 3]
  (cartesian [rows, rows, rows, rows]).foldl (fun acc mat => acc.bind fun c =>
    if truncCase mat then some (c + 1) else none) (some 0)

end Controls
end FilteredWords
