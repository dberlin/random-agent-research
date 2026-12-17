import Std

/-!
A dense include/exclude DP. Its cells are indexed by residue and capped sum
of nonnegative integer increments. The last log cell is an overflow bucket.
The specification enumerates subsets; the implementation does not.
-/
namespace SquareSearch.DP

abbrev Item := Nat × Nat
abbrev Table := Array Nat

def includeItem (p t : Item) : Item := (t.1 * p.1, t.2 + p.2)

def products : List Item → List Item
  | [] => [(1,0)]
  | p :: ps => let ts := products ps; ts ++ ts.map (includeItem p)

theorem products_size (ps : List Item) : (products ps).length = 2^ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [products, ih, Nat.pow_succ, Nat.mul_two]

def cells (m L : Nat) := (L+1) * m

def index (m L : Nat) (t : Item) := (L+1) * (t.1 % m) + min L t.2

def decode (L i : Nat) : Item := (i / (L+1), i % (L+1))

theorem index_lt {m : Nat} (hm : 0 < m) (L : Nat) (t : Item) : index m L t < cells m L := by
  have h := Nat.mul_le_mul_left (L+1) (Nat.mod_lt t.1 hm)
  rw [Nat.mul_succ] at h
  unfold index cells; omega

theorem decode_index (m L : Nat) (t : Item) :
    decode L (index m L t) = (t.1 % m, min L t.2) := by
  have lt : min L t.2 < L+1 := by omega
  rw [decode, index, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt lt]

def stepIndex (m L : Nat) (p : Item) (i : Nat) := index m L (includeItem p (decode L i))

theorem step_exact (m L : Nat) (p t : Item) :
    stepIndex m L p (index m L t) = index m L (includeItem p t) := by
  rw [stepIndex, decode_index]
  simp only [index, includeItem, Nat.mod_mul_mod]
  have he : min L (min L t.2 + p.2) = min L (t.2 + p.2) := by omega
  rw [he]

def get (a : Table) (i : Nat) := a[i]?.getD 0

def bump (a : Table) (i c : Nat) : Table := a.modify i (· + c)

def weight (a : Table) (g : Nat → Nat) : Nat :=
  ((List.range a.size).map fun i => get a i * g i).sum

private theorem weight_bump {a : Table} {i : Nat} (hi : i < a.size) (c : Nat) (g : Nat → Nat) :
    weight (bump a i c) g = weight a g + c * g i := by
  have hg (j : Nat) : get (bump a i c) j = get a j + if i = j then c else 0 := by
    by_cases he : i = j
    · subst j; simp [get, bump, Array.getElem?_modify, Array.getElem?_eq_getElem hi]
    · simp [get, bump, Array.getElem?_modify, he]
  have aux (n : Nat) :
      ((List.range n).map fun j => get (bump a i c) j * g j).sum =
      ((List.range n).map fun j => get a j * g j).sum + if i < n then c * g i else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hg,
        Nat.add_mul]
      by_cases h : i = n
      · subst n; simp [Nat.add_assoc]
      · simp only [ite_eq_right h, Nat.zero_mul]; split <;> split <;> omega
  unfold weight
  rw [show (bump a i c).size = a.size from Array.size_modify, aux, ite_eq_left hi]

private theorem weight_empty (n : Nat) (g : Nat → Nat) : weight (Array.replicate n 0) g = 0 := by
  have hz (i : Nat) : get (Array.replicate n 0) i = 0 := by
    simp only [get, Array.getElem?_replicate]; split <;> rfl
  simp only [weight, hz, Nat.zero_mul, Array.size_replicate]
  clear hz
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; rfl

/-- Iterate over the immutable input, not the updated counts. This matters
when an item has zero increment or multiplication collides modulo `m`. -/
def push (a : Table) (f : Nat → Nat) (b : Table) (is : List Nat) :=
  is.foldl (fun acc i => bump acc (f i) (get a i)) b

private theorem push_spec (a : Table) (f : Nat → Nat) (b : Table) (is : List Nat)
    (hf : ∀ i, f i < b.size) (g : Nat → Nat) :
    (push a f b is).size = b.size ∧ weight (push a f b is) g = weight b g +
      (is.map fun i => get a i * g (f i)).sum := by
  induction is generalizing b with
  | nil => simp [push]
  | cons i is ih =>
    let u := bump b (f i) (get a i)
    have hs : u.size = b.size := Array.size_modify
    obtain ⟨hn, he⟩ := ih u (by rw [hs]; exact hf)
    change (push a f u is).size = _ ∧ weight (push a f u is) g = _
    exact ⟨hn.trans hs, by rw [he, show weight u g = _ from weight_bump (hf i) (get a i) g,
      List.map_cons, List.sum_cons, Nat.add_assoc]⟩

def table (m L : Nat) : List Item → Table
  | [] => bump (Array.replicate (cells m L) 0) (index m L (1,0)) 1
  | p :: ps =>
    let a := table m L ps
    push a (stepIndex m L p) a (List.range a.size)

/-- Every test of the two coordinates is counted with multiplicity, including
noninvertible prime residues. No numerical log hypothesis enters this identity. -/
theorem table_spec {m : Nat} (hm : 0 < m) (L : Nat) (ps : List Item) :
    (table m L ps).size = cells m L ∧ ∀ g : Nat → Nat,
    weight (table m L ps) g = ((products ps).map fun t => g (index m L t)).sum := by
  induction ps with
  | nil =>
    have hi : index m L (1,0) < (Array.replicate (cells m L) 0).size := by
      rw [Array.size_replicate]; exact index_lt hm _ _
    refine ⟨by simp [table, bump], fun g => ?_⟩
    rw [table, weight_bump hi, weight_empty]; simp [products]
  | cons p ps ih =>
    let a := table m L ps
    have hf (i : Nat) : stepIndex m L p i < a.size := by
      rw [show a.size = _ from ih.1]; exact index_lt hm _ _
    have h := push_spec a _ a (List.range a.size) hf
    refine ⟨(h (fun _ => 0)).1.trans ih.1, fun g => ?_⟩
    rw [table, (h g).2, products, List.map_append, List.sum_append]
    change weight a g + weight a (fun i => g (stepIndex m L p i)) = _
    rw [ih.2 g, ih.2 (fun i => g (stepIndex m L p i))]
    simp only [List.map_map, Function.comp_def, step_exact]

theorem weighted_count {m : Nat} (hm : 0 < m) (L : Nat) (ps : List Item) (g : Item → Nat) :
    weight (table m L ps) (fun i => g (decode L i)) =
      ((products ps).map fun t => g (t.1 % m, min L t.2)).sum := by
  rw [(table_spec hm _ _).2]; simp only [decode_index]

def count (m L : Nat) (ps : List Item) (test : Nat → Nat → Bool) :=
  weight (table m L ps) fun i =>
    let t := decode L i
    if t.2 < L ∧ test t.1 t.2 then 1 else 0

theorem count_spec {m : Nat} (hm : 0 < m) (L : Nat) (ps : List Item) (test : Nat → Nat → Bool) :
    count m L ps test = ((products ps).filter fun t => decide (t.2 < L) && test (t.1 % m) t.2).length := by
  unfold count
  rw [(table_spec hm _ _).2]
  generalize products ps = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ih, decode_index, List.filter_cons]
    by_cases h : t.2 < L
    · cases ht : test (t.1 % m) t.2 <;> simp [Nat.min_eq_right (Nat.le_of_lt h), h, ht, Nat.add_comm]
    · simp [Nat.min_eq_left (Nat.le_of_not_lt h), h]

/-- Exact lookup at a valid cell. -/
theorem cell_count {m : Nat} (hm : 0 < m) (L : Nat) (ps : List Item) {i : Nat} (hi : i < cells m L) :
    get (table m L ps) i = ((products ps).filter fun t => decide (index m L t = i)).length := by
  let a := table m L ps
  have hn : i < a.size := by rw [show a.size = _ from (table_spec hm L ps).1]; exact hi
  have eval (n : Nat) : ((List.range n).map fun j => get a j * (if j = i then 1 else 0)).sum =
      if i < n then get a i else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      by_cases he : n = i
      · subst n; simp
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_eq_right he,
          Nat.mul_zero, Nat.add_zero]; split <;> split <;> omega
  have h : weight a (fun j => if j = i then 1 else 0) = get a i := (eval _).trans (ite_eq_left hn)
  rw [← h, (table_spec hm L ps).2]
  generalize products ps = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases he : index m L t = i <;> simp [he, Nat.add_comm]

theorem cell_bound {m : Nat} (hm : 0 < m) (L : Nat) (ps : List Item) {i : Nat} (hi : i < cells m L) :
    get (table m L ps) i ≤ 2^ps.length := by
  rw [cell_count hm L ps hi, ← products_size]
  exact List.length_filter_le _ _

/-- Row-update visits plus initialization and a final scan, excluding the
arithmetic cost of a visit. The mesh must absorb the projection modulus M. -/
def visits (m L : Nat) (ps : List Item) := (ps.length + 2) * cells m L

theorem visits_bound (ps : List Item) {M P L X W H : Nat}
    (mesh : L * M ≤ H * (1 + X / W)) (positive : 1 ≤ L) :
    visits (M*P) L ps ≤ ((ps.length + 2) * P * (2*H)) * (1 + X / W) := by
  have h : (L+1) * M ≤ (2*H) * (1 + X / W) := by
    have hm := Nat.mul_le_mul_right M positive
    rw [Nat.one_mul] at hm
    rw [Nat.succ_mul, Nat.mul_assoc 2]; omega
  calc
    _ = ((ps.length + 2) * P) * ((L+1) * M) := by unfold visits cells; grind
    _ ≤ ((ps.length + 2) * P) * (2*H * (1 + X / W)) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [Nat.mul_assoc ((ps.length + 2) * P)]

#guard count 6 10 [(2,1),(3,2),(5,2)] (fun r j => decide (r = 0 ∧ j < 5)) == 1
#guard count 2 1 [(2,0),(3,0),(5,0)] (fun r _ => r == 0) == 4
#print axioms count_spec
#print axioms cell_bound
#print axioms visits_bound
end SquareSearch.DP
