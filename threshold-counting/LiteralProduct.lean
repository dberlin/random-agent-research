module

public import RationalProduct
public import RationalSupport

@[expose] public section

namespace ThresholdCounting.ProductPanel.Literal

variable {I U : Type} {A : I → Type} {d : ℕ}

/-- The word and row keys use the same fixed-width bit strings at each coordinate.
No comparison oracle for the alphabet is used by the scan. -/
structure Coding (A : I → Type) where
  width : I → ℕ
  code : ∀ i, A i → List Bool
  size : ∀ i a, (code i a).length = width i
  inj : ∀ i, Function.Injective (code i)

/-- One-hot storage works for every explicit alphabet, including singletons. -/
def oneHot [∀ i, DecidableEq (A i)] (letters : ∀ i, Roster (A i)) : Coding A where
  width i := (letters i).items.length
  code i a := (letters i).items.map fun b => decide (a = b)
  size _ _ := List.length_map _
  inj i := by
    intro a b h
    have e := List.map_inj_left.mp h a ((letters i).all a)
    simpa [eq_comm] using e.symm

abbrev Key (A : I → Type) (s : Finset I) := ∀ i : s, A i
abbrev Row (A : I → Type) (s : Finset I) := Key A s × (ℚ × ℚ)

/-- The two orders are actual lists, including the unique empty key at arity zero. -/
structure Table (A : I → Type) (d : ℕ) where
  scope : Finset I
  arity : scope.card ≤ d
  coords : Order scope
  keys : Order (Key A scope)
  entry : Key A scope → ℚ × ℚ
  bound : ∀ k, ‖phaseValue (entry k)‖ ≤ 1

variable {s : Finset I}

def Table.rows (t : Table A d) : List (Row A t.scope) :=
  t.keys.items.map fun k => (k, t.entry k)

def restrictKey (s : Finset I) (x : Word A) : Key A s := fun i => x i

/-- A full comparison (no early termination at the first different bit). -/
def sameBits : List Bool → List Bool → Bool
  | [], [] => true
  | a :: u, b :: v => sameBits u v && (a == b)
  | _, _ => false

lemma sameBits_iff (u v : List Bool) : sameBits u v = true ↔ u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [sameBits]
  | cons a u ih => cases v <;> simp [sameBits, ih, and_comm]

def sameKey (c : Coding A) (x : Word A) (k : Key A s) : List s → Bool
  | [] => true
  | i :: is => sameKey c x k is && sameBits (c.code i (x i)) (c.code i (k i))

lemma sameKey_iff (c : Coding A) (x : Word A) (k : Key A s) (o : Order s) :
    sameKey c x k o.items = true ↔ k = restrictKey s x := by
  have aux (l : List s) : sameKey c x k l = true ↔ ∀ i ∈ l, x i.val = k i := by
    induction l with
    | nil => simp [sameKey]
    | cons i l ih => simp [sameKey, ih, sameBits_iff, (c.inj i).eq_iff, and_comm]
  rw [aux]
  exact ⟨fun h => funext fun i => (h i (o.all i)).symm, by rintro rfl i _; rfl⟩

/-- Per coordinate: fetch the addressed slice (address width supplied by the
word layout), read both strings, compare and combine the bits. -/
def keyWork (c : Coding A) (addr : ℕ) (o : Order s) : ℕ :=
  (o.items.map fun i : s => addr + 4 * c.width i.val + 2).sum

/-- Read two bits, compare, and accumulate. The end marker is charged separately. -/
def bitSteps : List Bool → List Bool → ℕ
  | _ :: u, _ :: v => 4 + bitSteps u v
  | _, _ => 1

lemma bitSteps_eq (u v : List Bool) (h : u.length = v.length) :
    bitSteps u v = 4 * u.length + 1 := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [bitSteps]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      rw [bitSteps, ih v (Nat.succ.inj h), List.length_cons]
      omega

def keySteps (c : Coding A) (addr : ℕ) (x : Word A) (k : Key A s) : List s → ℕ
  | [] => 0
  | i :: is => (addr + bitSteps (c.code i (x i)) (c.code i (k i)) + 1) +
      keySteps c addr x k is

lemma keySteps_eq (c : Coding A) (addr : ℕ) (x : Word A) (k : Key A s) (o : Order s) :
    keySteps c addr x k o.items = keyWork c addr o := by
  unfold keyWork
  induction o.items with
  | nil => rfl
  | cons i is ih =>
    rw [keySteps, ih, bitSteps_eq _ _ ((c.size i (x i)).trans (c.size i (k i)).symm),
      c.size, List.map_cons, List.sum_cons]
    omega

/-- Binary magnitudes of numerator and denominator, plus a sign. -/
def fractionBits (q : ℚ) : ℕ := (Nat.log 2 q.den + 1) + (Nat.log 2 q.num.natAbs + 1) + 1

def payload (z : ℚ × ℚ) := fractionBits z.1 + fractionBits z.2

/-- Sequential rows: charge the payload even on a miss (skip rather than copy).
The terminal tag is read only on exhausting the input. -/
def scan (c : Coding A) (addr : ℕ) (o : Order s) (x : Word A) :
    List (Row A s) → (ℚ × ℚ) × ℕ
  | [] => ((0, 0), 1)
  | (k, z) :: rs =>
    let work := 1 + keySteps c addr x k o.items + payload z
    if sameKey c x k o.items then (z, work) else
      let tail := scan c addr o x rs
      (tail.1, work + tail.2)

def scanBudget (c : Coding A) (addr : ℕ) (o : Order s) (rs : List (Row A s)) :=
  1 + rs.length * (1 + keyWork c addr o) + (rs.map fun r => payload r.2).sum

theorem scan_le (c : Coding A) (addr : ℕ) (o : Order s) (x : Word A) (rs : List (Row A s)) :
    (scan c addr o x rs).2 ≤ scanBudget c addr o rs := by
  induction rs with
  | nil => simp [scan, scanBudget]
  | cons r rs ih =>
    obtain ⟨k,z⟩ := r
    simp only [scanBudget, List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons] at ih ⊢
    simp only [scan, keySteps_eq c addr x k o]
    split <;> dsimp only <;> omega

lemma scan_hit (c : Coding A) (addr : ℕ) (o : Order s) (x : Word A)
    (f : Key A s → ℚ × ℚ) (ks : List (Key A s)) (h : restrictKey s x ∈ ks) :
    (scan c addr o x (ks.map fun k => (k, f k))).1 = f (restrictKey s x) := by
  induction ks with
  | nil => simp at h
  | cons k ks ih =>
    simp only [List.map_cons, scan]
    split
    · rename_i hit
      exact congrArg f ((sameKey_iff c x k o).mp hit)
    · rename_i miss
      have ne := mt (sameKey_iff c x k o).mpr miss
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ne))

def Table.lookup (t : Table A d) (c : Coding A) (addr : ℕ) (x : Word A) :=
  scan c addr t.coords x t.rows

theorem Table.lookup_spec (t : Table A d) (c : Coding A) (addr : ℕ) (x : Word A) :
    (t.lookup c addr x).1 = t.entry (restrictKey t.scope x) ∧
    (t.lookup c addr x).2 ≤ scanBudget c addr t.coords t.rows :=
  ⟨scan_hit c addr t.coords x t.entry t.keys.items (t.keys.all _), scan_le ..⟩

def Table.factor (t : Table A d) (c : Coding A) (addr : ℕ) : RationalFactor A :=
  ⟨t.scope, fun x => (t.lookup c addr x).1⟩

theorem Table.factor_valid (t : Table A d) (c : Coding A) (addr : ℕ) :
    (t.factor c addr).Valid d := by
  refine ⟨t.arity, fun x => ?_, fun x y h => ?_⟩
  · change ‖phaseValue (t.lookup c addr x).1‖ ≤ 1
    rw [(t.lookup_spec c addr x).1]; exact t.bound _
  · change (t.lookup c addr x).1 = (t.lookup c addr y).1
    rw [(t.lookup_spec c addr x).1, (t.lookup_spec c addr y).1]
    exact congrArg t.entry (funext fun i => h i i.property)

abbrev Product (A : I → Type) (d : ℕ) := List (Table A d)

def convert (c : Coding A) (addr : ℕ) (l : Product A d) : Test A :=
  l.map fun t => t.factor c addr

theorem convert_spec (c : Coding A) (addr : ℕ) (l : Product A d) :
    Valid (convert c addr l) d ∧ (convert c addr l).map RationalFactor.scope = l.map Table.scope := by
  constructor
  · intro t ht
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
    exact r.factor_valid c addr
  · rw [convert, List.map_map]; rfl

noncomputable def productValue (l : Product A d) (x : Word A) : ℂ :=
  (l.map fun t => phaseValue (t.entry (restrictKey t.scope x))).prod

theorem convert_value (c : Coding A) (addr : ℕ) (l : Product A d) (x : Word A) :
    value (convert c addr l) x = productValue l x := by
  induction l with
  | nil => simp [convert, productValue]
  | cons t l ih =>
    change value (t.factor c addr :: convert c addr l) x = _
    rw [value_cons, ih]
    simp only [Table.factor, (t.lookup_spec c addr x).1, productValue, List.map_cons, List.prod_cons]

variable [DecidableEq I] [∀ i, DecidableEq (A i)]

theorem literal_compression [Fintype I] [∀ i, Fintype (A i)] [Fintype U] [Nonempty U]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (hw : ∀ i a, 0 ≤ (w i a : ℝ)) (total : ∀ i, ∑ a, (w i a : ℝ) = 1)
    (ρ : ℚ) (hp : 0 < ρ) (us : Roster U) (tests : U → Product A d)
    (c : Coding A) (addr : ℕ) :
    let D := (supported w letters order d ρ hp us (fun u => convert c addr (tests u))).1
    let μ := law (fun i a => (w i a : ℝ))
    0 < count order.items.length us.items.length ρ ∧
    count order.items.length us.items.length ρ = trials I U ρ ∧
    (∀ j, 0 < μ (D j)) ∧ ∀ u, ‖mix (uniform _) (fun j => productValue (tests u) (D j)) -
      mix μ (productValue (tests u))‖ ≤ (ρ : ℝ) := by
  refine ⟨count_pos (roster_pos us) hp, count_eq order us ρ, ?_⟩
  have h := supported_compression w letters order hw total d ρ hp us
    (fun u => convert c addr (tests u)) (fun u => (convert_spec c addr (tests u)).1)
  exact ⟨h.1, fun u => by simpa only [← funext (convert_value c addr (tests u))] using h.2 u⟩

#print axioms oneHot
#print axioms sameBits_iff
#print axioms sameKey_iff
#print axioms bitSteps_eq
#print axioms keySteps_eq
#print axioms scan_le
#print axioms scan_hit
#print axioms Table.lookup_spec
#print axioms Table.factor_valid
#print axioms convert_spec
#print axioms convert_value
#print axioms literal_compression

end ThresholdCounting.ProductPanel.Literal
