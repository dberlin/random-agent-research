module
public import PathBranch
public import PathSizes
public import PathCircuit

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead
open Finset
variable {N : ℕ} {l : List ℕ}

private def slice (d a w : ℕ) := (range w).image fun j => d+(a+j)

private theorem slice_card (d a w : ℕ) : (slice d a w).card ≤ w :=
  card_image_le.trans_eq (card_range _)

private theorem agree_field {d a w : ℕ} {x y : Tape}
    (h : ∀ i ∈ slice d a w, x i = y i) :
    readField (fun i => x (d+i)) a w = readField (fun i => y (d+i)) a w :=
  readField_congr fun j hj => h _ (mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩)

/-- The test on the decoded address may itself inspect the rank of the next
    pattern. Its support must be fixed independently of the address. -/
private theorem follow (large : 16 ≤ depth N) (v : Valid N) (fit : Fits N l)
    (p : Place N l) (d : ℕ) (S : Finset ℕ) (cap : S.card ≤ groups N-labels N)
    (P : ℕ → Tape → Prop) (localP : ∀ z x y, (∀ i ∈ S, x i = y i) → (P z x ↔ P z y)) :
    Traces (2064 * Nat.log 2 N) l.length
      (fun x => P (decode v l p (fun i => x (d+i))).2 x) := by
  induction l generalizing d S P with
  | nil =>
    apply Traces.seed
    refine ⟨insert d S, (card_insert_le _ _).trans ((Nat.add_le_add_right cap 1).trans
      (seed_charge large)), ?_⟩
    intro x y eq
    have e := eq d (mem_insert_self _ _)
    simp only [decode, Nat.add_zero, e]
    exact localP _ x y (fun i hi => eq i (mem_insert_of_mem hi))
  | cons t l ih =>
    let s := start N t l p.1
    let u := 2*t+23
    let h := u*groups N
    let k := groups N-labels N
    let w := weightBits (bits N) l
    let r := s+h
    let a := s+(h+k)
    let b := s+u*p.2.val
    let field (x : Tape) := readField (fun i => x (d+i))
    let test (bit : Bool) (z : ℕ) (x : Tape) := halfBit v p.2 z (field x r k) = bit
    let prev (x : Tape) := (decode v l p.1 (fun i => x (d+block N t l+i))).2
    let Q (bit : Bool) (x : Tape) := test bit (prev x) x
    let R (bit : Bool) (x : Tape) := P (finish t l p.2 (field x a w) (field x b u) bit) x
    have old (bit : Bool) : Traces (2064 * Nat.log 2 N) l.length (Q bit) := by
      apply ih fit.tail.1 p.1 (d+block N t l) (slice d r k) (slice_card _ _ _) (test bit)
      intro z x y eq
      have f : field x r k = field y r k := agree_field eq
      unfold test; rw [f]
    have step (bit : Bool) : SmallTest (2064 * Nat.log 2 N) (R bit) := by
      refine ⟨slice d a w ∪ S ∪ slice d b u, ?_, ?_⟩
      · exact (card_union_le _ _).trans ((Nat.add_le_add
          ((card_union_le _ _).trans (Nat.add_le_add (slice_card _ _ _) cap))
          (slice_card _ _ _)).trans (edge_charge large fit))
      · intro x y eq
        have f : field x a w = field y a w := agree_field fun i hi =>
          eq i (mem_union_left _ (mem_union_left _ hi))
        have g : field x b u = field y b u := agree_field fun i hi => eq i (mem_union_right _ hi)
        unfold R; rw [f,g]
        exact localP _ x y (fun i hi => eq i (mem_union_left _ (mem_union_right _ hi)))
    refine Traces.split old step ?_ ?_
    · intro x
      have shifted : (fun i => x (d+(block N t l+i))) = (fun i => x (d+block N t l+i)) := by
        funext i; rw [Nat.add_assoc]
      rw [decode, shifted]
      change R (halfBit v p.2 (prev x) (field x r k)) x ↔ _
      constructor
      · exact fun hx => ⟨_, rfl, hx⟩
      · rintro ⟨bit,hbit,ok⟩
        rw [show halfBit v p.2 (prev x) (field x r k) = bit from hbit]
        exact ok
    · intro x i j hi hj
      exact Eq.trans (Eq.symm hi) hj

/-- Any Boolean question about one address has an unambiguous representation.
    The predicate is fixed, not supplied as additional index bits. -/
theorem address_traces (large : 16 ≤ depth N) (j : Fin (groups N ^ (plan N).length))
    (P : ℕ → Prop) : Traces (2064 * Nat.log 2 N) (plan N).length
      (fun x => P (decode (valid large) (plan N) (position N (plan N) j) x).2) := by
  obtain ⟨_,_,_,_,_,total,_⟩ := plan_spec large
  simpa only [Nat.zero_add] using follow large (valid large) (l:=plan N) total.le
    (position N (plan N) j) 0 ∅ (by simp) (fun z _ => P z) (fun _ _ _ _ => Iff.rfl)

/-- A fixed question about one literal of the numerical list. The circuit is
    nonuniform, with input negations, and its two ports copy the same answer. -/
theorem parallel_access (large : 16 ≤ depth N) (j : Fin (groups N ^ (plan N).length))
    (P : ℕ → Prop) :
    ∃ w ≤ N^2066, ∃ f : Cube (Fin (indexBits N (plan N)) × Bool) → Bool → Prop,
      Circuit w 3 f ∧ ∀ b : Fin (indexBits N (plan N)) → Bool, ∀ s,
        f (literals b) s ↔ P (emitTerm N large (bitIndex N (plan N) b)).2.1[j.val] := by
  obtain ⟨f,gate,spec⟩ := (address_traces large j P).circuit (indexBits N (plan N))
  refine ⟨_, circuit_charge large, f, gate, ?_⟩
  intro b s
  rw [spec]
  change P (literal large j b).2 ↔ _
  rw [(local_access large j).2.2.2 b]

#check parallel_access
#print axioms parallel_access
#check address_traces
#print axioms address_traces
end PartialComposition.Secret.Linear.LocalRead
