module

public import PayloadGatesTable
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace AdaptiveMCSP
open Finset

variable {D I : Type} {S : Bank D} {Y u G L h t X r : ℕ}

/-- The low `u` bits distinguish all valid addresses, including when `Y` is
not a power of two. -/
def selectorBinaryCode (width : Y ≤ 2 ^ u) : Fin Y ↪ (Fin u → Bool) where
  toFun y i := y.val.testBit i.val
  inj' := by
    intro a b hab
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < u
    · exact congrFun hab ⟨i, hi⟩
    · have bound := width.trans (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
      rw [Nat.testBit_lt_two_pow (a.isLt.trans_le bound),
        Nat.testBit_lt_two_pow (b.isLt.trans_le bound)]

/-- Decode the address only once for a whole family of fixed Boolean tables.
Each output ORs the matching indicators, wiring false for entries not selected.
The charge includes all literal negations. -/
theorem binaryLookup_cost [Fintype I] (addr : Fin Y ↪ (Fin u → Bool))
    (y : D → Fin Y) (table : I → Fin Y → Bool)
    (hz : (fun _ => false) ∈ S) (ho : (fun _ => true) ∈ S)
    (hy : ∀ i, (fun x => addr (y x) i) ∈ S) :
    Cost S (Y * (2 * u) + Fintype.card I * (Y - 1))
      (Set.range (fun i x => table i (y x))) := by
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · apply Cost.free
    rintro _ ⟨i, rfl⟩
    have e : (fun x => table i (y x)) = (fun _ => false) := funext fun x => Fin.elim0 (y x)
    exact (congrArg (fun w => w ∈ S) e).mpr hz
  let dec (k : Fin Y) : Wire D := fun x => decide (y x = k)
  have hd := Cost.all dec (fun k => decode_cost addr y k ho hy)
  rw [Fintype.card_fin] at hd
  apply hd.keep.trans
  intro U sub
  let f (i : I) (k : Fin Y) : Wire D := fun x => dec k x && table i k
  have hf (i : I) (k : Fin Y) : f i k ∈ U := by
    cases e : table i k
    · simpa [f, e] using sub (Or.inl hz)
    · simpa [f, e] using sub (Or.inr (Set.mem_range_self k))
  obtain ⟨V, build, rows⟩ := orRows_exact f (by simpa using hY) hf
  rw [Fintype.card_fin] at build
  refine ⟨_, le_rfl, V, build.builds, Set.range_subset_iff.mpr fun i => rows ⟨i, ?_⟩⟩
  ext x
  simp [payloadOr, f, dec]

/-- Supply both families required by `payloadTable_cost` for an arbitrary
fixed selector. No row index occurs in this cost. -/
theorem selectorLookup_cost (s : ColumnSelector G L h Y) (y : D → Fin Y)
    (addr : Fin Y ↪ (Fin u → Bool)) (code : Fin L ↪ (Fin t → Bool))
    (hz : (fun _ => false) ∈ S) (ho : (fun _ => true) ∈ S)
    (hy : ∀ i, (fun x => addr (y x) i) ∈ S) :
    Cost S (Y * (2 * u) + G * (t + h) * (Y - 1))
      (Set.range (fun p : Fin G × Fin t => fun x => code (s (y x) p.1).1 p.2) ∪
       Set.range (fun p : Fin G × Fin h => fun x => (s (y x) p.1).2 p.2)) := by
  let table : (Fin G × Fin t) ⊕ (Fin G × Fin h) → Fin Y → Bool :=
    Sum.elim (fun p k => code (s k p.1).1 p.2) (fun p k => (s k p.1).2 p.2)
  have lookup := binaryLookup_cost addr y table hz ho hy
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← Nat.mul_add] at lookup
  apply lookup.mono Set.Subset.rfl le_rfl
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · exact ⟨Sum.inl p, rfl⟩
  · exact ⟨Sum.inr p, rfl⟩

/-- Compose the paid selector lookup on ordinary binary address bits with
payload evaluation. Only the window and the constants are needed besides `y`. -/
theorem payloadTable_lookup_cost (P : Type) {U : Bank (Address X Y P)}
    (b : Fin (X + G * r) → Bool) (s : ColumnSelector G L h Y) (A : ColumnPayload G L r h)
    (code : Fin L ↪ (Fin t → Bool)) (hl : 0 < L) (width : Y ≤ 2 ^ u)
    (hz : (fun _ => false) ∈ U) (ho : (fun _ => true) ∈ U)
    (hy : ∀ i : Fin u, (fun x => x.1.2.val.testBit i.val) ∈ U)
    (hb : ∀ i, (fun x => b (windowIndex x.1.1 i)) ∈ U) :
    Cost U (Y * (2 * u) + G * (t + h) * (Y - 1) +
      (G * ((2 ^ h - 1) * 4) + G * L * (2 * t) + G * (L * 2 ^ h) +
        G * r * (L - 1) + 5 * (G * r))) {payloadTable P b s A} := by
  apply (selectorLookup_cost s (fun x : Address X Y P => x.1.2)
    (selectorBinaryCode width) code hz ho hy).keep.trans
  exact payloadTable_cost P b s A code hl (Or.inl hz) (Or.inl ho)
    (fun g i => Or.inr (Or.inl (Set.mem_range_self (g, i))))
    (fun g i => Or.inr (Or.inr (Set.mem_range_self (g, i)))) (fun i => Or.inl (hb i))

#check binaryLookup_cost
#check selectorLookup_cost
#check payloadTable_lookup_cost
#print axioms binaryLookup_cost
#print axioms selectorLookup_cost
#print axioms payloadTable_lookup_cost

end AdaptiveMCSP
