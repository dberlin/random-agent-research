module

public import Thm9_Exact

/-! The one-forward-bit comparison in Theorem 10. After reading the prefix
of every row the decoder can either use the lookup parity or its product
with the parity of all final bits. These require complementary final probes.
The choice is private and happens after the prefix probes. -/

@[expose] public section
namespace SelectiveLookup.ReadPrice.LastBit
open Finset
noncomputable section

private def scan {P : Type} [DecidableEq P] (k : (P → Bool) → ProbeTree P) :
    List P → (P → Bool) → ProbeTree P
  | [], a => k a
  | p :: ps, a => .probe p (fun c => scan k ps (Function.update a p c))

private theorem scan_depth {P : Type} [DecidableEq P] {k : (P → Bool) → ProbeTree P}
    {t : ℕ} (hk : ∀ a, (k a).depth ≤ t) (ps : List P) (a : P → Bool) :
    (scan k ps a).depth ≤ ps.length + t := by
  induction ps generalizing a with
  | nil => simpa [scan] using hk a
  | cons p ps ih =>
    rw [scan, ProbeTree.depth, List.length_cons]
    have := max_le (ih (Function.update a p false)) (ih (Function.update a p true))
    omega

private theorem scan_eval {P : Type} [DecidableEq P] (k : (P → Bool) → ProbeTree P)
    (ps : List P) (a v : P → Bool) :
    (scan k ps a).eval v = (k (fun q => if q ∈ ps then v q else a q)).eval v := by
  induction ps generalizing a with
  | nil => simp [scan]
  | cons p ps ih =>
    rw [scan, ProbeTree.eval, ih]
    congr 2
    funext q
    by_cases h : q = p
    · subst q; simp
    · simp [h]

variable {b B : ℕ}

private def addr (j : Fin b) (a : Pos b B → Bool) (i : Fin B) (t : Bool) : Word b :=
  fun k => if k = j then t else a (i,k)

private def active (g : Table b) (j : Fin b) (a : Pos b B → Bool) (i : Fin B) : Bool :=
  g (addr j a i false) != g (addr j a i true)

private def factor (g : Table b) (j : Fin b) (a : Pos b B → Bool) (r : Bool)
    (i : Fin B) (t : Bool) : ℝ :=
  tableSign (g (addr j a i t)) * if r then tableSign t else 1

private theorem ignore (g : Table b) (j : Fin b) (a : Pos b B → Bool) (r : Bool)
    (i : Fin B) (h : active g j a i = r) (t : Bool) :
    factor g j a r i false = factor g j a r i t := by
  subst r
  cases t
  · rfl
  · unfold factor active
    cases g (addr j a i false) <;> cases g (addr j a i true) <;> norm_num [tableSign]

private def chooseSide (g : Table b) (j : Fin b) (a : Pos b B → Bool) : Bool :=
  decide (B / 2 < (univ.filter fun i => active g j a i = true).card)

private def rows (g : Table b) (j : Fin b) (a : Pos b B → Bool) : Finset (Fin B) :=
  univ.filter fun i => active g j a i ≠ chooseSide g j a

private theorem few (g : Table b) (j : Fin b) (a : Pos b B → Bool) :
    (rows g j a).card ≤ B / 2 := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => active g j a i = true)
  rw [card_univ, Fintype.card_fin] at h
  unfold rows chooseSide
  by_cases he : B / 2 < (univ.filter fun i => active g j a i = true).card
  · rw [decide_eq_true he]
    change (univ.filter fun i => ¬active g j a i = true).card ≤ B / 2
    omega
  · rw [decide_eq_false he]
    simpa using le_of_not_gt he

private def advise (j : Fin b) (x : Tuple b B) : Bool :=
  decide ((∏ i, tableSign (x i j)) < 0)

private def finish (g : Table b) (j : Fin b) (s : Bool) (a v : Pos b B → Bool) : Bool :=
  let r := chooseSide g j a
  decide (((∏ i, factor g j a r i (v (i,j))) * (if r then tableSign s else 1)) < 0)

private def lastProbes (g : Table b) (j : Fin b) (a : Pos b B → Bool) : List (Pos b B) :=
  (rows g j a).toList.map fun i => (i,j)

private def tail (g : Table b) (j : Fin b) (s : Bool) (a : Pos b B → Bool) : ProbeTree (Pos b B) :=
  listTree (finish g j s a) (lastProbes g j a) (fun _ => false)

private theorem tail_eval (g : Table b) (j : Fin b) (x : Tuple b B) (a : Pos b B → Bool)
    (ha : ∀ i k, k ≠ j → a (i,k) = x i k) :
    tableSign ((tail g j (advise j x) a).eval (bits x)) = lookupSign g x := by
  let v := fun p : Pos b B => if p ∈ lastProbes g j a then bits x p else false
  let r := chooseSide g j a
  have hp (i : Fin B) : factor g j a r i (v (i,j)) =
      tableSign (g (x i)) * if r then tableSign (x i j) else 1 := by
    have haddr : addr j a i (x i j) = x i := by
      funext k
      by_cases hk : k = j
      · simp [addr, hk]
      · simp [addr, hk, ha i k hk]
    have ht : factor g j a r i (v (i,j)) = factor g j a r i (x i j) := by
      unfold v
      split
      · rfl
      · rename_i hn
        apply ignore
        by_contra h
        exact hn (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,h⟩), rfl⟩)
    rw [ht, factor, haddr]
  have hs : tableSign (advise j x) = ∏ i, tableSign (x i j) := by
    apply tableSign_decide_eq
    rw [Finset.abs_prod]
    simp [abs_tableSign]
  have he : (∏ i, factor g j a r i (v (i,j))) * (if r then tableSign (advise j x) else 1) =
      lookupSign g x := by
    rw [prod_congr rfl (fun i _ => hp i), prod_mul_distrib, lookupSign, mul_assoc]
    cases hr : r
    · simp
    · simp only [ite_true, ← hs]
      cases advise j x <;> simp [tableSign]
  rw [tail, listTree_eval]
  change tableSign (decide (((∏ i, factor g j a r i (v (i,j))) *
    (if r then tableSign (advise j x) else 1)) < 0)) = _
  rw [he]
  exact tableSign_decide_eq (abs_prod_tableSign univ g x)

private def prefixProbes (j : Fin b) (B : ℕ) : List (Pos b B) :=
  ((univ : Finset (Fin B)) ×ˢ (univ.erase j)).toList

private def tree (g : Table b) (j : Fin b) (s : Bool) : ProbeTree (Pos b B) :=
  scan (tail g j s) (prefixProbes j B) (fun _ => false)

private theorem depth (g : Table b) (j : Fin b) (s : Bool) :
    (tree (B := B) g j s).depth ≤ B * b - (B + 1) / 2 := by
  have ht (a : Pos b B → Bool) : (tail g j s a).depth ≤ B / 2 := by
    rw [tail, listTree_depth, lastProbes, List.length_map, length_toList]
    exact few g j a
  apply (scan_depth ht _ _).trans
  rw [prefixProbes, length_toList, card_product, card_erase_of_mem (mem_univ _),
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, Nat.mul_sub, mul_one]
  have h := Nat.le_mul_of_pos_right B (Fin.pos j)
  omega

/-- Exact prediction using one advice bit and no feedback, with the private
probe budget reduced by the ceiling of half the number of rows. -/
theorem one_bit (b B : ℕ) (hb : 0 < b) :
    exactFwd b B (B * b - (B + 1) / 2) 0 ≤ 1 := by
  let j : Fin b := ⟨b - 1, by omega⟩
  refine Nat.sInf_le ?_
  refine ⟨.fwd (fun _ => .halt), (fun x => .send (advise j x) .halt),
    (fun g => .recv (fun s => ofProbeTree (tree g j s))), ⟨?_,?_,?_,?_,?_⟩, ?_⟩
  · simp [PubTree.fwdCost]
  · simp [PubTree.bwdCost]
  · intro x; exact .send .halt
  · intro g; exact .recv (fun _ => ofProbeTree_follows _)
  · intro g
    rw [DecProc.probeDepth, ofProbeTree_depth, ofProbeTree_depth]
    exact max_le (depth _ _ _) (depth _ _ _)
  · intro g x
    rw [runProto, ofProbeTree_run, tree, scan_eval]
    apply tail_eval
    intro i k hk
    simp [prefixProbes, hk, bits]

end
end SelectiveLookup.ReadPrice.LastBit
