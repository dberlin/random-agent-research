module

public import PayloadGatesTable

@[expose] public section
namespace AdaptiveMCSP
open Finset

variable {D I : Type} {S : Bank D} {G L r h w b u_G t N : ℕ}

/-!
# Lemma 3a Single-OR-Bank Gate Budget

Formalizes the circuit cost decomposition in Section 3.1 ("Costs") of `Paper.typ`:
1. `firstOccurrence_route_cost`: routing the first occurrence of each group `g : Fin G`
   across `w * b` walk slots (active flag, binary column code, `h`-bit mask, and `r`-bit
   window slice) costs
   `G * (w * b) * (2 * u_G + 2 * t + 2 * h + 3) + 2 * (G * r * (w * b))` gates.
2. `walkRowVector_or_exact` & `walkPayload_cost`: evaluating the XOR over all active
   groups `g : Fin G` of `⟨win g, row_parity g⟩ mod 2` for any payload
   `A : ColumnPayload G L r h` uses **only one** bank of `G * r * (L - 1)` OR gates
   plus `G * ((2 ^ h - 1) * 4) + G * L * (2 * t) + G * (L * 2 ^ h) + 6 * (G * r)` gates
   — never multiplying `G * r * (L - 1)` by `w` or `b`.
3. `lemma3a_walk_payload_cost`: composes both stages and proves equality with the direct
   first-occurrence walk evaluation `firstOccWalkEval`.
-/

/-- Combine `Fintype.card I` independent sub-banks, each costing at most `n` gates. -/
private theorem Cost.iUnion [Fintype I] {n : ℕ} (F : I → Bank D) (h : ∀ i, Cost S n (F i)) :
    Cost S (Fintype.card I * n) (⋃ i, F i) := by
  classical
  have aux (u : Finset I) : Cost S (u.card * n) (⋃ i ∈ u, F i) := by
    induction u using Finset.induction_on with
    | empty => exact .free (by simp)
    | @insert i u hi ih =>
      rw [card_insert_of_notMem hi, Nat.succ_mul]
      exact (ih.join (h i)).mono Set.Subset.rfl le_rfl (by simp [Set.union_comm])
  simpa using aux univ

/-! ### Section 1: First-occurrence routing across `w * b` slots -/

/-- Indicator that slot `i` names group `g`. -/
def slotMatch (grp : Fin N → D → Fin G) (g : Fin G) (i : Fin N) : Wire D :=
  fun x => decide (grp i x = g)

/-- Indicator that some slot strictly before `k` names group `g`. -/
def seenBefore (grp : Fin N → D → Fin G) (g : Fin G) (k : ℕ) : Wire D :=
  fun x => decide (∃ i : Fin N, i.val < k ∧ grp i x = g)

/-- Indicator that slot `i` is the first slot naming group `g`. -/
def isFirstOcc (grp : Fin N → D → Fin G) (g : Fin G) (i : Fin N) : Wire D :=
  fun x => slotMatch grp g i x && !(seenBefore grp g i.val x)

/-- Indicator that group `g` is named by at least one slot. -/
def firstOccActive (grp : Fin N → D → Fin G) (g : Fin G) : Wire D :=
  fun x => decide (∃ i : Fin N, grp i x = g)

/-- Route a per-slot wire `v : Fin N → Wire D` from the first slot naming group `g`
(or `false` if group `g` is unselected). -/
def routeFirst (grp : Fin N → D → Fin G) (v : Fin N → Wire D) (g : Fin G) : Wire D :=
  fun x => decide (∃ i : Fin N, isFirstOcc grp g i x = true ∧ v i x = true)

private theorem seenBefore_zero (grp : Fin N → D → Fin G) (g : Fin G) :
    seenBefore grp g 0 = fun _ => false := by
  funext x
  simp [seenBefore]

private theorem seenBefore_succ (grp : Fin N → D → Fin G) (g : Fin G) {k : ℕ} (hk : k < N) :
    seenBefore grp g (k + 1) =
      fun x => seenBefore grp g k x || slotMatch grp g ⟨k, hk⟩ x := by
  funext x
  simp only [seenBefore, slotMatch]
  rw [← Bool.decide_or, decide_eq_decide]
  constructor
  · rintro ⟨i, hi, hg⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · exact Or.inl ⟨i, hlt, hg⟩
    · exact Or.inr (by rwa [show i = ⟨k, hk⟩ from Fin.ext heq] at hg)
  · rintro (⟨i, hi, hg⟩ | hg)
    · exact ⟨i, Nat.lt_succ_of_lt hi, hg⟩
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hg⟩

private theorem seenBefore_all (grp : Fin N → D → Fin G) (g : Fin G) :
    seenBefore grp g N = firstOccActive grp g := by
  funext x
  simp [seenBefore, firstOccActive]

/-- Compute `firstOccActive grp g` and all `isFirstOcc grp g i` for one group `g`. -/
private theorem firstOcc_group_cost (gCode : Fin G ↪ (Fin u_G → Bool))
    (grp : Fin N → D → Fin G) (g : Fin G)
    (hz : (fun _ => false) ∈ S) (ho : (fun _ => true) ∈ S)
    (hgrp : ∀ i j, (fun x => gCode (grp i x) j) ∈ S) :
    Cost S (N * (2 * u_G + 3))
      ({firstOccActive grp g} ∪ Set.range (isFirstOcc grp g)) := by
  have hm : Cost S (N * (2 * u_G)) (Set.range (slotMatch grp g)) := by
    simpa [Fintype.card_fin] using
      Cost.all (slotMatch grp g) (fun i => decode_cost gCode (grp i) g ho (hgrp i))
  have step : ∀ k ≤ N,
      Cost (S ∪ Set.range (slotMatch grp g)) (k * 3)
        ({seenBefore grp g k} ∪
          {w : Wire D | ∃ i : Fin N, i.val < k ∧ w = isFirstOcc grp g i}) := by
    intro k
    induction k with
    | zero =>
      intro _
      apply Cost.free
      rintro w (rfl | ⟨i, hi, _⟩)
      · rw [seenBefore_zero]; exact Or.inl hz
      · exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk
      have hk' : k < N := Nat.lt_of_succ_le hk
      rw [Nat.succ_mul]
      apply (ih (Nat.le_of_succ_le hk)).keep.trans
      let V := (S ∪ Set.range (slotMatch grp g)) ∪
        ({seenBefore grp g k} ∪ {w : Wire D | ∃ i : Fin N, i.val < k ∧ w = isFirstOcc grp g i})
      have hseen : seenBefore grp g k ∈ V := Or.inr (Or.inl rfl)
      have hmatch : slotMatch grp g ⟨k, hk'⟩ ∈ V := Or.inl (Or.inr ⟨⟨k, hk'⟩, rfl⟩)
      have hnext : Cost V 1 {seenBefore grp g (k + 1)} := by
        rw [seenBefore_succ grp g hk']
        exact (Step.disj hseen hmatch).cost
      have hnot : Cost V 1 {fun x => !(seenBefore grp g k x)} :=
        (Step.neg hseen).cost
      have hpair : Cost V 2
          ({seenBefore grp g (k + 1)} ∪ {fun x => !(seenBefore grp g k x)}) :=
        hnext.join hnot
      apply hpair.keep.trans (m := 1)
      have hfirst : Cost (V ∪ ({seenBefore grp g (k + 1)} ∪ {fun x => !(seenBefore grp g k x)})) 1
          {isFirstOcc grp g ⟨k, hk'⟩} :=
        (Step.conj (Or.inl hmatch) (Or.inr (Or.inr rfl))).cost
      apply hfirst.keep.mono Set.Subset.rfl le_rfl
      rintro w (rfl | ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, hlt, rfl⟩)))
        · have : i = ⟨k, hk'⟩ := Fin.ext heq
          rw [this]
          exact Or.inr rfl
  have hcomp := hm.keep.trans (step N le_rfl)
  apply hcomp.mono Set.Subset.rfl (by ring_nf; exact le_rfl)
  rintro w (rfl | ⟨i, rfl⟩)
  · rw [← seenBefore_all]
    exact Or.inl rfl
  · exact Or.inr ⟨i, i.isLt, rfl⟩

/-- Route a single per-slot wire family `v` for group `g` in `2 * N` gates
once `isFirstOcc grp g` is available. -/
private theorem routeFirst_cost (grp : Fin N → D → Fin G) (v : Fin N → Wire D) (g : Fin G)
    (hz : (fun _ => false) ∈ S)
    (hf : ∀ i, isFirstOcc grp g i ∈ S)
    (hv : ∀ i, v i ∈ S) :
    Cost S (2 * N) {routeFirst grp v g} := by
  let pref (k : ℕ) : Wire D :=
    fun x => decide (∃ i : Fin N, i.val < k ∧ isFirstOcc grp g i x = true ∧ v i x = true)
  have aux : ∀ k ≤ N, Cost S (2 * k) {pref k} := by
    intro k
    induction k with
    | zero =>
      intro _
      have he : pref 0 = fun _ => false := by funext x; simp [pref]
      rw [he]
      exact .free (Set.singleton_subset_iff.mpr hz)
    | succ k ih =>
      intro hk
      have hk' : k < N := Nat.lt_of_succ_le hk
      rw [Nat.mul_succ]
      apply (ih (Nat.le_of_succ_le hk)).keep.trans
      let term : Wire D := fun x => isFirstOcc grp g ⟨k, hk'⟩ x && v ⟨k, hk'⟩ x
      have hterm : Cost (S ∪ {pref k}) 1 {term} :=
        (Step.conj (Or.inl (hf ⟨k, hk'⟩)) (Or.inl (hv ⟨k, hk'⟩))).cost
      apply hterm.keep.trans (m := 1)
      have he : pref (k + 1) = fun x => pref k x || term x := by
        funext x
        simp only [pref, term]
        rw [← Bool.decide_eq_true (b := isFirstOcc grp g ⟨k, hk'⟩ x && v ⟨k, hk'⟩ x),
          ← Bool.decide_or, decide_eq_decide, Bool.and_eq_true]
        constructor
        · rintro ⟨i, hi, h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · exact Or.inl ⟨i, hlt, h1, h2⟩
          · exact Or.inr (by rw [← show i = ⟨k, hk'⟩ from Fin.ext heq]; exact ⟨h1, h2⟩)
        · rintro (⟨i, hi, h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
          · exact ⟨⟨k, hk'⟩, Nat.lt_succ_self k, h1, h2⟩
      rw [he]
      exact (Step.disj (Or.inl (Or.inr rfl)) (Or.inr rfl)).cost
  have hN : pref N = routeFirst grp v g := by
    funext x
    simp [pref, routeFirst]
  simpa [hN] using aux N le_rfl

/-- **First-occurrence routing cost (Lemma 3a, Section 3.1 "Costs").**
Given `w * b` slot group-names `grp` (encoded in `u_G` bits), slot column-codes `col`
(encoded in `t` bits), slot `h`-bit masks `mask`, and slot `r`-bit window slices `win`,
computing for every group `g : Fin G`:
- `firstOccActive grp g` (whether `g` is selected),
- `routeFirst grp (fun i x => code (col i x) j) g` (routed column-code bits),
- `routeFirst grp (fun i x => mask i x k) g` (routed mask bits),
- `routeFirst grp (fun i => win i j) g` (routed window slice)
costs `G * (w * b) * (2 * u_G + 2 * t + 2 * h + 3) + 2 * (G * r * (w * b))` gates. -/
theorem firstOccurrence_route_cost
    (gCode : Fin G ↪ (Fin u_G → Bool)) (code : Fin L ↪ (Fin t → Bool))
    (grp : Fin (w * b) → D → Fin G)
    (col : Fin (w * b) → D → Fin L)
    (mask : Fin (w * b) → D → ColumnWord h)
    (win : Fin (w * b) → Fin r → Wire D)
    (hz : (fun _ => false) ∈ S) (ho : (fun _ => true) ∈ S)
    (hgrp : ∀ i j, (fun x => gCode (grp i x) j) ∈ S)
    (hcol : ∀ i j, (fun x => code (col i x) j) ∈ S)
    (hmask : ∀ i k, (fun x => mask i x k) ∈ S)
    (hwin : ∀ i j, win i j ∈ S) :
    Cost S
      (G * (w * b) * (2 * u_G + 2 * t + 2 * h + 3) + 2 * (G * r * (w * b)))
      (Set.range (firstOccActive grp) ∪
       Set.range (fun p : Fin G × Fin t =>
         routeFirst grp (fun i x => code (col i x) p.2) p.1) ∪
       Set.range (fun p : Fin G × Fin h =>
         routeFirst grp (fun i x => mask i x p.2) p.1) ∪
       Set.range (fun p : Fin G × Fin r =>
         routeFirst grp (fun i => win i p.2) p.1)) := by
  have hfirst := Cost.iUnion
    (fun g : Fin G => ({firstOccActive grp g} : Bank D) ∪ Set.range (isFirstOcc grp g))
    (fun g => firstOcc_group_cost gCode grp g hz ho hgrp)
  rw [Fintype.card_fin] at hfirst
  let V := S ∪ ⋃ g : Fin G, ({firstOccActive grp g} : Bank D) ∪ Set.range (isFirstOcc grp g)
  have hfV (g : Fin G) (i : Fin (w * b)) : isFirstOcc grp g i ∈ V :=
    Or.inr (Set.mem_iUnion.mpr ⟨g, Or.inr ⟨i, rfl⟩⟩)
  have hcolR : Cost V (G * t * (2 * (w * b)))
      (Set.range fun p : Fin G × Fin t =>
        routeFirst grp (fun i x => code (col i x) p.2) p.1) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      Cost.all (fun p : Fin G × Fin t => routeFirst grp (fun i x => code (col i x) p.2) p.1)
        (fun p => routeFirst_cost grp (fun i x => code (col i x) p.2) p.1
          (Or.inl hz) (hfV p.1) (fun i => Or.inl (hcol i p.2)))
  have hmaskR : Cost V (G * h * (2 * (w * b)))
      (Set.range fun p : Fin G × Fin h =>
        routeFirst grp (fun i x => mask i x p.2) p.1) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      Cost.all (fun p : Fin G × Fin h => routeFirst grp (fun i x => mask i x p.2) p.1)
        (fun p => routeFirst_cost grp (fun i x => mask i x p.2) p.1
          (Or.inl hz) (hfV p.1) (fun i => Or.inl (hmask i p.2)))
  have hwinR : Cost V (G * r * (2 * (w * b)))
      (Set.range fun p : Fin G × Fin r =>
        routeFirst grp (fun i => win i p.2) p.1) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      Cost.all (fun p : Fin G × Fin r => routeFirst grp (fun i => win i p.2) p.1)
        (fun p => routeFirst_cost grp (fun i => win i p.2) p.1
          (Or.inl hz) (hfV p.1) (fun i => Or.inl (hwin i p.2)))
  have hall := hfirst.keep.trans ((hcolR.join hmaskR).join hwinR).keep
  refine hall.mono Set.Subset.rfl ?_ ?_
  · have : G * (w * b * (2 * u_G + 3)) +
        (G * t * (2 * (w * b)) + G * h * (2 * (w * b)) + G * r * (2 * (w * b))) =
        G * (w * b) * (2 * u_G + 2 * t + 2 * h + 3) + 2 * (G * r * (w * b)) := by ring
    exact le_of_eq this
  · rintro w (((⟨g, rfl⟩ | h1) | h2) | h3)
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨g, Or.inl rfl⟩))
    · exact Or.inr (Or.inl (Or.inl h1))
    · exact Or.inr (Or.inl (Or.inr h2))
    · exact Or.inr (Or.inr h3)

/-! ### Section 2: Single-OR-bank walk payload evaluation -/

/-- Compare a binary-encoded wire vector `bits` against a fixed column code `code l`. -/
def bitDecode (code : Fin L ↪ (Fin t → Bool)) (bits : Fin t → Wire D) (l : Fin L) : Wire D :=
  fun x => decide (∀ i : Fin t, bits i x = code l i)

private theorem bitDecode_cost (code : Fin L ↪ (Fin t → Bool)) (bits : Fin t → Wire D) (l : Fin L)
    (ho : (fun _ => true) ∈ S) (hb : ∀ i, bits i ∈ S) :
    Cost S (2 * t) {bitDecode code bits l} := by
  let test (s : Finset (Fin t)) : Wire D := fun x => decide (∀ i ∈ s, bits i x = code l i)
  have aux (s : Finset (Fin t)) : Cost S (2 * s.card) {test s} := by
    induction s using Finset.induction_on with
    | empty =>
      have he : test ∅ = (fun _ => true) := by ext; simp [test]
      rw [he]
      exact .free (Set.singleton_subset_iff.mpr ho)
    | @insert i s hi ih =>
      let lit : Wire D := fun x => decide (bits i x = code l i)
      have hl : Cost S 1 {lit} := by
        cases e : code l i
        · simpa [lit, e] using (Step.neg (hb i)).cost
        · simpa [lit, e] using (Cost.free (n := 1) (Set.singleton_subset_iff.mpr (hb i)))
      have he : test (insert i s) = fun x => lit x && test s x := by
        ext; simp [test, lit]
      rw [he, card_insert_of_notMem hi, Nat.mul_succ]
      exact (ih.join hl).trans
        (Step.conj (Or.inr (Set.mem_singleton _)) (Or.inl (Set.mem_singleton _))).cost
  have he : test univ = bitDecode code bits l := by ext x; simp [test, bitDecode]
  simpa [he] using aux univ

/-- Shared positional-and-parity signals built from routed binary column codes
and routed `h`-bit masks. -/
def walkPayloadSignal (code : Fin L ↪ (Fin t → Bool))
    (colBits : Fin G → Fin t → Wire D) (maskBits : Fin G → Fin h → Wire D)
    (p : Fin G × Fin L × ColumnWord h) : Wire D :=
  fun x => bitDecode code (colBits p.1) p.2.1 x &&
    wireParity (maskBits p.1) (univ.filter fun k => p.2.2 k) x

private theorem walkPayloadSignals_cost (code : Fin L ↪ (Fin t → Bool))
    (colBits : Fin G → Fin t → Wire D) (maskBits : Fin G → Fin h → Wire D)
    (hz : (fun _ => false) ∈ S) (ho : (fun _ => true) ∈ S)
    (hcol : ∀ g i, colBits g i ∈ S) (hmask : ∀ g k, maskBits g k ∈ S) :
    Cost S (G * ((2 ^ h - 1) * 4) + G * L * (2 * t) + G * (L * 2 ^ h))
      (Set.range (walkPayloadSignal code colBits maskBits)) := by
  let bank (g : Fin G) :=
    wireParity (maskBits g) '' ((univ : Finset (Fin h)).powerset : Set _)
  have hp : Cost S (G * ((2 ^ h - 1) * 4)) (⋃ g : Fin G, bank g) := by
    simpa only [Fintype.card_fin] using
      Cost.iUnion bank (fun g => by
        simpa only [card_univ, Fintype.card_fin] using
          shared_parities_cost (maskBits g) univ hz (hmask g))
  let dec (p : Fin G × Fin L) : Wire D := bitDecode code (colBits p.1) p.2
  have hd : Cost S (G * L * (2 * t)) (Set.range dec) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      Cost.all dec (fun p => bitDecode_cost code (colBits p.1) p.2 ho (hcol p.1))
  apply (hp.join hd).trans
  have hc : Fintype.card (Fin G × Fin L × ColumnWord h) * 1 = G * (L * 2 ^ h) := by
    simp [ColumnWord]
  rw [← hc]
  apply Cost.all
  rintro ⟨g, l, a⟩
  apply Step.cost
  apply Step.conj (Or.inr (Set.mem_range_self (f := dec) (g, l)))
  left
  exact Set.mem_iUnion.mpr ⟨g, univ.filter (fun k => a k), mem_powerset.mpr (subset_univ _), rfl⟩

/-- Row parity vector produced by a **single** OR bank of size `G * r * (L - 1)`. -/
def walkRowVector (code : Fin L ↪ (Fin t → Bool))
    (colBits : Fin G → Fin t → Wire D) (maskBits : Fin G → Fin h → Wire D)
    (A : ColumnPayload G L r h) (p : Fin G × Fin r) : Wire D :=
  payloadOr (fun l => walkPayloadSignal code colBits maskBits (p.1, l, A (p.1, l) p.2)) univ

/-- **Single OR bank (exact construction length `G * r * (L - 1)`).**
Every payload `A : ColumnPayload G L r h` routes its `G * r` rows through ONE bank
of `G * r * (L - 1)` OR gates, never multiplied by `w` or `b`. -/
theorem walkRowVector_or_exact (code : Fin L ↪ (Fin t → Bool))
    (colBits : Fin G → Fin t → Wire D) (maskBits : Fin G → Fin h → Wire D)
    (A : ColumnPayload G L r h) (hl : 0 < L)
    (hs : Set.range (walkPayloadSignal code colBits maskBits) ⊆ S) :
    ∃ T, OrBuild S (G * r * (L - 1)) T ∧
      Set.range (walkRowVector code colBits maskBits A) ⊆ T := by
  let f (p : Fin G × Fin r) (l : Fin L) :=
    walkPayloadSignal code colBits maskBits (p.1, l, A (p.1, l) p.2)
  obtain ⟨T, ht, sub⟩ := orRows_exact (S := S) f (by simpa using hl)
    (fun _ _ => hs (Set.mem_range_self _))
  simp only [Fintype.card_prod, Fintype.card_fin] at ht
  exact ⟨T, ht, sub⟩

/-- XOR over all active groups `g : Fin G` of the binary inner product
`⟨win g, row_parity g⟩ mod 2` for payload `A`. -/
def walkPayload (active : Fin G → Wire D)
    (col : Fin G → D → Fin L) (mask : Fin G → D → ColumnWord h)
    (win : Fin G → Fin r → Wire D) (A : ColumnPayload G L r h) : Wire D :=
  wireParity (fun p : Fin G × Fin r =>
    fun x => active p.1 x && win p.1 p.2 x &&
      columnParity (A (p.1, col p.1 x) p.2) (mask p.1 x)) univ

private theorem walkRowVector_eq_columnParity (code : Fin L ↪ (Fin t → Bool))
    (colBits : Fin G → Fin t → Wire D) (maskBits : Fin G → Fin h → Wire D)
    (A : ColumnPayload G L r h) (g : Fin G) (j : Fin r) (x : D)
    (c : Fin L) (m : ColumnWord h)
    (hcol : ∀ i, colBits g i x = code c i)
    (hmask : ∀ k, maskBits g k x = m k) :
    walkRowVector code colBits maskBits A (g, j) x = columnParity (A (g, c) j) m := by
  have hdec (l : Fin L) : bitDecode code (colBits g) l x = decide (c = l) := by
    simp only [bitDecode, hcol]
    exact decide_eq_decide.mpr (funext_iff.symm.trans code.injective.eq_iff)
  have hpar (a : ColumnWord h) :
      wireParity (maskBits g) (univ.filter fun k => a k) x = columnParity a m := by
    simp only [wireParity, columnParity, columnSign, prod_filter, hmask]
    exact decide_eq_decide.mpr Iff.rfl
  simp only [walkRowVector, payloadOr, walkPayloadSignal, hdec, hpar, Bool.and_eq_true,
    decide_eq_true_eq, mem_univ, true_and]
  by_cases hp : columnParity (A (g, c) j) m = true
  · rw [hp]
    exact decide_eq_true ⟨c, rfl, hp⟩
  · have hpf : columnParity (A (g, c) j) m = false := Bool.eq_false_iff.mpr hp
    rw [hpf]
    apply decide_eq_false
    rintro ⟨l, rfl, hl⟩
    exact hp hl

/-- **Single-OR-bank walk evaluation cost (Lemma 3a, Section 3.1 "Costs").**
For any payload `A : ColumnPayload G L r h`, evaluating `walkPayload` from the routed
group wires `(active, colBits, maskBits, win)` costs:
- `G * ((2 ^ h - 1) * 4) + G * L * (2 * t) + G * (L * 2 ^ h)` shared signal gates,
- **ONLY ONE** bank of `G * r * (L - 1)` OR gates,
- `6 * (G * r)` inner-product / XOR gates. -/
theorem walkPayload_cost {U : Bank D}
    (code : Fin L ↪ (Fin t → Bool)) (hl : 0 < L)
    (active : Fin G → Wire D)
    (col : Fin G → D → Fin L) (mask : Fin G → D → ColumnWord h)
    (win : Fin G → Fin r → Wire D)
    (colBits : Fin G → Fin t → Wire D) (maskBits : Fin G → Fin h → Wire D)
    (A : ColumnPayload G L r h)
    (hz : (fun _ => false) ∈ U) (ho : (fun _ => true) ∈ U)
    (hact : ∀ g, active g ∈ U)
    (hcol : ∀ g j, colBits g j ∈ U)
    (hmask : ∀ g k, maskBits g k ∈ U)
    (hwin : ∀ g j, win g j ∈ U)
    (hcol_eq : ∀ g j x, active g x = true → colBits g j x = code (col g x) j)
    (hmask_eq : ∀ g k x, active g x = true → maskBits g k x = mask g x k) :
    Cost U
      (G * ((2 ^ h - 1) * 4) + G * L * (2 * t) + G * (L * 2 ^ h) +
        G * r * (L - 1) + 6 * (G * r))
      {walkPayload active col mask win A} := by
  have rows : Cost (Set.range (walkPayloadSignal code colBits maskBits)) (G * r * (L - 1))
      (Set.range (walkRowVector code colBits maskBits A)) := by
    intro V sub
    obtain ⟨T, ht, hr⟩ := walkRowVector_or_exact code colBits maskBits A hl sub
    exact ⟨_, le_rfl, T, ht.builds, hr⟩
  apply ((walkPayloadSignals_cost code colBits maskBits hz ho hcol hmask).trans rows).keep.trans
  let V := U ∪ Set.range (walkRowVector code colBits maskBits A)
  let term (p : Fin G × Fin r) : Wire D :=
    fun x => active p.1 x && win p.1 p.2 x &&
      walkRowVector code colBits maskBits A p x
  have hterm : Cost V (2 * (G * r)) (Set.range term) := by
    have h1 : Cost V (G * r * 2) (Set.range term) := by
      simpa [Fintype.card_prod, Fintype.card_fin] using
        Cost.all term (fun p =>
          (Step.conj (Or.inl (hact p.1)) (Or.inl (hwin p.1 p.2))).cost.keep.trans
            (Step.conj (Or.inr rfl) (Or.inl (Or.inr (Set.mem_range_self p)))).cost)
    simpa [Nat.mul_comm] using h1
  have hpar := hterm.keep.trans
    (wireParity_cost term univ (Or.inl (Or.inl hz)) (fun p => Or.inr (Set.mem_range_self p)))
  have heq : wireParity term univ = walkPayload active col mask win A := by
    funext x
    unfold wireParity walkPayload
    congr 2
    refine prod_congr rfl fun p _ => ?_
    dsimp only [term]
    cases ha : active p.1 x
    · simp
    · rw [walkRowVector_eq_columnParity code colBits maskBits A p.1 p.2 x
        (col p.1 x) (mask p.1 x) (fun j => hcol_eq p.1 j x ha) (fun k => hmask_eq p.1 k x ha)]
  rw [heq, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    show 2 * (G * r) + 4 * (G * r) = 6 * (G * r) by omega] at hpar
  exact hpar

/-! ### Section 3: Equivalence with direct first-occurrence walk evaluation & full budget -/

/-- Direct first-occurrence walk evaluation over `w * b` slots:
XOR over all slots `i : Fin (w * b)` that are the first occurrence of their group
`grp i x`, of the binary inner product of `win i` with the masked column parity of `A`. -/
def firstOccWalkEval (grp : Fin (w * b) → D → Fin G)
    (col : Fin (w * b) → D → Fin L) (mask : Fin (w * b) → D → ColumnWord h)
    (win : Fin (w * b) → Fin r → Wire D) (A : ColumnPayload G L r h) : Wire D :=
  wireParity (fun p : Fin (w * b) × Fin r =>
    fun x => isFirstOcc grp (grp p.1 x) p.1 x && win p.1 p.2 x &&
      columnParity (A (grp p.1 x, col p.1 x) p.2) (mask p.1 x)) univ

/-- Routed column index for group `g` (value at the first slot naming `g`, or `⟨0, hl⟩`). -/
def firstOccCol (hl : 0 < L) (grp : Fin N → D → Fin G) (col : Fin N → D → Fin L)
    (g : Fin G) (x : D) : Fin L :=
  if hs : (univ.filter fun i : Fin N => grp i x = g).Nonempty then
    col ((univ.filter fun i : Fin N => grp i x = g).min' hs) x
  else
    ⟨0, hl⟩

/-- Routed `h`-bit mask for group `g` (all-false if unselected). -/
def firstOccMask (grp : Fin N → D → Fin G) (mask : Fin N → D → ColumnWord h)
    (g : Fin G) (x : D) : ColumnWord h :=
  fun k => routeFirst grp (fun i x => mask i x k) g x

/-- Routed `r`-bit window slice for group `g` (all-false if unselected). -/
def firstOccWin (grp : Fin N → D → Fin G) (win : Fin N → Fin r → Wire D)
    (g : Fin G) (j : Fin r) : Wire D :=
  routeFirst grp (fun i => win i j) g

private theorem isFirstOcc_iff_eq_min' (grp : Fin N → D → Fin G) (g : Fin G) (x : D)
    (hs : (univ.filter fun i : Fin N => grp i x = g).Nonempty) (i : Fin N) :
    isFirstOcc grp g i x = true ↔ i = (univ.filter fun i : Fin N => grp i x = g).min' hs := by
  let s := univ.filter fun i : Fin N => grp i x = g
  have hmem : s.min' hs ∈ s := min'_mem s hs
  have hle : ∀ j ∈ s, s.min' hs ≤ j := fun j hj => min'_le s j hj
  simp only [isFirstOcc, slotMatch, seenBefore, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · rintro ⟨hg, hmin⟩
    have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _, hg⟩
    have h1 : s.min' hs ≤ i := hle i hi
    have h2 : ¬ (s.min' hs).val < i.val := fun hlt =>
      hmin (s.min' hs) hlt (mem_filter.mp hmem).2
    exact Fin.ext (Nat.le_antisymm (Nat.not_lt.mp h2) h1)
  · rintro rfl
    refine ⟨(mem_filter.mp hmem).2, fun j hj hgj => ?_⟩
    exact absurd (hle j (mem_filter.mpr ⟨mem_univ _, hgj⟩)) (Nat.not_le.mpr hj)

private theorem routeFirst_eq_min' (grp : Fin N → D → Fin G) (v : Fin N → Wire D)
    (g : Fin G) (x : D) (hs : (univ.filter fun i : Fin N => grp i x = g).Nonempty) :
    routeFirst grp v g x = v ((univ.filter fun i : Fin N => grp i x = g).min' hs) x := by
  simp only [routeFirst]
  have hiff : (∃ i : Fin N, isFirstOcc grp g i x = true ∧ v i x = true) ↔
      v ((univ.filter fun i : Fin N => grp i x = g).min' hs) x = true := by
    constructor
    · rintro ⟨i, hi, hv⟩
      rwa [(isFirstOcc_iff_eq_min' grp g x hs i).mp hi] at hv
    · intro hv
      exact ⟨_, (isFirstOcc_iff_eq_min' grp g x hs _).mpr rfl, hv⟩
  cases h : v ((univ.filter fun i : Fin N => grp i x = g).min' hs) x
  · apply decide_eq_false
    rw [hiff, h]
    exact Bool.false_ne_true
  · apply decide_eq_true
    exact hiff.mpr h

/-- The direct first-occurrence walk evaluation equals the routed single-OR-bank
`walkPayload` evaluation on every address `x : D`. -/
theorem firstOccWalkEval_eq_walkPayload (hl : 0 < L)
    (grp : Fin (w * b) → D → Fin G)
    (col : Fin (w * b) → D → Fin L) (mask : Fin (w * b) → D → ColumnWord h)
    (win : Fin (w * b) → Fin r → Wire D) (A : ColumnPayload G L r h) :
    firstOccWalkEval grp col mask win A =
      walkPayload (firstOccActive grp) (firstOccCol hl grp col)
        (firstOccMask grp mask) (firstOccWin grp win) A := by
  funext x
  unfold firstOccWalkEval walkPayload wireParity
  congr 2
  rw [Fintype.prod_prod_type_right, Fintype.prod_prod_type_right]
  refine prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun i => grp i x) (t := univ)
    (fun _ _ => mem_univ _)]
  refine prod_congr rfl fun g _ => ?_
  let s := univ.filter fun i : Fin (w * b) => grp i x = g
  rcases s.eq_empty_or_nonempty with hemp | hs
  · have hact : firstOccActive grp g x = false := by
      simp only [firstOccActive, decide_eq_false_iff_not, not_exists]
      intro i hi
      have : i ∈ s := mem_filter.mpr ⟨mem_univ _, hi⟩
      rw [hemp] at this
      exact notMem_empty i this
    dsimp only
    change (∏ i ∈ s, _) = _
    rw [hemp, prod_empty, hact]
    simp [sign]
  · let i₀ := s.min' hs
    have hi₀_mem : i₀ ∈ s := min'_mem s hs
    have hi₀_grp : grp i₀ x = g := (mem_filter.mp hi₀_mem).2
    have hprod :
        ∏ i ∈ s, sign (isFirstOcc grp (grp i x) i x && win i j x &&
            columnParity (A (grp i x, col i x) j) (mask i x)) =
          sign (isFirstOcc grp (grp i₀ x) i₀ x && win i₀ j x &&
            columnParity (A (grp i₀ x, col i₀ x) j) (mask i₀ x)) := by
      refine Finset.prod_eq_single i₀ ?_ (fun h => absurd hi₀_mem h)
      intro i hi hne
      have hgi : grp i x = g := (mem_filter.mp hi).2
      have hnf : isFirstOcc grp g i x = false :=
        Bool.eq_false_iff.mpr fun ht => hne ((isFirstOcc_iff_eq_min' grp g x hs i).mp ht)
      simp [hgi, hnf, sign]
    dsimp only
    rw [hprod]
    have hact : firstOccActive grp g x = true := by
      simp only [firstOccActive, decide_eq_true_eq]
      exact ⟨i₀, hi₀_grp⟩
    have hf0 : isFirstOcc grp g i₀ x = true :=
      (isFirstOcc_iff_eq_min' grp g x hs i₀).mpr rfl
    have hcol0 : firstOccCol hl grp col g x = col i₀ x := by
      simp [firstOccCol, s, hs, i₀]
    have hmask0 : firstOccMask grp mask g x = mask i₀ x := by
      funext k
      exact routeFirst_eq_min' grp (fun i x => mask i x k) g x hs
    have hwin0 : firstOccWin grp win g j x = win i₀ j x :=
      routeFirst_eq_min' grp (fun i => win i j) g x hs
    rw [hi₀_grp, hf0, hact, hcol0, hmask0, hwin0]

/-- **End-to-end Lemma 3a walk payload gate budget.**
Composes `firstOccurrence_route_cost` and `walkPayload_cost` to bound the cost of
`firstOccWalkEval` from the `w * b` slot wires, with **only one** OR bank of size
`G * r * (L - 1)`. -/
theorem lemma3a_walk_payload_cost {U : Bank D}
    (gCode : Fin G ↪ (Fin u_G → Bool)) (code : Fin L ↪ (Fin t → Bool)) (hl : 0 < L)
    (grp : Fin (w * b) → D → Fin G)
    (col : Fin (w * b) → D → Fin L) (mask : Fin (w * b) → D → ColumnWord h)
    (win : Fin (w * b) → Fin r → Wire D) (A : ColumnPayload G L r h)
    (hz : (fun _ => false) ∈ U) (ho : (fun _ => true) ∈ U)
    (hgrp : ∀ i j, (fun x => gCode (grp i x) j) ∈ U)
    (hcol : ∀ i j, (fun x => code (col i x) j) ∈ U)
    (hmask : ∀ i k, (fun x => mask i x k) ∈ U)
    (hwin : ∀ i j, win i j ∈ U) :
    Cost U
      (G * (w * b) * (2 * u_G + 2 * t + 2 * h + 3) + 2 * (G * r * (w * b)) +
        (G * ((2 ^ h - 1) * 4) + G * L * (2 * t) + G * (L * 2 ^ h) +
          G * r * (L - 1) + 6 * (G * r)))
      {firstOccWalkEval grp col mask win A} := by
  rw [firstOccWalkEval_eq_walkPayload hl]
  apply (firstOccurrence_route_cost gCode code grp col mask win hz ho hgrp hcol hmask hwin).keep.trans
  apply walkPayload_cost code hl
    (firstOccActive grp) (firstOccCol hl grp col) (firstOccMask grp mask) (firstOccWin grp win)
    (fun g j => routeFirst grp (fun i x => code (col i x) j) g)
    (fun g k => routeFirst grp (fun i x => mask i x k) g)
    A
    (Or.inl hz) (Or.inl ho)
    (fun g => Or.inr (Or.inl (Or.inl (Or.inl ⟨g, rfl⟩))))
    (fun g j => Or.inr (Or.inl (Or.inl (Or.inr ⟨(g, j), rfl⟩))))
    (fun g k => Or.inr (Or.inl (Or.inr ⟨(g, k), rfl⟩)))
    (fun g j => Or.inr (Or.inr ⟨(g, j), rfl⟩))
  · intro g j x hact
    have hs : (univ.filter fun i : Fin (w * b) => grp i x = g).Nonempty := by
      simp only [firstOccActive, decide_eq_true_eq] at hact
      obtain ⟨i, hi⟩ := hact
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    rw [routeFirst_eq_min' grp (fun i x => code (col i x) j) g x hs]
    simp [firstOccCol, hs]
  · intro g k x _
    rfl

#check firstOccurrence_route_cost
#check walkRowVector_or_exact
#check walkPayload_cost
#check firstOccWalkEval_eq_walkPayload
#check lemma3a_walk_payload_cost
#print axioms firstOccurrence_route_cost
#print axioms walkRowVector_or_exact
#print axioms walkPayload_cost
#print axioms firstOccWalkEval_eq_walkPayload
#print axioms lemma3a_walk_payload_cost

end AdaptiveMCSP
