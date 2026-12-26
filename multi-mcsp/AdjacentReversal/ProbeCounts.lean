module

public import AdjacentReversal.HistogramInversion

@[expose] public section
namespace Multi.AdjacentReversal.Histogram
noncomputable section
open Finset Classical

attribute [local instance] tableEq

variable {ι E D : Type} {k p : ℕ} {U : Finset (Table D)}

/-- A record has one bit per position of the two concatenated endpoint strings.
    For example take `ι = Fin p ⊕ Fin p`, using the two injections for the endpoints. -/
def probeSupport [Fintype ι] (bits : E → ι → Table D) (b : Bool) (r : Finset D)
    (e : E) : Finset ι := univ.filter fun i => bits e i b r

private def selected (bits : ι → Table D) (s : Finset ι) : Table D :=
  fun b r => ∀ i ∈ s, bits i b r

private theorem selected_fits [DecidableEq ι] (bits : ι → Table D)
    (hav : ∀ i, Has U (bits i)) (s : Finset ι) :
    FitsExt U {selected bits s} (2 + s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : selected bits ∅ = constTrue D := by funext b r; simp [selected, constTrue]
    rw [h, card_empty, add_zero]
    exact FitsExt.constTrue U
  | @insert i s hi ih =>
    have h : selected bits (insert i s) = both (bits i) (selected bits s) := by
      funext b r; simp [selected, both]
    rw [h, card_insert_of_notMem hi, ← add_assoc]
    exact ih.trans' (FitsExt.step (.conj ((hav i).mono subset_union_left)
      (.inr (mem_union_right _ (mem_singleton_self _)))))

variable [Fintype ι] [DecidableEq ι]

private theorem directCount_fits (edges : Finset E) (bits : E → ι → Table D)
    (hav : ∀ e ∈ edges, ∀ i, Has U (bits e i)) (hk : edges.card < 2 ^ k) (s : Finset ι) :
    ∃ w : Word D k, FitsExt U (wordSet w) (2 + edges.card * (s.card + 11 * k + 6)) ∧
      ∀ b r, wordNat w b r = (edges.filter fun e => s ⊆ probeSupport bits b r e).card := by
  induction edges using Finset.induction_on with
  | empty =>
    obtain ⟨w, hw, hv⟩ := zeroWord_fits k U
    exact ⟨w, by simpa using hw, fun b r => by simp [hv]⟩
  | @insert e edges he ih =>
    rw [card_insert_of_notMem he] at hk
    have hk1 : 1 ≤ k := by
      cases k with
      | zero => simp at hk
      | succ k => omega
    obtain ⟨w, hw, hv⟩ := ih (fun f hf => hav f (mem_insert_of_mem hf)) (by omega)
    have ht := selected_fits (bits e) (hav e (mem_insert_self _ _)) s
    obtain ⟨v, hx, hy⟩ := bitToWord_fits hk1 (U := U ∪ {selected (bits e) s})
      (selected (bits e) s) (.inr (mem_union_right _ (mem_singleton_self _)))
    have hpair := hw.trans ((ht.trans' hx).mono_base subset_union_left)
    obtain ⟨out, ho, hval⟩ := addWord_fits (U := U ∪ (wordSet w ∪ wordSet v)) w v
      (fun i => .inr (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))))
      (fun i => .inr (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))))
    refine ⟨out, (hpair.trans' ho).mono_len ?_, fun b r => ?_⟩
    · rw [card_insert_of_notMem he, Nat.succ_mul edges.card]; omega
    · have hb : (insert e edges).card < 2 ^ k := by rwa [card_insert_of_notMem he]
      have hs : s ⊆ probeSupport bits b r e ↔ selected (bits e) s b r := by
        simp [Finset.subset_iff, probeSupport, selected]
      have hsum : wordNat w b r + wordNat v b r =
          ((insert e edges).filter fun f => s ⊆ probeSupport bits b r f).card := by
        rw [hv, hy, card_filter, card_filter, sum_insert he, add_comm]
        simp only [hs]
      have hm := hval b r
      unfold wordZMod at hm
      rw [← Nat.cast_add, hsum] at hm
      have hn := congrArg ZMod.val hm
      rwa [ZMod.val_natCast_of_lt (wordNat_lt _ _ _),
        ZMod.val_natCast_of_lt (lt_of_le_of_lt (card_filter_le _ _) hb)] at hn

private theorem allCounts_fits (hc : Fintype.card ι = 2 * p) (edges : Finset E)
    (bits : E → ι → Table D) (cost : ℕ)
    (one : ∀ s : Finset ι, ∃ w : Word D k, FitsExt U (wordSet w) cost ∧
      ∀ b r, wordNat w b r = (edges.filter fun e => s ⊆ probeSupport bits b r e).card) :
    ∃ a : Finset ι → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (a s)) (4 ^ p * cost) ∧
      ∀ s b r, wordNat (a s) b r = (edges.filter fun e => s ⊆ probeSupport bits b r e).card := by
  choose a ha hv using one
  refine ⟨a, ?_, hv⟩
  have h := FitsExt.fold_finset (U := U) univ (fun s => wordSet (a s)) cost
    fun s _ _ hu => (ha s).mono_base hu
  rwa [card_univ, Fintype.card_finset, hc, ← four_pow_eq_two_pow] at h

private theorem recover_fits (hc : Fintype.card ι = 2 * p) (edges : Finset E)
    (bits : E → ι → Table D) {cost : ℕ}
    (counts : ∃ a : Finset ι → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (a s)) cost ∧
      ∀ s b r, wordNat (a s) b r = (edges.filter fun e => s ⊆ probeSupport bits b r e).card) :
    ∃ out : Finset ι → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (out s)) (cost + p * 4 ^ p * (12 * k + 2)) ∧
      ∀ s b r, wordNat (out s) b r = (edges.filter fun e => probeSupport bits b r e = s).card := by
  obtain ⟨a, ha, hv⟩ := counts
  obtain ⟨out, ho, hval⟩ := edge_histogram_fits hc edges (probeSupport bits) a
    (U := U ∪ univ.biUnion fun s => wordSet (a s)) (fun s i => .inr (mem_union_right _
      (mem_biUnion.mpr ⟨s, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩))) hv
  exact ⟨out, ha.trans' ho, hval⟩

/-- Direct counting, e.g. for exceptional edges. The empty subset counts every record,
    so the width condition is necessary even when there are no probe positions. -/
theorem probe_counts_fits (hc : Fintype.card ι = 2 * p) (edges : Finset E)
    (bits : E → ι → Table D) (hav : ∀ e ∈ edges, ∀ i, Has U (bits e i))
    (hk : edges.card < 2 ^ k) :
    ∃ a : Finset ι → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (a s))
        (4 ^ p * (2 + edges.card * (2 * p + 11 * k + 6))) ∧
      ∀ s b r, wordNat (a s) b r = (edges.filter fun e => s ⊆ probeSupport bits b r e).card := by
  apply allCounts_fits hc edges bits
  intro s
  obtain ⟨w, hw, hv⟩ := directCount_fits edges bits hav hk s
  refine ⟨w, hw.mono_len (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _), hv⟩
  have hs := card_le_univ s
  omega

/-- Histogram from the individual endpoint bits, including the zero-width case when
    `edges` is empty. Records are counted separately even if their bit strings agree. -/
theorem probe_histogram_fits (hc : Fintype.card ι = 2 * p) (edges : Finset E)
    (bits : E → ι → Table D) (hav : ∀ e ∈ edges, ∀ i, Has U (bits e i))
    (hk : edges.card < 2 ^ k) :
    ∃ out : Finset ι → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (out s))
        (4 ^ p * (2 + edges.card * (2 * p + 11 * k + 6)) + p * 4 ^ p * (12 * k + 2)) ∧
      ∀ s b r, wordNat (out s) b r = (edges.filter fun e => probeSupport bits b r e = s).card :=
  recover_fits hc edges bits (probe_counts_fits hc edges bits hav hk)

/-! For a bulk description do not materialize a bit for each edge. Combine the selected
    positions in each of the three short arrays before calling the XOR counter. -/

variable {d : ℕ}

/-- One description on a square, with the source restriction depending on `x` alone. -/
def squareRecords (mask : Fin (2 ^ d) → Bool) : Finset (Fin (2 ^ d) × Fin (2 ^ d)) :=
  univ.filter fun xy => mask xy.1 = true

/-- Each coordinate array is indexed by a position in either endpoint. The endpoint
    colour and any successor reindexing are absorbed into the three arrays. -/
def squareBits (f g h : Fin (2 ^ d) → ι → Table D)
    (xy : Fin (2 ^ d) × Fin (2 ^ d)) (i : ι) : Table D :=
  fun b r => f xy.1 i b r ∧ g xy.2 i b r ∧ h (xor2 xy.1 xy.2) i b r

private def selectedArray (mask : Fin (2 ^ d) → Bool) (f : Fin (2 ^ d) → ι → Table D)
    (s : Finset ι) (x : Fin (2 ^ d)) : Table D :=
  if mask x then selected (f x) s else constFalse D

omit [Fintype ι] in
private theorem selectedArray_fits (mask : Fin (2 ^ d) → Bool) (f : Fin (2 ^ d) → ι → Table D)
    (hf : ∀ x i, Has U (f x i)) (s : Finset ι) :
    FitsExt U (univ.biUnion fun x => {selectedArray mask f s x}) (2 ^ d * (2 + s.card)) := by
  apply FitsExt.fold_fin
  intro x V hV
  unfold selectedArray
  split
  · exact (selected_fits (f x) (hf x) s).mono_base hV
  · exact (FitsExt.constFalse V).mono_len (Nat.le_add_right _ _)

/-- Gate budget per subset for three masked products and the Walsh–Hadamard count. -/
def squareCountCost (d p k : ℕ) : ℕ :=
  3 * (2 ^ d * (2 + 2 * p)) + (2 ^ d * (24 * k ^ 2 + (36 * d + 19) * k + 6 * d + 12) + 8)

/-- All conjunction counts for one bulk description. The mask is applied even when
    the subset is empty. `3*d+1` bits suffice for the WHT's scaled count before shifting. -/
theorem square_probe_counts_fits (hc : Fintype.card ι = 2 * p) (hk : 3 * d + 1 ≤ k)
    (mask : Fin (2 ^ d) → Bool) (f g h : Fin (2 ^ d) → ι → Table D)
    (hf : ∀ x i, Has U (f x i)) (hg : ∀ x i, Has U (g x i)) (hh : ∀ x i, Has U (h x i)) :
    ∃ a : Finset ι → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (a s)) (4 ^ p * squareCountCost d p k) ∧
      ∀ s b r, wordNat (a s) b r =
        ((squareRecords mask).filter fun e => s ⊆ probeSupport (squareBits f g h) b r e).card := by
  apply allCounts_fits hc (squareRecords mask) (squareBits f g h)
  intro s
  let F := selectedArray mask f s
  let G := selectedArray (fun _ => true) g s
  let H := selectedArray (fun _ => true) h s
  have hfg := (selectedArray_fits mask f hf s).trans
    ((selectedArray_fits (fun _ => true) g hg s).mono_base subset_union_left)
  have hprep := hfg.trans ((selectedArray_fits (fun _ => true) h hh s).mono_base subset_union_left)
  let V := U ∪ ((univ.biUnion fun x => {F x}) ∪ (univ.biUnion fun x => {G x}) ∪
    (univ.biUnion fun x => {H x}))
  obtain ⟨w, hw, hv⟩ := tripleXorCount_fits hk (U := V) F G H
    (fun x => .inr (mem_union_right _ (mem_union_left _ (mem_union_left _
      (mem_biUnion.mpr ⟨x, mem_univ _, mem_singleton_self _⟩)))))
    (fun x => .inr (mem_union_right _ (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨x, mem_univ _, mem_singleton_self _⟩)))))
    (fun x => .inr (mem_union_right _ (mem_union_right _
      (mem_biUnion.mpr ⟨x, mem_univ _, mem_singleton_self _⟩))))
  refine ⟨w, (hprep.trans' hw).mono_len ?_, fun b r => ?_⟩
  · have hs : s.card ≤ 2 * p := hc ▸ card_le_univ s
    have hle := Nat.mul_le_mul_left (2 ^ d) (Nat.add_le_add_left hs 2)
    unfold squareCountCost
    omega
  · rw [hv, ← Fintype.sum_prod_type', ← card_filter, squareRecords, filter_filter]
    congr 1
    ext ⟨x, y⟩
    have hs : s ⊆ probeSupport (squareBits f g h) b r (x, y) ↔
        selected (f x) s b r ∧ selected (g y) s b r ∧ selected (h (xor2 x y)) s b r := by
      constructor
      · intro hsub
        have hbits (i : ι) (hi : i ∈ s) :
            f x i b r ∧ g y i b r ∧ h (xor2 x y) i b r := (mem_filter.mp (hsub hi)).2
        exact ⟨fun i hi => (hbits i hi).1, fun i hi => (hbits i hi).2.1,
          fun i hi => (hbits i hi).2.2⟩
      · rintro ⟨hF, hG, hH⟩ i hi
        exact mem_filter.mpr ⟨mem_univ i, hF i hi, hG i hi, hH i hi⟩
    cases hx : mask x <;> simp [F, G, H, selectedArray, hx, constFalse, hs]

/-- A single program from the three arrays to the complete histogram on a masked square. -/
theorem square_probe_histogram_fits (hc : Fintype.card ι = 2 * p) (hk : 3 * d + 1 ≤ k)
    (mask : Fin (2 ^ d) → Bool) (f g h : Fin (2 ^ d) → ι → Table D)
    (hf : ∀ x i, Has U (f x i)) (hg : ∀ x i, Has U (g x i)) (hh : ∀ x i, Has U (h x i)) :
    ∃ out : Finset ι → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (out s))
        (4 ^ p * squareCountCost d p k + p * 4 ^ p * (12 * k + 2)) ∧
      ∀ s b r, wordNat (out s) b r =
        ((squareRecords mask).filter fun e => probeSupport (squareBits f g h) b r e = s).card :=
  recover_fits hc (squareRecords mask) (squareBits f g h)
    (square_probe_counts_fits hc hk mask f g h hf hg hh)


end
end Multi.AdjacentReversal.Histogram
