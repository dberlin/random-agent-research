module

public import AdjacentReversal.ProbeCounts

@[expose] public section
namespace Multi.AdjacentReversal.Histogram
noncomputable section
open Finset Classical

attribute [local instance] tableEq

/-! Theorem 11: accumulate a signed correction and all masked square contributions
    in the same `k`-bit words, then invert just once. The edge index `E` can include
    a direction tag; no injectivity of the probe strings is required. -/

variable {ι E D J : Type} {p k : ℕ} {U : Finset (Table D)}

/-- A description has its own scale. `edge` is used only on the masked records. -/
structure ProbeSquare (ι E D : Type) where
  d : ℕ
  mask : Fin (2 ^ d) → Bool
  f : Fin (2 ^ d) → ι → Table D
  g : Fin (2 ^ d) → ι → Table D
  h : Fin (2 ^ d) → ι → Table D
  edge : Fin (2 ^ d) × Fin (2 ^ d) → E

/-- A direct bit of the form `L ∧ M ∧ N` costs at most two gates. -/
theorem probe_triple_fits {l m n : Table D} (hl : Has U l) (hm : Has U m) (hn : Has U n) :
    FitsExt U {both l (both m n)} 2 :=
  (FitsExt.step (.conj hm hn)).trans' (FitsExt.step (.conj (hl.mono subset_union_left)
    (.inr (mem_union_right _ (mem_singleton_self _)))))

variable [Fintype J] [DecidableEq E]

/-- The original square records enumerate the bulk exactly once. Only the changed
    bulk records and the exceptional records need direct access to the actual bits.
    Direct access to the *old* displaced bits follows from the squares themselves. -/
structure ProbeCover (U : Finset (Table D)) (sq : J → ProbeSquare ι E D)
    (edges bulk disp : Finset E) (old actual : E → ι → Table D) : Prop where
  bulk_sub : bulk ⊆ edges
  disp_sub : disp ⊆ bulk
  bij : Set.BijOn (fun a : (j : J) × Fin (2 ^ (sq j).d) × Fin (2 ^ (sq j).d) =>
    (sq a.1).edge a.2)
    ↑(univ.sigma fun j => squareRecords (sq j).mask) ↑bulk
  bits : ∀ j xy, xy ∈ squareRecords (sq j).mask →
    squareBits (sq j).f (sq j).g (sq j).h xy = old ((sq j).edge xy)
  agree : ∀ e ∈ bulk \ disp, old e = actual e
  hf : ∀ j x i, Has U ((sq j).f x i)
  hg : ∀ j x i, Has U ((sq j).g x i)
  hh : ∀ j x i, Has U ((sq j).h x i)
  direct : ∀ e ∈ disp ∪ (edges \ bulk), ∀ i, FitsExt U {actual e i} 2

/-- `n` counts direct records with both signs: an exceptional record once,
    a displaced bulk record twice. Charge one addition per square and subset. -/
def jointCountCost (sq : J → ProbeSquare ι E D) (p k n : ℕ) : ℕ :=
  4 ^ p * (4 + n * (6 * p + 11 * k + 6) + (12 * k + 2) +
    ∑ j, (squareCountCost (sq j).d p k + (11 * k + 2)))

variable {sq : J → ProbeSquare ι E D} {edges bulk disp : Finset E}
    {old actual : E → ι → Table D}

private theorem ProbeCover.old_fits (C : ProbeCover U sq edges bulk disp old actual) :
    ∀ e ∈ disp, ∀ i, FitsExt U {old e i} 2 := by
  intro e he i
  obtain ⟨⟨j, xy⟩, ha, rfl⟩ := C.bij.surjOn (C.disp_sub he)
  rw [← C.bits j xy (mem_sigma.mp ha).2]
  exact probe_triple_fits (C.hf j xy.1 i) (C.hg j xy.2 i) (C.hh j (xor2 xy.1 xy.2) i)

variable [Fintype ι] [DecidableEq ι]

private def selectedCount (records : Finset E) (bits : E → ι → Table D)
    (s : Finset ι) (b : Bool) (r : Finset D) : ℕ :=
  (records.filter fun e => s ⊆ probeSupport bits b r e).card

private def ProbeSquare.count (q : ProbeSquare ι E D) :=
  selectedCount (squareRecords q.mask) (squareBits q.f q.g q.h)

private theorem ProbeCover.sum_count (C : ProbeCover U sq edges bulk disp old actual)
    (s : Finset ι) (b : Bool) (r : Finset D) :
    ∑ j, (sq j).count s b r = selectedCount bulk old s b r := by
  unfold ProbeSquare.count selectedCount
  rw [← card_sigma]
  refine card_bij (fun a _ => (sq a.1).edge a.2) ?_ ?_ ?_
  · rintro ⟨j, xy⟩ ha
    obtain ⟨hj, hxy⟩ := mem_sigma.mp ha
    obtain ⟨hm, hs⟩ := mem_filter.mp hxy
    refine mem_filter.mpr ⟨C.bij.mapsTo (mem_sigma.mpr ⟨hj, hm⟩), ?_⟩
    simpa only [probeSupport, C.bits j xy hm] using hs
  · intro a ha a' ha' he
    exact C.bij.injOn (mem_sigma.mpr ⟨(mem_sigma.mp ha).1, (mem_filter.mp
      (mem_sigma.mp ha).2).1⟩) (mem_sigma.mpr ⟨(mem_sigma.mp ha').1, (mem_filter.mp
      (mem_sigma.mp ha').2).1⟩) he
  · intro e he
    obtain ⟨he, hs⟩ := mem_filter.mp he
    obtain ⟨⟨j, xy⟩, ha, rfl⟩ := C.bij.surjOn he
    obtain ⟨hj, hm⟩ := mem_sigma.mp ha
    refine ⟨⟨j, xy⟩, mem_sigma.mpr ⟨hj, mem_filter.mpr ⟨hm, ?_⟩⟩, rfl⟩
    simpa only [probeSupport, C.bits j xy hm] using hs

private theorem ProbeCover.correct (C : ProbeCover U sq edges bulk disp old actual)
    (s : Finset ι) (b : Bool) (r : Finset D) :
    selectedCount (disp ∪ (edges \ bulk)) actual s b r + selectedCount bulk old s b r =
      selectedCount edges actual s b r + selectedCount disp old s b r := by
  let f := fun (bits : E → ι → Table D) e =>
    if s ⊆ probeSupport bits b r e then 1 else 0
  have ha : ∑ e ∈ bulk \ disp, f old e = ∑ e ∈ bulk \ disp, f actual e := by
    refine sum_congr rfl fun e he => ?_
    have hs : probeSupport old b r e = probeSupport actual b r e := by
      ext i
      simp only [probeSupport, mem_filter, C.agree e he]
    simp only [f, hs]
  have hd : Disjoint disp (edges \ bulk) := disjoint_of_subset_left C.disp_sub disjoint_sdiff
  unfold selectedCount
  simp only [card_filter, sum_union hd]
  change (∑ e ∈ disp, f actual e) + (∑ e ∈ edges \ bulk, f actual e) +
    (∑ e ∈ bulk, f old e) = (∑ e ∈ edges, f actual e) + ∑ e ∈ disp, f old e
  rw [← sum_sdiff (f := f old) C.disp_sub, ← sum_sdiff (f := f actual) C.bulk_sub,
    ← sum_sdiff (f := f actual) C.disp_sub, ha]
  ac_rfl

/-! A modular array is charged per subset. In particular there is no claim that
    the correction alone is nonnegative, or that it admits an unsigned decoding. -/

private def Modular (U : Finset (Table D)) (p k cost : ℕ)
    (v : Finset ι → Bool → Finset D → ZMod (2 ^ k)) : Prop :=
  ∃ a : Finset ι → Word D k,
    FitsExt U (univ.biUnion fun s => wordSet (a s)) (4 ^ p * cost) ∧
    ∀ s b r, wordZMod (a s) b r = v s b r

private theorem Modular.combine (hc : Fintype.card ι = 2 * p)
    {u v : Finset ι → Bool → Finset D → ZMod (2 ^ k)} {cu cv : ℕ}
    (hu : Modular U p k cu u) (hv : Modular U p k cv v)
    (op : ZMod (2 ^ k) → ZMod (2 ^ k) → ZMod (2 ^ k)) (c : ℕ)
    (step : ∀ {V : Finset (Table D)} (x y : Word D k),
      (∀ i, Has V (x i)) → (∀ i, Has V (y i)) →
        ∃ w : Word D k, FitsExt V (wordSet w) c ∧
          ∀ b r, wordZMod w b r = op (wordZMod x b r) (wordZMod y b r)) :
    Modular U p k (cu + cv + c) (fun s b r => op (u s b r) (v s b r)) := by
  obtain ⟨x, hx, ex⟩ := hu
  obtain ⟨y, hy, ey⟩ := hv
  have hxy := hx.trans (hy.mono_base subset_union_left)
  let V := U ∪ ((univ.biUnion fun s => wordSet (x s)) ∪ (univ.biUnion fun s => wordSet (y s)))
  choose w hw ew using fun s => step (V := V) (x s) (y s)
    (fun i => .inr (mem_union_right _ (mem_union_left _
      (mem_biUnion.mpr ⟨s, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩))))
    (fun i => .inr (mem_union_right _ (mem_union_right _
      (mem_biUnion.mpr ⟨s, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩))))
  have h := FitsExt.fold_finset (U := V) univ (fun s => wordSet (w s)) c
    fun s _ _ hV => (hw s).mono_base hV
  rw [card_univ, Fintype.card_finset, hc, ← four_pow_eq_two_pow] at h
  refine ⟨w, ?_, fun s b r => by rw [ew, ex, ey]⟩
  rw [mul_add, mul_add]
  exact hxy.trans' h

private theorem direct_modular (hc : Fintype.card ι = 2 * p)
    (records : Finset E) (bits : E → ι → Table D)
    (hav : ∀ e ∈ records, ∀ i, FitsExt U {bits e i} 2) (hk : records.card < 2 ^ k) :
    Modular U p k (2 + records.card * (6 * p + 11 * k + 6))
      (fun s b r => selectedCount records bits s b r) := by
  have prep := FitsExt.fold_finset (U := U) records
    (fun e => univ.biUnion fun i => {bits e i}) (Fintype.card ι * 2) (by
      intro e he V hV
      simpa only [card_univ] using FitsExt.fold_finset (U := V) univ (fun i => {bits e i}) 2
        (fun i _ _ h => (hav e he i).mono_base (hV.trans h)))
  obtain ⟨a, ha, ea⟩ := probe_counts_fits hc records bits
    (U := U ∪ records.biUnion fun e => univ.biUnion fun i => {bits e i})
    (fun e he i => .inr (mem_union_right _ (mem_biUnion.mpr ⟨e, he,
      mem_biUnion.mpr ⟨i, mem_univ _, mem_singleton_self _⟩⟩))) hk
  refine ⟨a, (prep.trans' ha).mono_len ?_, fun s b r => by rw [wordZMod, ea]; rfl⟩
  rw [hc]
  calc
    _ ≤ 4 ^ p * (records.card * (2 * p * 2)) + 4 ^ p * (2 + records.card * (2 * p + 11 * k + 6)) :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
    _ = _ := by ring

private theorem ProbeCover.fold (C : ProbeCover U sq edges bulk disp old actual)
    (hc : Fintype.card ι = 2 * p) (hw : ∀ j, 3 * (sq j).d + 1 ≤ k)
    {v : Finset ι → Bool → Finset D → ZMod (2 ^ k)} {c : ℕ} (init : Modular U p k c v)
    (T : Finset J) :
    Modular U p k (c + ∑ j ∈ T, (squareCountCost (sq j).d p k + (11 * k + 2)))
      (fun s b r => v s b r + ↑(∑ j ∈ T, (sq j).count s b r)) := by
  induction T using Finset.induction_on with
  | empty => simpa using init
  | @insert j T hj ih =>
    obtain ⟨a, ha, ea⟩ := square_probe_counts_fits hc (hw j) (sq j).mask (sq j).f (sq j).g
      (sq j).h (C.hf j) (C.hg j) (C.hh j)
    have one : Modular U p k (squareCountCost (sq j).d p k)
        (fun s b r => (sq j).count s b r) :=
      ⟨a, ha, fun s b r => by rw [wordZMod, ea]; rfl⟩
    have step := Modular.combine hc ih one (· + ·) (11 * k + 2) addWord_fits
    simp only [sum_insert hj, Nat.cast_add]
    rw [add_comm (squareCountCost _ _ _ + _), ← add_assoc, ← add_assoc]
    simpa only [add_assoc, add_comm, add_left_comm] using step

/-- Compute all *actual* conjunction counts. The signed direct correction is
    formed first, modulo `2^k`. Only the final count is decoded as a natural;
    the empty conjunction is covered by the same record bound. -/
theorem joint_probe_counts_fits (C : ProbeCover U sq edges bulk disp old actual)
    (hc : Fintype.card ι = 2 * p) (hw : ∀ j, 3 * (sq j).d + 1 ≤ k)
    (hk : edges.card < 2 ^ k) :
    ∃ a : Finset ι → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (a s))
        (jointCountCost sq p k (2 * disp.card + (edges \ bulk).card)) ∧
      ∀ s b r, wordNat (a s) b r = (edges.filter fun e => s ⊆ probeSupport actual b r e).card := by
  have hsub : disp ∪ (edges \ bulk) ⊆ edges :=
    union_subset (C.disp_sub.trans C.bulk_sub) sdiff_subset
  have pos := direct_modular hc _ _ C.direct (lt_of_le_of_lt (card_le_card hsub) hk)
  have neg := direct_modular hc _ _ C.old_fits
    (lt_of_le_of_lt (card_le_card (C.disp_sub.trans C.bulk_sub)) hk)
  have correction := Modular.combine hc pos neg (· - ·) (12 * k + 2) subWord_fits
  obtain ⟨a, ha, ea⟩ := C.fold hc hw correction univ
  refine ⟨a, ha.mono_len (le_of_eq ?_), fun s b r => ?_⟩
  · rw [card_union_of_disjoint (disjoint_of_subset_left C.disp_sub disjoint_sdiff), jointCountCost]
    ring
  · have h := ea s b r
    dsimp only at h
    rw [C.sum_count] at h
    have hex : wordZMod (a s) b r = ↑(selectedCount edges actual s b r) := by
      rw [h, sub_add_eq_add_sub, ← Nat.cast_add, C.correct, Nat.cast_add, add_sub_cancel_right]
    have hv := congrArg ZMod.val hex
    unfold wordZMod selectedCount at hv
    rwa [ZMod.val_natCast_of_lt (wordNat_lt _ _ _),
      ZMod.val_natCast_of_lt (lt_of_le_of_lt (card_filter_le _ _) hk)] at hv

/-- One program for all bins, with a single inversion independent of the
    number of descriptions, their scales, and the number of displacements. -/
theorem joint_probe_histogram_fits (C : ProbeCover U sq edges bulk disp old actual)
    (hc : Fintype.card ι = 2 * p) (hw : ∀ j, 3 * (sq j).d + 1 ≤ k)
    (hk : edges.card < 2 ^ k) :
    ∃ out : Finset ι → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (out s))
        (jointCountCost sq p k (2 * disp.card + (edges \ bulk).card) + p * 4 ^ p * (12 * k + 2)) ∧
      ∀ s b r, wordNat (out s) b r = (edges.filter fun e => probeSupport actual b r e = s).card := by
  obtain ⟨a, ha, ea⟩ := joint_probe_counts_fits C hc hw hk
  obtain ⟨out, ho, eo⟩ := edge_histogram_fits hc edges (probeSupport actual) a
    (U := U ∪ univ.biUnion fun s => wordSet (a s)) (fun s i => .inr (mem_union_right _
      (mem_biUnion.mpr ⟨s, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩))) ea
  exact ⟨out, ha.trans' ho, eo⟩

omit [DecidableEq E] [Fintype ι] [DecidableEq ι] in
/-- The entire histogram, including preparation of exceptional bits, costs
    linearly in the sum of the side lengths and the number of direct records,
    times `4^p` and a quadratic in the common word width. -/
theorem jointProbeCost_le (sq : J → ProbeSquare ι E D) (n : ℕ)
    (hp : p ≤ k) (hw : ∀ j, 3 * (sq j).d + 1 ≤ k) :
    jointCountCost sq p k n + p * 4 ^ p * (12 * k + 2) ≤
      4 ^ p * ((1 + n + ∑ j, 2 ^ (sq j).d) * (100 * (k + 1) ^ 2)) := by
  have hs : ∑ j, (squareCountCost (sq j).d p k + (11 * k + 2)) ≤
      (∑ j, 2 ^ (sq j).d) * (100 * (k + 1) ^ 2) := by
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    let d := (sq j).d
    have hd : d ≤ k := by have := hw j; dsimp [d]; omega
    have h1 : 8 + (11 * k + 2) ≤ 2 ^ d * (8 + (11 * k + 2)) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : 3 * (2 + 2 * p) + (24 * k ^ 2 + (36 * d + 19) * k + 6 * d + 12) +
        (8 + (11 * k + 2)) ≤ 100 * (k + 1) ^ 2 := by nlinarith
    unfold squareCountCost
    refine le_trans ?_ (Nat.mul_le_mul_left (2 ^ d) h2)
    dsimp only [d] at h1 ⊢
    nlinarith only [h1]
  have h0 : 4 + (12 * k + 2) + p * (12 * k + 2) ≤ 100 * (k + 1) ^ 2 := by nlinarith
  have hn : 6 * p + 11 * k + 6 ≤ 100 * (k + 1) ^ 2 := by nlinarith
  unfold jointCountCost
  rw [mul_comm p (4 ^ p), mul_assoc, ← mul_add, add_mul (1 + n), add_mul 1, one_mul]
  apply Nat.mul_le_mul_left
  have := Nat.mul_le_mul_left n hn
  omega

end
end Multi.AdjacentReversal.Histogram
