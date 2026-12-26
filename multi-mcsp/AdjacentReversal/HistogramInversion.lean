module

public import AdjacentReversal.WHT

@[expose] public section
namespace Multi.AdjacentReversal.Histogram
noncomputable section
open Finset Classical

attribute [local instance] tableEq

/-! Theorem 11, other edge statistics. A bin is the set of endpoint bits that are one. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Counts of records satisfying each conjunction of selected bits. -/
def totals (h : Finset ι → ℕ) (s : Finset ι) : ℕ := ∑ t : Finset ι with s ⊆ t, h t

/-- The only bins written in the pass for `i`; every source `insert i s` is unchanged. -/
def targets (i : ι) : Finset (Finset ι) := (univ.erase i).powerset

theorem mem_targets {i : ι} {s : Finset ι} : s ∈ targets i ↔ i ∉ s := by
  simp [targets, subset_erase]

def pass (i : ι) (a : Finset ι → ℕ) (s : Finset ι) : ℕ :=
  if s ∈ targets i then a s - a (insert i s) else a s

/-- Apply the list of passes from right to left, updating the entire array at each step. -/
def passes (bits : List ι) (a : Finset ι → ℕ) : Finset ι → ℕ := bits.foldr pass a

/-- One subtraction for each target, including updates where the subtrahend is zero. -/
def updates (bits : List ι) : ℕ := (bits.map fun i => (targets i).card).sum

/-- After processing `done`, a contributing bin must match `s` exactly on `done`
    and can be any superset on the remaining bits. -/
def stage (h : Finset ι → ℕ) (done s : Finset ι) : ℕ :=
  ∑ t : Finset ι, if s ⊆ t ∧ (∀ j ∈ done, j ∈ t → j ∈ s) then h t else 0

private theorem stage_univ (h : Finset ι → ℕ) : stage h univ = h := by
  funext s
  have heq (t : Finset ι) : (s ⊆ t ∧ (∀ j ∈ (univ : Finset ι), j ∈ t → j ∈ s)) ↔ s = t := by
    constructor
    · exact fun ⟨h₁, h₂⟩ => Subset.antisymm h₁ (fun j hj => h₂ j (mem_univ j) hj)
    · rintro rfl
      exact ⟨Subset.rfl, fun _ _ hj => hj⟩
  simp only [stage, heq, sum_ite_eq]
  exact ite_eq_left (mem_univ s)

/-- Partition the previous sum by the fresh bit. In particular subtraction never truncates. -/
theorem stage_split (h : Finset ι → ℕ) {done s : Finset ι} {i : ι}
    (hfresh : i ∉ done) (hmiss : i ∉ s) :
    stage h done s = stage h (insert i done) s + stage h done (insert i s) := by
  unfold stage
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have same : (∀ j ∈ done, j ∈ t → j ∈ insert i s) ↔ (∀ j ∈ done, j ∈ t → j ∈ s) := by
    refine ⟨fun hj j hd ht => ?_, fun hj j hd ht => mem_insert_of_mem (hj j hd ht)⟩
    exact (mem_insert.mp (hj j hd ht)).resolve_left (fun e => hfresh (e ▸ hd))
  simp only [same, forall_mem_insert, insert_subset_iff]
  by_cases hi : i ∈ t <;> simp [hi, hmiss]

theorem passes_stage (h : Finset ι → ℕ) {bits : List ι} (hn : bits.Nodup) :
    passes bits (totals h) = stage h bits.toFinset := by
  induction bits with
  | nil => funext s; simp [passes, totals, stage, sum_filter]
  | cons i bits ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    change pass i (passes bits (totals h)) = _
    rw [ih hn, List.toFinset_cons]
    funext s
    by_cases hs : i ∈ s
    · simp [pass, mem_targets, hs, stage]
    · rw [pass, ite_eq_left (mem_targets.mpr hs), stage_split h (by simpa using hi) hs,
        Nat.add_sub_cancel]

/-- Every actual subtraction in a repetition-free run has nonnegative integer result. -/
theorem passes_safe (h : Finset ι → ℕ) {bits : List ι} (hn : bits.Nodup)
    {i : ι} (hi : i ∉ bits) {s : Finset ι} (hs : s ∈ targets i) :
    passes bits (totals h) (insert i s) ≤ passes bits (totals h) s := by
  rw [passes_stage h hn, stage_split h (by simpa using hi) (mem_targets.mp hs)]
  exact Nat.le_add_left _ _

theorem updates_eq (bits : List ι) : updates bits = bits.length * 2 ^ (Fintype.card ι - 1) := by
  induction bits with
  | nil => simp [updates]
  | cons i bits ih =>
    change (targets i).card + updates bits = _
    rw [ih, targets, card_powerset, card_erase_of_mem (mem_univ i), card_univ,
      List.length_cons, Nat.succ_mul, add_comm]

/-- Any order of all bits inverts the superset sums simultaneously, even on the zero-bit cube. -/
theorem inversion (h : Finset ι → ℕ) {bits : List ι} (hn : bits.Nodup)
    (hall : bits.toFinset = univ) :
    passes bits (totals h) = h ∧ updates bits = Fintype.card ι * 2 ^ (Fintype.card ι - 1) := by
  rw [passes_stage h hn, hall, stage_univ, updates_eq, ← List.toFinset_card_of_nodup hn,
    hall, card_univ]
  exact ⟨rfl, rfl⟩

private theorem pair_cost (p : ℕ) : 2 * p * 2 ^ (2 * p - 1) = p * 4 ^ p := by
  cases p with
  | zero => simp
  | succ p =>
    rw [show 2 * (p + 1) - 1 = 2 * p + 1 by omega, pow_succ, pow_mul, pow_succ]
    ring

/-- For two `p`-bit endpoints there are exactly `p * 4^p` subtractions. -/
theorem endpoint_inversion {p : ℕ} (hc : Fintype.card ι = 2 * p) (h : Finset ι → ℕ) :
    passes univ.toList (totals h) = h ∧ updates (univ : Finset ι).toList = p * 4 ^ p := by
  simpa only [hc, pair_cost] using inversion h (nodup_toList univ) (toList_toFinset univ)

/-- `probe e` gives the combined support of the endpoint strings for record `e`.
    Different records can have identical strings. -/
def histogram {E : Type} (edges : Finset E) (probe : E → Finset ι) (s : Finset ι) : ℕ :=
  (edges.filter fun e => probe e = s).card

theorem totals_histogram {E : Type} (edges : Finset E) (probe : E → Finset ι) (s : Finset ι) :
    totals (histogram edges probe) s = (edges.filter fun e => s ⊆ probe e).card := by
  let bins := (univ : Finset (Finset ι)).filter fun t => s ⊆ t
  have hm : Set.MapsTo probe ↑(edges.filter fun e => s ⊆ probe e) ↑bins := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun t ht => ?_
  unfold histogram
  congr 1
  ext e
  simp only [mem_filter]
  exact ⟨fun ⟨he, heq⟩ => ⟨⟨he, heq ▸ (mem_filter.mp ht).2⟩, heq⟩,
    fun ⟨⟨he, _⟩, heq⟩ => ⟨he, heq⟩⟩

/-! Realize the passes on the charged basis. Only the missing-bit targets need new words. -/

variable {D : Type} {k : ℕ} {U : Finset (Table D)}

private theorem pass_fits (i : ι) (a : Finset ι → Word D k) (ha : ∀ s j, Has U (a s j))
    (hsafe : ∀ s ∈ targets i, ∀ b r, wordNat (a (insert i s)) b r ≤ wordNat (a s) b r) :
    ∃ out : Finset ι → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (out s)) ((targets i).card * (12 * k + 2)) ∧
      ∀ s b r, wordNat (out s) b r = pass i (fun t => wordNat (a t) b r) s := by
  choose diff hfit hval using fun s =>
    subWord_fits (a s) (a (insert i s)) (ha s) (ha (insert i s))
  let out := fun s => if s ∈ targets i then diff s else a s
  have hd := FitsExt.fold_finset (U := U) (targets i) (fun s => wordSet (diff s)) (12 * k + 2)
    fun s _ _ hU => (hfit s).mono_base hU
  refine ⟨out, ?_, fun s b r => ?_⟩
  · rw [← Nat.add_zero ((targets i).card * (12 * k + 2))]
    apply hd.trans'
    apply FitsExt.refl
    intro g hg
    obtain ⟨s, _, hg⟩ := mem_biUnion.mp hg
    by_cases hs : s ∈ targets i
    · rw [show out s = diff s from ite_eq_left hs] at hg
      exact .inr (mem_union_right _ (mem_biUnion.mpr ⟨s, hs, hg⟩))
    · rw [show out s = a s from ite_eq_right hs] at hg
      obtain ⟨j, _, rfl⟩ := mem_image.mp hg
      exact (ha s j).mono subset_union_left
  · by_cases hs : s ∈ targets i
    · simp only [out, pass, hs, ↓reduceIte]
      have hv := hval s b r
      unfold wordZMod at hv
      rw [← Nat.cast_sub (hsafe s hs b r)] at hv
      have hv' := congrArg ZMod.val hv
      rwa [ZMod.val_natCast_of_lt (wordNat_lt _ _ _),
        ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (wordNat_lt _ _ _))] at hv'
    · simp [out, pass, hs]

/-- Given the conjunction counts as available unsigned words, recover *all* histogram
    words at once. No extra width or sign bit is needed for intermediate values. -/
theorem passes_fits (h : Bool → Finset D → Finset ι → ℕ) (a : Finset ι → Word D k)
    (ha : ∀ s j, Has U (a s j)) (hv : ∀ s b r, wordNat (a s) b r = totals (h b r) s)
    {bits : List ι} (hn : bits.Nodup) :
    ∃ out : Finset ι → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (out s)) (updates bits * (12 * k + 2)) ∧
      ∀ s b r, wordNat (out s) b r = passes bits (totals (h b r)) s := by
  induction bits with
  | nil =>
    refine ⟨a, (FitsExt.refl ?_).mono_len (Nat.zero_le _), hv⟩
    intro g hg
    obtain ⟨s, _, hg⟩ := mem_biUnion.mp hg
    obtain ⟨j, _, rfl⟩ := mem_image.mp hg
    exact ha s j
  | cons i bits ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨cur, hc, hcur⟩ := ih hn
    let V := U ∪ univ.biUnion fun s => wordSet (cur s)
    have hav : ∀ s j, Has V (cur s j) := fun s j =>
      .inr (mem_union_right _ (mem_biUnion.mpr ⟨s, mem_univ s, mem_image_of_mem _ (mem_univ j)⟩))
    obtain ⟨out, ho, hval⟩ := pass_fits i cur hav (by
      intro s hs b r
      rw [hcur, hcur]
      exact passes_safe _ hn hi hs)
    refine ⟨out, (hc.trans' ho).mono_len (le_of_eq ?_), fun s b r => ?_⟩
    · change _ = ((targets i).card + updates bits) * _
      rw [add_mul, add_comm]
    · rw [hval]
      simp only [hcur, passes, List.foldr_cons]

/-- A common circuit for the histogram of edge records, starting from the selected-bit
    counts. The bound is zero for `p = 0`, when the unique count already is the histogram. -/
theorem edge_histogram_fits {E : Type} {p : ℕ} (hc : Fintype.card ι = 2 * p)
    (edges : Finset E) (probe : Bool → Finset D → E → Finset ι) (a : Finset ι → Word D k)
    (ha : ∀ s j, Has U (a s j))
    (hv : ∀ s b r, wordNat (a s) b r = (edges.filter fun e => s ⊆ probe b r e).card) :
    ∃ out : Finset ι → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (out s)) (p * 4 ^ p * (12 * k + 2)) ∧
      ∀ s b r, wordNat (out s) b r = (edges.filter fun e => probe b r e = s).card := by
  let h := fun b r => histogram edges (probe b r)
  obtain ⟨out, ho, hval⟩ := passes_fits h a ha (fun s b r =>
    (hv s b r).trans (totals_histogram edges (probe b r) s).symm) (nodup_toList univ)
  rw [updates_eq, length_toList, card_univ, hc, pair_cost] at ho
  refine ⟨out, ho, fun s b r => ?_⟩
  rw [hval, (endpoint_inversion hc (h b r)).1]
  rfl

end
end Multi.AdjacentReversal.Histogram
