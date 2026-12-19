module

public import Codes
public import Dictionary
public import Charge
public import Synthesis
public import Verifier
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace Multi
noncomputable section
open Finset
open scoped Classical

variable {V D : Type} {S : V → Finset D} {A : Finset (Finset D)} {E : Finset (Finset V)}

/-- Equality of the two optima in threshold form, even below the number of outputs. -/
theorem exact_cost (hs : Separates S) (hg : Graph E) (ha : Dictionary S A) (s : ℕ) :
    Fits (targets S A E) s ↔ ∃ C, Cover E C ∧ A.card + E.card + C.card ≤ s := by
  constructor
  · rintro ⟨l,hp,hl,ht⟩
    have incl : targets S A E ⊆ l.toFinset := fun f hf =>
      (ht f hf).resolve_left (target_paid hs hg ha hf)
    obtain ⟨C,hc,sz⟩ := charge hs hg ha hp.parents incl
    exact ⟨C,hc,sz.trans (l.toFinset_card_le.trans hl)⟩
  · rintro ⟨C,hc,sz⟩
    obtain ⟨l,hp,hl,ht⟩ := synthesize hs hg ha hc
    exact ⟨l,hp,hl.trans sz,ht⟩

/-- Sort supports by their increasing lists of coordinate numbers. Only
    masks in the supplied family are sorted, never all subsets of vertices. -/
def ordered (idx : V → ℕ) (B : Finset (Finset V)) : List (Finset V) :=
  let key := fun a : Finset V => (a.image idx).sort (· ≤ ·)
  B.toList.mergeSort fun a b => decide (key a ≤ key b)

@[simp] theorem ordered_mem (idx : V → ℕ) (B : Finset (Finset V)) (a : Finset V) :
    a ∈ ordered idx B ↔ a ∈ B := by simp [ordered]

@[simp] theorem ordered_length (idx : V → ℕ) (B : Finset (Finset V)) :
    (ordered idx B).length = B.card := by simp [ordered]

/-- Concatenate the two lists, evaluating every column on the entire cube. -/
def emit (idx : D → ℕ) (idv : V → ℕ) (S : V → Finset D)
    (A : Finset (Finset D)) (E : Finset (Finset V)) : List (Bits D) :=
  (ordered idx A).map (fun a => printBits (mono a)) ++
    (ordered idv E).map (fun e => printBits (edge S e))

theorem emit_length (idx : D → ℕ) (idv : V → ℕ) :
    (emit idx idv S A E).length = A.card + E.card := by simp [emit]

private theorem emit_targets (idx : D → ℕ) (idv : V → ℕ) :
    ((emit idx idv S A E).map readBits).toFinset = targets S A E := by
  ext f
  simp [emit, targets, Function.comp_def]

theorem emit_correct (idx : D → ℕ) (idv : V → ℕ) (s : ℕ) :
    realizes (emit idx idv S A E) s ↔ Fits (targets S A E) s := by
  rw [realizes, emit_targets]

/-- The decoded target set has as many members as the list has columns,
    so no two printed truth tables coincide. -/
theorem emit_nodup (idx : D → ℕ) (idv : V → ℕ) (hs : Separates S) (hg : Graph E) :
    (emit idx idv S A E).Nodup := by
  let decoded := (emit idx idv S A E).map readBits
  have h : decoded.toFinset.card = decoded.length := by
    unfold decoded
    rw [emit_targets, count_targets hs hg, List.length_map, emit_length]
  exact List.Nodup.of_map readBits
    ((Multiset.toFinset_card_eq_card_iff_nodup (m := Multiset.ofList decoded)).mp h)

/-- A nonempty conjunction of positive variables, with an optional guard. -/
def Positive (u : Bits D) : Prop :=
  ∃ a : Finset D, a.Nonempty ∧ (u = printBits (mono a) ∨ u = printBits (both (guard D) (mono a)))

theorem emit_positive (idx : D → ℕ) (idv : V → ℕ) (hs : Separates S)
    (hg : Graph E) (ha : Dictionary S A) : ∀ u ∈ emit idx idv S A E, Positive u := by
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · obtain ⟨a,hm,rfl⟩ := List.mem_map.mp h
    exact ⟨a,card_pos.mp (lt_of_lt_of_le (by decide) (ha.small a ((ordered_mem ..).mp hm))),.inl rfl⟩
  · obtain ⟨e,hm,rfl⟩ := List.mem_map.mp h
    have he := (ordered_mem ..).mp hm
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by rw [hg e he]; decide)
    refine ⟨e.biUnion S, nonempty_iff_ne_empty.mpr ?_, .inr rfl⟩
    intro hz
    apply hs v ∅ (by simp) (by simp)
    have sub := subset_biUnion_of_mem S hv
    rw [hz] at sub
    exact sub.trans (empty_subset _)

variable {n : ℕ}

def index (p : CodeBit n) := p.1.val * 32 + p.2.val

def aux (n : ℕ) := dictionaryOf (code n) 128 index

theorem aux_spec (hn : 2 ≤ n) : Dictionary (code n) (aux n) ∧ (aux n).card ≤ 512*n := by
  have hinj : Function.Injective (index (n := n)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp only [index] at h
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have hidx (p : CodeBit n) : index p < 128 * (Nat.log 2 (Fintype.card (Fin n)) + 1) := by
    rw [Fintype.card_fin]; unfold index; omega
  simpa only [aux, Fintype.card_fin] using
    dictionaryOf_spec (code n) 128 index (by simpa using hn) hinj hidx

theorem aux_nonempty (hn : 2 ≤ n) : (aux n).Nonempty := by
  let v : Fin n := ⟨0,by omega⟩
  let w := Greedy.build (Nat.log 2 n + 1) n (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le v
  let i : Fin (4 * (Nat.log 2 n + 1)) := ⟨0,by omega⟩
  let j : Fin (4 * (Nat.log 2 n + 1)) := ⟨1,by omega⟩
  have hi : (i,w i) ∈ code n v := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hj : (j,w j) ∈ code n v := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rcases (aux_spec hn).1.complete v with h | h
  · have he := card_le_one.mp h _ hi _ hj
    have : i = j := congrArg Prod.fst he
    exact (show (0 : ℕ) ≠ 1 by decide) (congrArg Fin.val this) |>.elim
  · exact ⟨_,h⟩

def columns (E : Finset (Finset (Fin n))) := emit index Fin.val (code n) (aux n) E

def base (E : Finset (Finset (Fin n))) := (aux n).card + E.card

theorem columns_length (E : Finset (Finset (Fin n))) : (columns E).length = base E :=
  emit_length ..

/-- One list of distinct positive conjunctions per graph, valid at every budget. -/
theorem vertex_cover (hn : 2 ≤ n) {G : Finset (Finset (Fin n))} (hg : Graph G) :
    columns G ≠ [] ∧ (columns G).Nodup ∧ (∀ u ∈ columns G, Positive u) ∧
    (columns G).length = base G ∧ base G ≤ 512*n + G.card ∧
    rows (CodeBit n) ≤ 2 * (2*n)^128 ∧
    ∀ s, realizes (columns G) s ↔ ∃ C, Cover G C ∧ base G + C.card ≤ s := by
  obtain ⟨ha,hs⟩ := aux_spec hn
  refine ⟨?_, emit_nodup _ _ (code_separates n) hg, emit_positive _ _ (code_separates n) hg ha,
    columns_length _, Nat.add_le_add_right hs _, code_rows_le hn, fun s => ?_⟩
  · apply List.ne_nil_of_length_pos
    rw [columns_length, base]
    have := card_pos.mpr (aux_nonempty hn); omega
  · exact (emit_correct ..).trans (exact_cost (code_separates n) hg ha s)

/-- A relative cover gap 1/d on graphs with at most 2n edges and k ≥ n/2
    gives a relative gap 1/(1030d) on the entire gate count, not just extras. -/
theorem transfer_gap (hn : 2 ≤ n) {G : Finset (Finset (Fin n))} (hg : Graph G)
    (hm : G.card ≤ 2*n) (k d : ℕ) (hk : n ≤ 2*k)
    (h : ∀ C, Cover G C → (d+1)*k < d*C.card) :
    ∀ s, realizes (columns G) s → (1030*d+1)*(base G + k) < (1030*d)*s := by
  intro s hs
  obtain ⟨_, _, _, _, _, _, hcost⟩ := vertex_cover hn hg
  obtain ⟨C,hc,hsize⟩ := (hcost s).mp hs
  have hbase : base G + k ≤ 1030*k := by
    unfold base; have := (aux_spec hn).2; omega
  have hm' := Nat.mul_le_mul_left (1030*d) hsize
  have hd := h C hc
  linarith only [hbase,hm',hd]

end
end Multi
