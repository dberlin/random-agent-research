module

public import BinaryVisitCost

@[expose] public section
noncomputable section
namespace LeakyCovers.GrowingVisit
open Filter GrowingErosion RawHistories BinaryRow BinaryRadix BinaryVisitCost
open scoped Classical

/-! Corollary 7.1. Charge the binary traversal before filtering, including
materializing the retained views once. Counts are data-bit operations, index
pushes, visits, coefficient requests and cells read or written, not a bound
on Lean's runtime or the cost of scoring the resulting list. -/

section Generation
variable {d Q k L : ℕ}

/-- Payload size as a sum of the actual word lengths, preserving repetitions. -/
def outputBits (ws : List (Raw (List Bool) k L)) : ℕ :=
  (ws.map fun w => ∑ i, ∑ j, (w i j).length).sum

theorem outputBits_encode {J : Type*} [Field J] (m : Codec J d) (ws : List (Raw J k L)) :
    outputBits (ws.map m.encode) = ws.length * width d k L := by
  have len (x : J) : (m.word x).length = d := (m.enc x).property
  simp only [outputBits, List.map_map, Function.comp_def, Codec.encode, len,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, List.map_const',
    List.sum_replicate, width]
  ring

/-- Each retained view is backed by a full-width DFS leaf. These are the
additional reads if its words are requested once each after filtering. -/
def Backed (d : ℕ) (v : Raw (List Bool) k L) : Prop :=
  ∃ xs : List Bool, xs.length = width d k L ∧ ∀ i j,
    Read xs (offset d i j) d [] (v i j) (offset d i j + d) d

private theorem backed_run {bs : List Bool} {sites : Fin Q → List Bool}
    {n xs s a t z b} (r : Run (L := L) d k bs sites n xs s a t z b)
    (len : xs.length + n = width d k L) (old : ∀ v ∈ s.1, Backed d v) :
    ∀ v ∈ t.1, Backed d v := by
  induction r with
  | @leaf ys s _ _ _ _ =>
    simp only [visit]
    split
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨ys, len, fun i j => (decode_cost ys len i j).1⟩
      · exact old v hv
    · exact old
  | branch _ _ left right =>
    exact right (by rw [List.length_cons]; omega) (left (by rw [List.length_cons]; omega) old)

/-- Exact additional cells traversed for one full view, including skipped prefixes. -/
def outputReads (d k L : ℕ) : ℕ :=
  ∑ i : Fin L, ∑ j : Fin (k+1), (offset d i j + d)

theorem outputReads_le (d k L : ℕ) : outputReads d k L ≤ L * ((k+1) * width d k L) := by
  let xs := List.replicate (width d k L) false
  calc
    _ ≤ ∑ _i : Fin L, ∑ _j : Fin (k+1), width d k L := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (decode_cost xs List.length_replicate i j).2
    _ = _ := by simp

/-- `data` already includes the one modulus search. The DFS contributes one
visit per leaf and one push per edge. Per survivor charge both list spines,
one request per coefficient, its read traversal, and the copied payload. -/
def total (d data rows : ℕ) (b : Reads) (ws : List (Raw (List Bool) k L)) :=
  let w := width d k L
  data + (b.cells + b.copies) + b.requests + rows + 2^w + 2*(2^w-1) +
    ws.length * (2 + L*(k+1) + outputReads d k L) + outputBits ws

/-- An input-independent ceiling, padding both visits and output to all leaves. -/
def ceiling (d Q k L : ℕ) :=
  let w := width d k L
  let setup := 2^d * (2^(d/2+1)-2) * ((d+1) + (d+1)*(d/2))
  setup + 2^w * (L * (rowBound d Q k + lookupBound d Q k w + Q*(k+1) + 1) +
    3 + (2 + L*(k+1) + outputReads d k L) + w)

/-- The bill is witnessed by the actual canonical program, not a choice of
cheap counters. The ranking, sites and field interpretation are uniform over
all rows, and the output is exactly the ordered sequence used for scoring. -/
def Accounted (hq : Q ≤ 2^d) (k L cost : ℕ) : Prop :=
  ∃ (J : Type) (_ : Field J) (_ : Fintype J) (_ : DecidableEq J)
    (size : Fintype.card J = 2^d) (m : Codec J d) (nodes : Fin Q ↪ J)
    (s : State k L) (b : Reads),
    let w := width d k L
    let sites := fun i : Fin Q => (alphabet d (Fin.castLE hq i)).val
    let t := BinaryRadix.canonical hq k L
    let a := HistoryFilter.generate nodes (m.rank size) k L
    let r := (RowComparisons.generate nodes (m.rank size) k L).2
    Traversal (fun z ys => visit m.bs sites z (decode d k L ys)) w [] ([], 0) s
      (2^w) (2*(2^w-1)) w w ∧
    Run d k m.bs sites w [] ([], 0) ⟨0,0,0,0,0⟩ s r b ∧
    t = (some s.1.reverse, (BinaryRemainder.findBits d).2 + s.2) ∧
    s.1.reverse = a.kept.map m.encode ∧ r.rows = a.rows ∧ r.rows ≤ 2^w * L ∧
    b.requests = r.evaluations * (k+1) ∧
    (∀ v ∈ s.1.reverse, Backed d v) ∧
    outputBits s.1.reverse = Fintype.card (IteratedErosion.Trials nodes k L) * w ∧
    outputBits s.1.reverse ≤ 2^w * w ∧
    cost = total d t.2 r.rows b s.1.reverse

theorem canonical_cost (J : Type) [Field J] [Fintype J] [DecidableEq J] [Algebra (ZMod 2) J]
    (hd : 0 < d) (size : Fintype.card J = 2^d) (hq : Q ≤ 2^d) (k L : ℕ) :
    ∃ cost, Accounted hq k L cost ∧ cost ≤ ceiling d Q k L := by
  obtain ⟨m, nodes, spec⟩ := BinaryVisitCost.canonical_spec hd size hq
  obtain ⟨out, count, rows, _, _, _, _, _, s, b, walk, run, eq, requests, _, _, req,
    _, _, _, _, bill⟩ := spec k L
  let a := HistoryFilter.generate nodes (m.rank size) k L
  let w := width d k L
  have kept : a.kept.length ≤ 2^w := by
    unfold a
    rw [(HistoryFilter.generate_spec nodes (m.rank size) k L).1]
    apply (List.length_filter_le ..).trans
    rw [(HistoryFilter.candidates_spec (m.rank size) k L).2.2, size, ← pow_mul, ← Nat.mul_assoc]
    exact le_rfl
  have output : s.1.reverse = a.kept.map m.encode := by
    rw [eq] at out
    exact Option.some.inj out
  have bits : outputBits s.1.reverse = a.kept.length * w := by
    rw [output, outputBits_encode]
  have bound := bits.trans_le (Nat.mul_le_mul_right w kept)
  refine ⟨_, ⟨J, inferInstance, inferInstance, inferInstance, size, m, nodes, s, b,
    walk, run, eq, output, count, count.trans_le rows, requests, ?_, ?_, bound, rfl⟩, ?_⟩
  · intro v hv
    exact backed_run run (by simp) (by simp) v (List.mem_reverse.mp hv)
  · rw [bits, HistoryFilter.emitted_length]
  · have len : s.1.reverse.length ≤ 2^w := by rw [output, List.length_map]; exact kept
    have accesses := req.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rows))
    have data := bill.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ rows) _)
    unfold total ceiling
    dsimp only
    apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add data accesses) (count.trans_le rows)) _)
      (Nat.mul_le_mul_left 2 (Nat.sub_le _ 1))) (Nat.mul_le_mul_right _ len)) bound).trans
    unfold w
    exact le_of_eq (by ring)

end Generation

/-! Numerical bounds at the actual integer parameters. -/

private theorem ceiling_le {l d Q k L : ℕ} (large : 5 ≤ l) (degree : d+1 ≤ l)
    (many : 2 ≤ Q) (nodes : Q ≤ 2^l) (pairs : Q.choose 2 ≤ 2^l)
    (cols : k+1 ≤ 2^l) (stages : L ≤ 2^l) (bits : width d k L ≤ 2^l) :
    ceiling d Q k L ≤ 2^(width d k L + 6*l) := by
  let N := 2^l
  have big : 32 ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have small : d+1 ≤ N := degree.trans Nat.lt_two_pow_self.le
  have field : 2^d ≤ N := Nat.pow_le_pow_right (by decide) (by omega)
  have tests : 2^(d/2+1)-2 ≤ N := (Nat.sub_le ..).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have setup : (d+1) + (d+1)*(d/2) ≤ N*N := by
    rw [Nat.add_comm, ← Nat.mul_succ]
    exact Nat.mul_le_mul small (by omega)
  have reads := (outputReads_le d k L).trans (Nat.mul_le_mul stages (Nat.mul_le_mul cols bits))
  let w := width d k L
  have dk : d ≤ N := by omega
  have kk : k ≤ N := by omega
  have p : 0 < 2^w := Nat.pow_pos (by decide)
  simp only [ceiling, rowBound, lookupBound, ite_eq_right (by omega : ¬ Q ≤ 1), fee]
  calc
    _ ≤ N * N * (N*N) + 2^w * (N * (N*N*N + N*N*(2*(N*N)) + N*(N*2) +
        N*N*(N+N) + N*N + 1) + 3 + (2 + N*N + N*(N*N)) + N) := by gcongr
    _ ≤ 2^w * (N^4 + (N * (N*N*N + N*N*(2*(N*N)) + N*(N*2) +
        N*N*(N+N) + N*N + 1) + 3 + (2 + N*N + N*(N*N)) + N)) := by
      rw [Nat.mul_add (2^w) (N^4)]
      exact Nat.add_le_add_right ((show N*N*(N*N) = N^4 by ring).trans_le
        (Nat.le_mul_of_pos_left _ p)) _
    _ ≤ 2^w * N^6 := by
      apply Nat.mul_le_mul_left
      have power (i : ℕ) (hi : i ≤ 5) : N^i ≤ N^5 := Nat.pow_le_pow_right (by omega) hi
      have one := power 0 (by decide)
      have first := power 1 (by decide)
      have last : 32 * N^5 ≤ N^6 := by rw [pow_succ N 5, mul_comm 32]; gcongr
      ring_nf
      rw [pow_zero] at one
      rw [pow_one] at first
      have := power 2 (by decide)
      have := power 3 (by decide)
      have := power 4 (by decide)
      omega
    _ = _ := by rw [pow_add, Nat.mul_comm 6, pow_mul]

variable {C l : ℕ} {a : ℝ}

/-- All fixed factors are absorbed using the schedule, with no external
polynomial-time hypothesis. Even the square can pay for every pair sweep. -/
theorem eventual_cost (C : ℕ) (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, ∃ (hq : q l ≤ 2^(l-1)) (cost : ℕ),
      Accounted hq (h l) (steps C a l) cost ∧
      cost ≤ 2^(width (l-1) (h l) (steps C a l) + 6*l) ∧
      cost ≤ 2^(removed C a l / 8) ∧
      ∀ n : ℕ, 2^l ≤ n → cost^2 * 2^(n - removed C a l + 1) ≤ 2^(n - target C a l / 4) := by
  filter_upwards [eventual_conditions C ap al, eventually_ge_atTop 5, overhead 16,
    (stages_grow C ap al).eventually (eventually_ge_atTop 6)] with l ok large cheap enough
  let J := GaloisField 2 (l-1)
  have card : Nat.card J = 2^(l-1) := GaloisField.card 2 (l-1) (by omega)
  let _ : Finite J := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
  let _ : Fintype J := Fintype.ofFinite _
  have size : Fintype.card J = 2^(l-1) := by rwa [Nat.card_eq_fintype_card] at card
  obtain ⟨nodes⟩ := FieldMenu.nodes_exist (I := J) (q := q l) (by rw [size]; exact ok.collisions)
  have hq : q l ≤ 2^(l-1) := by
    simpa only [Fintype.card_fin, size] using Fintype.card_le_of_embedding nodes
  obtain ⟨cost, run, bill⟩ := canonical_cost J (by omega) size hq (h l) (steps C a l)
  have pool : M l ≤ 2^l := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have cols : h l + 1 ≤ q l := (Nat.le_mul_of_pos_left _ (by omega : 0 < 16*l)).trans cheap
  have pairs : (q l).choose 2 ≤ M l := by have := ok.collisions; omega
  have rem : removed C a l ≤ 2^l := (IteratedErosion.rounded_size (s := target C a l)
    ok.positive).1.trans ((Nat.le_add_right _ _).trans ok.space)
  have L : steps C a l ≤ removed C a l := Nat.le_mul_of_pos_left _ ok.positive
  let w := width (l-1) (h l) (steps C a l)
  have cheap' : 8*(2*l)*(h l+1) ≤ q l := by rw [← Nat.mul_assoc]; exact cheap
  have scale : 8*(2*l*((h l+1)*steps C a l)) ≤ removed C a l := by
    simpa only [removed, Nat.mul_assoc] using Nat.mul_le_mul_right (steps C a l) cheap'
  have fit : w + 6*l ≤ 2*l*((h l+1)*steps C a l) := by
    have six : 6 ≤ (h l+1)*steps C a l := enough.trans (Nat.le_mul_of_pos_left _ (by omega))
    unfold w width
    rw [Nat.mul_assoc (l-1), Nat.mul_comm 6, Nat.mul_assoc 2, Nat.two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..)) (Nat.mul_le_mul_left _ six)
  have bound : cost ≤ 2^(w+6*l) := bill.trans (ceiling_le large (by omega)
    (by unfold q; nlinarith) (hq.trans pool) (pairs.trans pool) (cols.trans (hq.trans pool))
    (L.trans rem) (by change w ≤ 2^l; omega))
  refine ⟨hq, cost, run, bound, bound.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  intro n hn
  have gap : 2*(2*l*((h l+1)*steps C a l)) + target C a l / 4 + 1 ≤ removed C a l :=
    IteratedErosion.schedule_gap ok.positive ok.scale ok.large cheap'
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound 2)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end LeakyCovers.GrowingVisit
