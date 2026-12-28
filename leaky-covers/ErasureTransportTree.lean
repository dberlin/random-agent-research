module

public import ErasureTransportFlat

/-! Use the incoming kept word at each accepted leaf as the destination of the
DFS path. The transfer clock runs alongside, never instead of, the live bank. -/
@[expose] public section
namespace LeakyCovers.ErasureTransport
open BinaryRow hiding fee
open BinaryRadix BinaryVisitCost VisitStorage IncrementCost RowRouter ErasureSource
open ErasureAddress BinaryRemainder GrowingVisit ErasureActivation

variable {A W d k L Q w : ℕ} {bs xs : List Bool} {hq : Q ≤ 2^d}

abbrev Tape := List Bool × ℕ

def walkTape (A W d k Q L : ℕ) (c : Config) (bs : List Bool) :
    ℕ → List Bool → Running → ℕ → Tape → Running × ℕ × Tape
  | 0, xs, p, g, tape =>
    let t := rows A W d k Q c bs xs L (word A 0) c.rows true p g
    let out := if t.1.1 then sendFrame (t.1.2.1 .kept) xs tape.1 tape.2 else tape
    (commit t.1.2 (leafWords W t.1.1) 0, t.2, out)
  | n+1, xs, p, g, tape =>
    let t := walkTape A W d k Q L c bs n (false :: xs) p g tape
    walkTape A W d k Q L c bs n (true :: xs) t.1 t.2.1 t.2.2

/-- Only the specification carries `vs`. The machine neither decodes a view
nor computes a list length to find an address. -/
theorem walkTape_spec {depth s a p v t z b u g}
    (r : Room A d k Q L) (size : d ≤ A)
    (st : Stored W d k bs (nodes hq) (L := L) depth xs s a p v t z b u g)
    (len : xs.length + depth = w) (f : ℕ) {vs : List (List Bool)} {tape : Tape}
    (sent : Sent W w 0 tape vs) (dec : vs.map (decode d k L) = s.1) :
    ∃ (out : Tape) (us : List (List Bool)),
      walkTape A W d k Q L (config A d k Q L) bs depth xs
        (encode W (stateBank s a p v), f + balance W s.2 a p) (charge A k s.2 a p) tape =
        ((encode W (stateBank t z b u), f + g + balance W t.2 z b), charge A k t.2 z b, out) ∧
      Sent W w 0 out us ∧ us.map (decode d k L) = t.1 ∧ us.length ≤ vs.length + 2^depth := by
  induction st generalizing f vs tape with
  | @leaf ys s a p v z b g t ok st write =>
    have hist := source_tree (Stored.leaf ok st write) f
    simp only [tree, stateBank, source_rows st, ok] at hist
    have commitEq := congrArg Prod.snd hist
    have fold := rows_live r size st 0 (consecutive_range L) List.length_finRange.le
      (encode W (bank s.2 s.1.length v a p), f + balance W s.2 a p)
    rw [List.length_finRange] at fold
    have row : (config A d k Q L).rows = word A L := rfl
    have count : s.1.length = vs.length := by rw [← dec, List.length_map]
    have cap := write.2.2.1 .kept
    simp only [walkTape, row, stateBank, fold, source_rows st, ok]
    simp only [stateBank, visit, ok, bank] at cap
    simp only [visit, ok] at commitEq ⊢
    cases test : t.1 with
    | false =>
      refine ⟨tape, vs, ?_, sent, ?_, by omega⟩
      · simp only [test, Bool.false_eq_true, ite_false] at commitEq ⊢
        exact Prod.ext commitEq rfl
      · exact dec
    | true =>
      simp only [test, ite_true, List.length_cons, count] at cap
      obtain ⟨src, c⟩ := tape
      refine ⟨sendFrame (word W vs.length) ys src c, ys :: vs, ?_,
        .push sent (by simpa using len) cap, ?_, by simp⟩
      · simp only [test, ite_true] at commitEq ⊢
        refine Prod.ext commitEq ?_
        simp only [encode, bank, count]
      · exact congrArg (List.cons _) dec
  | @branch n ys s a p v t c b u y z r' l g h _ _ left right =>
    obtain ⟨mid, ms, eq, sm, dm, lm⟩ := left (by simp only [List.length_cons]; omega) f sent dec
    obtain ⟨out, us, eq', su, du, lu⟩ := right (by simp only [List.length_cons]; omega) (f+g) sm dm
    refine ⟨out, us, ?_, su, du, ?_⟩
    · rw [walkTape, eq]
      rw [← Nat.add_assoc f g h]
      exact eq'
    · rw [pow_succ]; omega

theorem Sent.widths {tape : Tape} {us : List (List Bool)} (h : Sent W w 0 tape us) :
    ∀ u ∈ us, u.length = w := by
  induction h with
  | nil => simp
  | push _ len _ ih => exact List.forall_mem_cons.mpr ⟨len, ih⟩

/-- The final cursor is the actual live kept word. Fuel is an unrolling
bound, not a count obtained by traversing or decoding the result. -/
def deliverTape (A W d k Q L : ℕ) (bs : List Bool) : Running × ℕ × (Option (List Bool) × ℕ) :=
  let w := width d k L
  let t := walkTape A W d k Q L (config A d k Q L) bs w [] (fun _ => word W 0, 0) 0 ([],0)
  (t.1, t.2.1, drainFlat W w (2^w+1) (t.1.1 .kept) t.2.2.1 [] t.2.2.2)

theorem deliverTape_spec {s a p g}
    (r : Room A d k Q L) (size : d ≤ A)
    (st : Stored W d k bs (nodes hq) (L := L) (width d k L) [] ([],0) ⟨0,0,0,0,0⟩ Reads.zero 0
      s a p (2^width d k L) g) :
    ∃ us : List (List Bool), (∀ u ∈ us, u.length = width d k L) ∧ us.map (decode d k L) = s.1.reverse ∧
      deliverTape A W d k Q L bs =
        ((encode W (stateBank s a p (2^width d k L)), g + balance W s.2 a p), charge A k s.2 a p,
          some us.flatten, s.1.length * (9*W + 4*width d k L) + 3*W) := by
  obtain ⟨out, us, eq, sent, dec, bound⟩ := walkTape_spec (w := width d k L) r size st (by simp) 0 .nil rfl
  have len : s.1.length = us.length := by rw [← dec, List.length_map]
  have room : us.length < 2^width d k L + 1 := by simpa only [List.length_nil, Nat.zero_add, Nat.lt_succ_iff] using bound
  have back := sent.drainFlat_spec room []
  refine ⟨us.reverse, fun u hu => sent.widths u (List.mem_reverse.mp hu), by rw [List.map_reverse, dec], ?_⟩
  have initial : encode W (stateBank (k := k) (L := L) ([],0) ⟨0,0,0,0,0⟩ Reads.zero 0) =
      fun _ => word W 0 := by funext j; cases j <;> rfl
  rw [initial, Nat.zero_add, Nat.zero_add] at eq
  change walkTape A W d k Q L (config A d k Q L) bs (width d k L) []
    (fun _ => word W 0, 0) 0 ([],0) = _ at eq
  have cursor : encode W (stateBank s a p (2^width d k L)) .kept = word W us.length := by
    change word W s.1.length = _
    rw [len]
  unfold deliverTape
  dsimp only
  rw [eq]
  simp only [cursor, back, List.append_nil, Nat.zero_add, len]

#print axioms Sent.widths
#print axioms deliverTape
#print axioms deliverTape_spec
#print axioms walkTape
#print axioms walkTape_spec
end LeakyCovers.ErasureTransport
