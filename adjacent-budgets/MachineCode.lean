module
public import StackCode

@[expose] public section
namespace Adjacent.StackCode

private def instruction (i : Fin 4) (op yes no : ℕ) : ℕ :=
  Nat.pair (6 * i.val + op) (Nat.pair yes no)

private def span : Code → ℕ
  | .skip | .push .. => 1
  | .seq a b => span a + span b
  | .pop _ a b | .empty _ a b => span a + span b + 1
  | .repeatPop _ a | .whileSome _ a => span a + 1

/-- `k` counts preceding instructions. The block enters at PC `k+1` and
exits at PC `q`. A loop body returns directly to its test. -/
private def assemble : Code → ℕ → ℕ → List ℕ
  | .skip, _, q => [instruction 0 4 q q]
  | .push i b, _, q => [instruction i (if b then 2 else 1) q 0]
  | .seq a b, k, q =>
      assemble a k (k + span a + 1) ++ assemble b (k + span a) q
  | .pop i a b, k, q =>
      instruction i 3 (k + 2) (k + 1 + span a + 1) ::
        (assemble a (k + 1) q ++ assemble b (k + 1 + span a) q)
  | .empty i a b, k, q =>
      instruction i 4 (k + 2) (k + 1 + span a + 1) ::
        (assemble a (k + 1) q ++ assemble b (k + 1 + span a) q)
  | .repeatPop i a, k, q => instruction i 3 (k + 2) q :: assemble a (k + 1) (k + 1)
  | .whileSome i a, k, q => instruction i 4 q (k + 2) :: assemble a (k + 1) (k + 1)

private theorem assemble_length (c : Code) (k q : ℕ) : (assemble c k q).length = span c := by
  induction c generalizing k q <;> simp [assemble, span, *]

private def Placed (p : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | k, w :: ws => Machine.entry p k = w ∧ Placed p (k + 1) ws

private theorem placed_append (p k : ℕ) (a b : List ℕ) :
    Placed p k (a ++ b) ↔ Placed p k a ∧ Placed p (k + a.length) b := by
  induction a generalizing k with
  | nil => simp [Placed]
  | cons w a ih => simp [Placed, ih, and_assoc, Nat.add_assoc, Nat.add_comm 1]

private theorem placed_pack (ws : List ℕ) : Placed (ws.foldr Nat.pair 0) 0 ws := by
  suffices ∀ p k : ℕ, (fun z : ℕ => z.unpair.2)^[k] p = ws.foldr Nat.pair 0 →
      Placed p k ws from this _ 0 rfl
  induction ws with
  | nil => exact fun _ _ _ => trivial
  | cons w ws ih =>
    intro p k h
    rw [Placed]
    constructor
    · simp only [Machine.entry, h, List.foldr_cons, Nat.unpair_pair]
    · apply ih
      rw [Function.iterate_succ_apply', h, List.foldr_cons, Nat.unpair_pair]

private theorem register (i : Fin 4) (op : ℕ) (h : op < 6) :
    (⟨(6 * i.val + op) / 6 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = i := by
  apply Fin.ext
  dsimp
  omega

private theorem opcode (i : Fin 4) (op : ℕ) (h : op < 6) : (6 * i.val + op) % 6 = op := by
  omega

private theorem step_push {p k q : ℕ} {i : Fin 4} {b : Bool} (tape : ℕ → Bool) (r : Regs)
    (h : Machine.entry p k = instruction i (if b then 2 else 1) q 0) :
    Machine.step p tape ⟨k+1, 0, r⟩ = ⟨q, 0, Function.update r i (b :: r i)⟩ := by
  cases b
  · simp [Machine.step, h, instruction, register i 1 (by decide), opcode i 1 (by decide)]
  · simp [Machine.step, h, instruction, register i 2 (by decide), opcode i 2 (by decide)]

private theorem step_pop {p k y n : ℕ} {i : Fin 4} (tape : ℕ → Bool) (r : Regs)
    (h : Machine.entry p k = instruction i 3 y n) :
    Machine.step p tape ⟨k+1, 0, r⟩ =
      ⟨if (r i).headD false then y else n, 0, Function.update r i (r i).tail⟩ := by
  simp [Machine.step, h, instruction, register i 3 (by decide), opcode i 3 (by decide)]

private theorem step_empty {p k y n : ℕ} {i : Fin 4} (tape : ℕ → Bool) (r : Regs)
    (h : Machine.entry p k = instruction i 4 y n) :
    Machine.step p tape ⟨k+1, 0, r⟩ = ⟨if (r i).isEmpty then y else n, 0, r⟩ := by
  simp [Machine.step, h, instruction, register i 4 (by decide), opcode i 4 (by decide)]

/-- The simulation uses precisely the `Run` charge, without touching the tape. -/
private theorem simulate {c : Code} {r s : Regs} {t : ℕ} (run : Run c r s t)
    (p : ℕ) (tape : ℕ → Bool) (k q : ℕ) (h : Placed p k (assemble c k q)) :
    (Machine.step p tape)^[t] ⟨k+1, 0, r⟩ = ⟨q, 0, s⟩ := by
  induction run generalizing k q with
  | skip r =>
    rw [assemble, Placed] at h
    simpa using step_empty tape r h.1
  | push r i b =>
    rw [assemble, Placed] at h
    exact step_push tape r h.1
  | seq _ _ iha ihb =>
    rw [assemble, placed_append, assemble_length] at h
    rw [Nat.add_comm, Function.iterate_add_apply, iha _ _ h.1, ihb _ _ h.2]
  | @pop i a b r s u _ ih =>
    rw [assemble, Placed, placed_append, assemble_length] at h
    rw [Function.iterate_succ_apply, step_pop tape r h.1]
    cases e : (r i).headD false <;> rw [e] at ih
    · exact ih _ _ h.2.2
    · exact ih _ _ h.2.1
  | @empty i a b r s u _ ih =>
    rw [assemble, Placed, placed_append, assemble_length] at h
    rw [Function.iterate_succ_apply, step_empty tape r h.1]
    cases e : (r i).isEmpty <;> rw [e] at ih
    · exact ih _ _ h.2.2
    · exact ih _ _ h.2.1
  | @stopPop i a r e =>
    rw [assemble, Placed] at h
    rw [Function.iterate_one, step_pop tape r h.1, e, ite_eq_right (by decide : false ≠ true)]
  | @morePop i a r s t u v e _ _ body loop =>
    have again := loop k q h
    rw [assemble, Placed] at h
    rw [Function.iterate_succ_apply, step_pop tape r h.1, ite_eq_left e, Nat.add_comm u v,
      Function.iterate_add_apply, body _ _ h.2, again]
  | @stopSome i a r e =>
    rw [assemble, Placed] at h
    rw [Function.iterate_one, step_empty tape r h.1, ite_eq_left (List.isEmpty_iff.mpr e)]
  | @moreSome i a r s t u v e _ _ body loop =>
    have again := loop k q h
    rw [assemble, Placed] at h
    rw [Function.iterate_succ_apply, step_empty tape r h.1, ite_eq_right (mt List.isEmpty_iff.mp e),
      Nat.add_comm u v, Function.iterate_add_apply, body _ _ h.2, again]

theorem machine (c : Code) : ∃ p : ℕ, ∀ (n : ℕ) (x : Bits) (tape : ℕ → Bool) (r : Regs) (t : ℕ),
    Run c (Machine.start n x).stack r t → Machine.output p n x tape t = some (r 0) := by
  let ws := assemble c 0 0
  refine ⟨ws.foldr Nat.pair 0, ?_⟩
  intro n x tape r t run
  have halt : Machine.execute (ws.foldr Nat.pair 0) n x tape t = ⟨0, 0, r⟩ :=
    simulate run _ tape 0 0 (placed_pack ws)
  simp [Machine.output, halt]

#print axioms machine
end Adjacent.StackCode
