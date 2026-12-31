module

public import ForcedStore

@[expose] public section
namespace Multi.Hard.Path
open Finset Multi.TM Multi.BudgetPins Multi.ParityEdges

variable {b : ℕ}

/-- Sentinel b is retained only if every switch seen so far is fixed. -/
def freeIndex (a : Pins b) : ℕ → ℕ
  | 0 => b
  | i+1 => if fixed a i then freeIndex a i else i

theorem free_bound (a : Pins b) (i : ℕ) (hi : i ≤ b) : freeIndex a i ≤ b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [freeIndex]
    split
    · exact ih (by omega)
    · omega

private theorem free_spec (a : Pins b) (i : ℕ) (hi : i ≤ b) :
    (freeIndex a i = b ∧ ∀ j : Fin b, j.val < i → j ∈ a.fixed) ∨
      ∃ j : Fin b, freeIndex a i = j.val ∧ j ∉ a.fixed := by
  induction i with
  | zero => exact Or.inl ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ i ih =>
    let k : Fin b := ⟨i,hi⟩
    rw [freeIndex]
    by_cases hk : k ∈ a.fixed
    · have eq : fixed a i = true := by simpa [fixed,show i < b from hi,k] using hk
      rw [ite_eq_left eq]
      rcases ih (by omega) with h|h
      · refine Or.inl ⟨h.1,fun j hj => ?_⟩
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with same|lt
        · exact (show j = k from Fin.ext same).symm ▸ hk
        · exact h.2 j lt
      · exact Or.inr h
    · have eq : fixed a i = false := by simpa [fixed,show i < b from hi,k] using hk
      rw [eq,ite_eq_right (by decide : ¬false = true)]
      exact Or.inr ⟨k,rfl,hk⟩

def oddCompletion (a : Pins b) : Cube b := fun j =>
  if parity a.word then a.word j else if j.val = freeIndex a b then !a.word j else a.word j

theorem odd_spec (a : Pins b) (room : ∃ j, j ∉ a.fixed) :
    Respects a (oddCompletion a) ∧ parity (oddCompletion a) = true := by
  obtain ⟨k,hk⟩ := room
  obtain ⟨j,eq,free⟩ := (free_spec a b le_rfl).resolve_left (fun h => hk (h.2 k k.isLt))
  constructor
  · intro i hi
    have ne : i.val ≠ j.val := fun h => free (Fin.ext h ▸ hi)
    simp [oddCompletion,eq,ne]
  · cases hp : parity a.word with
    | true =>
      have same : oddCompletion a = a.word := by
        funext i
        simp [oddCompletion,hp]
      exact (congrArg parity same).trans hp
    | false =>
      have same : oddCompletion a = ParityEdges.flip j a.word := by
        funext i
        simp [oddCompletion,hp,eq,ParityEdges.flip,Fin.ext_iff]
      rw [same,parity_flip,hp]; rfl

variable {X : Type} {m n : X → ℕ} {Γ : X → Store} {s : ∀ z, State (n z)}

private theorem scanNat (hn : U m Γ n) (a : X → ℕ → ℕ)
    (zero : U m Γ (fun z => a z 0)) (bound : ∀ z i, i ≤ n z → a z i ≤ n z)
    (step : ∀ {Y : Type} {d : Y → ℕ} {Δ : Y → Store} (r : Y → X) (i : Y → ℕ),
      Lift m Γ d Δ r → U d Δ i → U d Δ (fun y => a (r y) (i y)) →
      U d Δ (fun y => a (r y) (i y+1))) : U m Γ (fun z => a z (n z)) := by
  let src := fun z => unary (n z)
  let v := fun z i => unary (a z i)
  have acc : U (fun y : StepsOf src => m y.1) (frame Γ src v) (fun y => a y.1 y.2.val) := by
    apply C.acc src v
    refine (hn.bound.pull (fun y : StepsOf src => y.1)).mono ?_
    intro y; unfold v; rw [unary_length]
    exact bound _ _ (by simpa [src] using y.2.isLt.le)
  have body := step (fun y : StepsOf src => y.1) (fun y => y.2.val) (fun h => h.up src v)
    (hn.bits.idx v) acc
  exact (hn.bits.fold v zero.bits body.bits).congr fun z => by simp [v]

theorem Stored.freeWord (h : Stored m Γ s) (hn : U m Γ n) :
    U m Γ (fun z => freeIndex (s z).1 (n z)) := by
  refine scanNat hn (fun z => freeIndex (s z).1) hn (fun _ => free_bound _) ?_
  intro Y d Δ r i lift idx acc
  exact (((h.lift lift).mark (lift.word hn) idx).number acc idx).congr fun _ => by rw [freeIndex]

theorem Stored.parityBit (h : Stored m Γ s) (hn : U m Γ n) :
    Bit m Γ (fun z => parity (s z).1.word) := by
  let cnt := fun z k => ∑ i ∈ range k, (value (s z).1 i).toNat
  have word : U m Γ (fun z => cnt z (n z)) := by
    refine scanNat hn cnt (by simp [cnt]; exact U.const 0) ?_ ?_
    · intro z i hi
      exact (sum_le_card_nsmul _ _ 1 (fun _ _ => Bool.toNat_le _)).trans (by simpa using hi)
    · intro Y d Δ r i lift idx acc
      refine (acc.op ((h.lift lift).symbol (lift.word hn) idx).word .add).congr ?_
      intro y; simp [cnt,sum_range_succ,Exec.Op.apply]
  refine (Bit.eq (word.op (U.const 2) .mod) (U.const 1)).congr ?_
  intro z
  unfold cnt parity
  rw [← Fin.sum_univ_eq_sum_range]
  simp [Exec.Op.apply,value]

theorem Stored.oddBit (h : Stored m Γ s) (hn : U m Γ n) {i : X → ℕ} (idx : U m Γ i)
    (lt : ∀ z, i z < n z) : Bit m Γ (fun z => oddCompletion (s z).1 ⟨i z,lt z⟩) := by
  have val := h.symbol hn idx
  have hit := Bit.eq idx (h.freeWord hn)
  refine ((h.parityBit hn).pick val (hit.pick (val.pick (.const false) (.const true)) val)).congr ?_
  intro z
  simp [oddCompletion,value,lt z]

end Multi.Hard.Path
