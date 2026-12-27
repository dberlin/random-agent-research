module

public import UniformPrint
public import UniformSpace

@[expose] public section

namespace VectorScores.Printer

set_option synthInstance.maxSize 4096

/-- Unary input scan; there is only a binary counter, initially zero. -/
def count : List Unit → ℕ → ℕ
  | [], a => a
  | _ :: l, a => count l (a + 1)

theorem count_eq (l : List Unit) (a : ℕ) : count l a = a + l.length := by
  induction l generalizing a with
  | nil => simp [count]
  | cons x l ih => rw [count, ih, List.length_cons]; omega

/-- The output tape. This has no circuit or advice argument. The setting bit is
fixed once for the whole family. The failure branch is a nullary OR. -/
def run (second : Bool) (input : List Unit) : List Record :=
  let N := count input 0
  let k := search second N
  let S := family second
  if h : 4 ≤ k ∧ S.len k ≤ N then
    trace (k := k) (m := positions second k) (L := S.aux k) (b := bP k) (w := wdP k)
      (S.words k) h.2
  else [.gate 0 true true]

/-- Binary register capacity required by the nested-loop program. The registers
are the input count, trial scale and length, selection/auxiliary counts, group
and tree ranges, gate and port counters, packed tuple, scan position and sum,
child calculation and source/target ids. A mixed-radix product uses quotient
and remainder; subtraction of the first interval decodes a sum tag. The length
of the write-only trace is not part of this capacity test. -/
def Fits (second : Bool) (N W : ℕ) : Prop :=
  (∀ a, a ≤ N → Nat.size a ≤ W) ∧
  (∀ k, k ≤ Nat.size N → Nat.size k ≤ W ∧ Nat.size ((family second).len k) ≤ W ∧
    Nat.size (positions second k) ≤ W ∧ Nat.size ((family second).aux k) ≤ W ∧
    Nat.size (2 ^ k) ≤ W) ∧
  (∀ k, k = search second N → 4 ≤ k →
    Nat.size (bP k ^ 8) ≤ W ∧ Nat.size (bP k) ≤ W ∧ Nat.size (wdP k) ≤ W ∧
    Nat.size (2 ^ wdP k) ≤ W ∧ wdP k * bP k ≤ W ∧
    Nat.size (gates k (positions second k) (bP k) (wdP k)).limit ≤ W ∧
    (∀ g : G second k, Nat.size (ports g).2.limit ≤ W) ∧
    (∀ (c : Fin (bP k) → Fin (2 ^ wdP k)) (i : ℕ), i ≤ bP k → Nat.size (scan c i) ≤ W) ∧
    (∀ (i : Fin (bP k ^ 8)) (r : Fin (bP k)), Nat.size (bP k * i.val + r.val) ≤ W))

theorem run_fits (second : Bool) (N : ℕ) : Fits second N (bits N) := by
  refine ⟨fun _ ha => (Nat.size_le_size ha).trans (scalar_bits N), fun k hk => ?_, ?_⟩
  · refine ⟨?_, search_bits second hk⟩
    exact (Nat.size_le.mpr (show k < 2 ^ k from Nat.lt_two_pow_self)).trans (hk.trans (scalar_bits N))
  · intro k he hk
    have hkn : k ≤ Nat.size N := he.le.trans (search_le second N)
    obtain ⟨hA,hb,hw,hW,hB⟩ := field_bits hk
    have h₀ : 0 < Nat.size (N + 1) := Nat.size_pos.mpr (by omega)
    have h₁ : Nat.size N ≤ Nat.size (N + 1) := Nat.size_le_size (Nat.le_succ N)
    have h₂ : E8 + 2 * k + 1 ≤ bits N := by unfold bits E8; omega
    refine ⟨hA.trans h₂, hb.trans h₂, hw.trans h₂, ?_, by omega, run_bits second hk hkn⟩
    rw [Nat.size_pow]; omega

private theorem false_tape (N : ℕ) : Describes [.gate 0 true true] (falseCircuit (Fin N)) () := by
  refine ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun r => ?_⟩
  simp [falseCircuit]

private theorem dimensions (second : Bool) {k : ℕ} (hk : 4 ≤ k) :
    positions second k ≤ 16 * k ^ 4 ∧ (family second).aux k ≤ 16 * k ^ 4 := by
  cases second
  · change 16 * (2 * k ^ 2) ≤ 16 * k ^ 4 ∧ 8 * k ^ 3 ≤ 16 * k ^ 4
    constructor
    · nlinarith [Nat.pow_le_pow_left hk 2, Nat.zero_le (k ^ 2)]
    · nlinarith [Nat.zero_le (k ^ 3)]
  · change 16 * (4 * k ^ 3) ≤ 16 * k ^ 4 ∧ 0 ≤ 16 * k ^ 4
    exact ⟨by nlinarith [Nat.zero_le (k ^ 3)], Nat.zero_le _⟩

/-- One fixed unary printer and explicit uniform depth and wire constants. Each of
the fixed collection of binary registers uses at most `512*(E8+1)*size(N+1)`
bits, where `size(N+1) = ⌈log₂(N+2)⌉`. -/
theorem uniform (second : Bool) (N : ℕ) :
    Fits second N (512 * (E8 + 1) * Nat.size (N + 1)) ∧
    ∃ (γ : Type) (_ : Fintype γ) (c : ACircuit (Fin N) γ) (out : γ),
      Describes (run second (List.replicate N ())) c out ∧
      (∀ g, c.level g < 25) ∧ c.wires ≤ C0 * N ∧ ∀ x, c.eval x out = (family second).famN N x := by
  refine ⟨run_fits second N, ?_⟩
  simp only [run, count_eq, List.length_replicate, zero_add, search_eq]
  let S := family second
  let k := S.scale N
  by_cases h : 4 ≤ k ∧ S.len k ≤ N
  · rw [dite_eq_left h]
    obtain ⟨hm, hL⟩ := dimensions second h.1
    have hlen : 2 ^ k * 2 ^ k ≤ S.len k := by unfold Spec.len varCount; omega
    let c := circ k (positions second k) (S.aux k) (S.words k) (bP k) 8 (wdP k)
    let f : Var k (positions second k) (S.aux k) → Fin N :=
      fun v => Fin.castLE h.2 (varEquiv _ _ _ v)
    refine ⟨G second k, inferInstance, c.map f, gOut, describes_trace _ h.2,
      fun g => circ_level_lt (L := S.aux k) (m' := S.words k) g,
      (c.map_wires f).trans ?_, fun x => ?_⟩
    · exact (circ_wires k (positions second k) (S.aux k) (S.words k) (bP k) 8 (wdP k)).trans
        ((wireBound_le h.1 hm).trans
        (Nat.mul_le_mul_left _ (hlen.trans h.2)))
    · rw [ACircuit.map_eval]
      unfold c
      rw [circ_correct _ (hm.trans le_bP_pow) (hL.trans le_bP_pow) (bP_pow_lt k)]
      unfold Spec.famN
      rw [dite_eq_left h]
      rfl
  · rw [dite_eq_right h]
    refine ⟨Unit, inferInstance, falseCircuit (Fin N), (), false_tape _,
      fun _ => by simp [falseCircuit], by simp [ACircuit.wires, falseCircuit], fun x => ?_⟩
    rw [falseCircuit_eval, Spec.famN, dite_eq_right h]

end VectorScores.Printer
