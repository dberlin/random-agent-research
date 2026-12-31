module

public import DenseHCHalve
public import DenseHCEligibilityGates
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace DenseHC.Factor.Circuit
open Finset Pool
open scoped Classical

variable {X V I J B : Type} {S T : Env X} {n : ℕ}

def NamedLabels (S : Env X) (q : X → V → I) := ∀ i, Tagged S (fun x => q x i)

theorem NamedLabels.save {q : X → V → I} (h : NamedLabels S q) (e : Spent S T n) :
    NamedLabels T q := fun i => (h i).save e

variable [Fintype I] [Nonempty I]

noncomputable def readName (z : I → Bool) : I :=
  if h : ∃ a, z a = true then Classical.choose h else Classical.choice inferInstance

theorem readName_one (i : I) : readName (fun j => decide (i = j)) = i := by
  have h : ∃ j, decide (i = j) = true := ⟨i,by simp⟩
  rw [readName,dite_eq_left h]
  exact (of_decide_eq_true (Classical.choose_spec h)).symm

variable [Fintype J] [Fintype B]

noncomputable def localCost (B J I : Type) [Fintype B] [Fintype J] [Fintype I] :=
  Fintype.card I * tableCost (B ⊕ (J × I))

theorem local_table (ready : Ready S) (bits : X → B → Bool) (names : X → J → I)
    (b : ∀ j, Wire S (fun x => bits x j = true)) (l : NamedLabels S names)
    (d : (B → Bool) → (J → I) → I) :
    ∃ T, Spent S T (localCost B J I) ∧ Tagged T (fun x => d (bits x) (names x)) := by
  let z := fun x => Sum.elim (bits x) (fun ji : J × I => decide (names x ji.1 = ji.2))
  have avail : ∀ a, Wire S (fun x => z x a = true) := by
    rintro (a|⟨j,i⟩)
    · exact b a
    · exact (l j i).eq (by intro; simp [z])
  apply wires (fun i x => d (bits x) (names x) = i)
  intro U n e i
  obtain ⟨W,w,out⟩ := table (ready.save e) z (fun a => (avail a).save e) (fun u =>
    d (fun a => u (.inl a)) (fun j => readName (fun a => u (.inr (j,a)))) = i)
  exact ⟨W,w,out.eq (by intro x; simp [z,readName_one])⟩

variable [Fintype V]

noncomputable def checkBits (I : Type) [Fintype I] := 2 * Fintype.card (I × I) + 39

omit [Nonempty I] [Fintype J] in
theorem check_wire (ready : Ready S) (q : X → J → V → I)
    (h : ∀ i, NamedLabels S (fun x => q x i)) (a : ℝ) (z : Check J I) (hn : 1 ≤ Fintype.card V) :
    ∃ T, Spent S T (checkBits I * Fintype.card V) ∧ Wire T (fun x => checks (q x) a z = true) := by
  let P := fun x v => z.1.2 (q x z.1.1 v) ≠ z.2.2 (q x z.2.1 v)
  obtain ⟨T,t,w⟩ := wires (S := S) (fun v x => P x v) (2 * Fintype.card (I × I)) (by
    intro D n e v
    obtain ⟨W,k,joint⟩ := ((h z.1.1 v).save e).pair ((h z.2.1 v).save e)
    obtain ⟨U,u,b⟩ := joint.table (ready.save (e.thenPay k)) (fun ij => z.1.2 ij.1 ≠ z.2.2 ij.2)
    exact ⟨U,k.join u (by omega),b⟩)
  obtain ⟨U,u,big⟩ := threshold_size (ready.save t) P w (5 * a * Nat.card V)
  obtain ⟨D,d,out⟩ := neg big
  refine ⟨D,(t.thenPay u).join d ?_,out.eq ?_⟩
  · unfold checkBits; linarith only [hn]
  · intro x; simp [P,checks,errors,Function.comp]

noncomputable def voteCost (J I : Type) [Fintype J] [Fintype I] :=
  Fintype.card (Check J I) * checkBits I + localCost (Check J I) J I

theorem reduce_gate (ready : Ready S) (q : X → J → V → I)
    (h : ∀ i, NamedLabels S (fun x => q x i)) (a : ℝ) (hn : 1 ≤ Fintype.card V) :
    ∃ T, Spent S T (voteCost J I * Fintype.card V) ∧ NamedLabels T (fun x => reduce (q x) a) := by
  let bits := fun x => checks (q x) a
  obtain ⟨T,t,avail⟩ := wires (S := S) (fun z x => bits x z = true) (checkBits I * Fintype.card V)
    (fun e z => check_wire (ready.save e) q (fun i => (h i).save e) a z hn)
  obtain ⟨U,u,out⟩ := parallel (S := T) (P := fun U v => Tagged U (fun x => reduce (q x) a v))
    (localCost (Check J I) J I) (fun e a => a.save e) (fun e v =>
      local_table (ready.save (t.thenPay e)) bits (fun x i => q x i v) (fun z => (avail z).save e)
        (fun i => (h i v).save (t.thenPay e)) vote)
  exact ⟨U,t.join u (le_of_eq (by unfold voteCost; ring)),out⟩

end DenseHC.Factor.Circuit
