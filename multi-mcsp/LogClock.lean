module

public import LogPrice
public import ForcedMachine

@[expose] public section
noncomputable section
namespace Multi.Hard.LogRows
open Multi.TM

/-- All candidate indices fit a fixed polynomial in the actual E-envelope.
    The finite lower cutoff J contributes only a fixed multiplicative factor. -/
theorem count_bound (C L J : ℕ) :
    Bound envelope (fun x => count C (level L J x.length)) := by
  let K := 4 + 128*C
  have poly : Bound envelope (fun x => (envelope x)^K) :=
    (Bound.input envelope).comp (.pow .arg K)
  refine ((Bound.const (2^(K*(J+3)))).mul poly).mono ?_
  intro x
  have h : level L J x.length ≤ J + x.length := by
    have := Nat.div_le_self x.length L
    unfold level; split <;> omega
  rw [count,envelope,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ K * (level L J x.length + 3) := by
      unfold order reads K
      rw [Nat.add_mul,mul_assoc 128]
      omega
    _ ≤ K * (J + x.length + 3) := Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)
    _ = _ := by ring

def searched {q : ℕ → ℕ} (bs : BudgetForest q) (C L J : ℕ) (f : List Bool → List Bool)
    (x : List Bool) : Bool :=
  let j := level L J x.length
  address x (f (adjacency j (winner bs C j)))

/-- One deterministic tape machine, using a fixed pair of polynomial-time
    printers. No term takes a field, a good seed, or a budget tree as input. -/
theorem search_time {q : ℕ → ℕ} (bs : BudgetForest q) (C L J : ℕ)
    {f g : List Bool → List Bool} (table : Prints f) (budget : Prints g)
    (good : ∀ j ≥ J, BudgetAt bs g j ∧ (bs j).length ≤ C*(j+3)) :
    ETime (searched bs C L J f) := by
  let Γ := fun x : List Bool => [x]
  let j := fun x : List Bool => level L J x.length
  have here (x : List Bool) := good (j x) (by unfold j level; split <;> omega)
  have input : Multi.TM.C envelope Γ id :=
    Multi.TM.C.pick 0 (fun _ => rfl) ((Bound.input envelope).mono fun _ => Nat.lt_two_pow_self.le)
  have idx : U envelope Γ (fun x => x.length/L) := input.length.op (U.const L) .div
  have hj : U envelope Γ j := by
    refine ((Path.Bit.lt idx (.const J)).number (.const J) idx).congr ?_
    intro x; simp [j,level]
  have two : U envelope Γ (fun _ => 2) := U.const 2
  have cost := count_bound C L J
  have e : U envelope Γ (fun x => j x + 2) := hj.op two .add
  have hb : U envelope Γ (fun x => (dyadic (j x)).b) := by
    have pay : Bound envelope (fun x => 2^(j x+2)) := cost.mono (by
      intro x; unfold count j order
      exact Nat.pow_le_pow_right (by decide) (by omega))
    exact (power_word e pay).congr fun _ => (dyadic_bits _).symm
  have hn : U envelope Γ (fun x => (dyadic (j x)).n) := by
    refine (two.op hb .mul).congr ?_
    intro x
    change 2 * (dyadic (j x)).b = (dyadic (j x)).n
    rw [(dyadic (j x)).n_eq, dyadic_chain, Nat.add_zero]
  have k : U envelope Γ (fun x => reads C (j x)) :=
    (U.const 64).op ((U.const C).op (hj.op (U.const 3) .add) .mul) .mul
  have hd : U envelope Γ (fun x => order C (j x)) :=
    (e.op (k.op (U.const 1) .add) .add).op (U.const 1) .add
  have total : U envelope Γ (fun x => count C (j x)) := power_word (hd.op hd .add) cost
  have matrix := winner_matrix bs C (j := j) hb hn hd total budget
    (fun x => (here x).1) (fun x => (here x).2)
  exact compile_E (read_word input (compose table matrix) (Bound.input envelope))

end Multi.Hard.LogRows
