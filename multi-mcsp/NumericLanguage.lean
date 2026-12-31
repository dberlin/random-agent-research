module

public import NumericWinner

@[expose] public section
noncomputable section
namespace Multi.Hard.Numeric
open Multi.TM Multi.Hard.LogRows

def decideAt (g f : List Bool → List Bool) (K J : ℕ) (x : List Bool) : Bool :=
  let j := level (2*K) J x.length
  address x (f (adjacency j (chooseOdd g K j)))

/-- A single E-clocked decider on all word lengths. K is a uniform
    logarithmic bound, J a constant cutoff. Neither a graph size nor a
    price, test, field description or successful candidate is advice. -/
theorem decide_time {g f : List Bool → List Bool} {K J : ℕ} (hg : Prints g) (hf : Prints f)
    (enough : ∀ j ≥ J, Short g K j) : ETime (decideAt g f K J) := by
  let Γ := fun x : List Bool => [x]
  let j := fun x : List Bool => level (2*K) J x.length
  have input : C envelope Γ id := C.pick 0 (fun _ => rfl)
    ((Bound.input envelope).mono fun _ => Nat.lt_two_pow_self.le)
  have idx : U envelope Γ (fun x => x.length/(2*K)) := input.length.op (.const _) .div
  have levelWord : U envelope Γ j := by
    refine ((Path.Bit.lt idx (.const J)).number (.const J) idx).congr ?_
    intro x
    simp [j,level]
  have seeds := count_bound K (2*K) J
  have exp : U envelope Γ (fun x => j x + 2) := levelWord.op (.const 2) .add
  have switches : U envelope Γ (fun x => (dyadic (j x)).b) := by
    have room : Bound envelope (fun x => 2^(j x+2)) := seeds.mono (by
      intro x
      unfold count j LogRows.order
      exact Nat.pow_le_pow_right (by decide) (by omega))
    exact (power_word exp room).congr fun x => (dyadic_bits (j x)).symm
  have vertices : U envelope Γ (fun x => (dyadic (j x)).n) := by
    refine ((U.const 2).op switches .mul).congr ?_
    intro x
    change 2 * (dyadic (j x)).b = (dyadic (j x)).n
    rw [(dyadic (j x)).n_eq, dyadic_chain, Nat.add_zero]
  have width : U envelope Γ (fun x => reads K (j x)) :=
    (U.const 64).op ((U.const K).op (levelWord.op (.const 3) .add) .mul) .mul
  have degree : U envelope Γ (fun x => LogRows.order K (j x)) :=
    (exp.op (width.op (.const 1) .add) .add).op (.const 1) .add
  have total : U envelope Γ (fun x => count K (j x)) := power_word (degree.op degree .add) seeds
  have printed := selected_matrix g K (j:=j) switches vertices degree total hg
    (fun x => enough _ (by unfold j level; split <;> omega))
  exact compile_E (read_word input (compose hf printed) (Bound.input envelope))

end Multi.Hard.Numeric
