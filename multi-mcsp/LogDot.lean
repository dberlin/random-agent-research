module

public import LogRecurrence
public import HardIndex
public import ForcedBits

@[expose] public section
namespace Multi.Hard.LogRows
open Finset Multi.TM Multi.Hard.Path

variable {X : Type} {m n d seed t i : X → ℕ} {xs : X → List Bool} {Γ : X → Store}

/-- Generic bounded summation of bits; the accumulator never exceeds n. -/
theorem bitSum (hn : U m Γ n) (f : X → ℕ → Bool)
    (each : ∀ {Y : Type} {e : Y → ℕ} {Δ : Y → Store} (r : Y → X) (i : Y → ℕ),
      (∀ y, i y < n (r y)) → Lift m Γ e Δ r → U e Δ i → Bit e Δ (fun y => f (r y) (i y))) :
    U m Γ (fun z => ∑ k ∈ range (n z), (f z k).toNat) := by
  let src := fun z => unary (n z)
  let tally := fun z j => ∑ k ∈ range j, (f z k).toNat
  let v := fun z j => unary (tally z j)
  have hi (y : StepsOf src) : y.2.val < n y.1 := by simpa [src] using y.2.isLt
  have init : C m Γ (fun z => v z 0) := C.nil.congr fun z => by simp [v,tally,unary]
  have acc : U (fun y : StepsOf src => m y.1) (frame Γ src v) (fun y => tally y.1 y.2.val) := by
    apply C.acc src v
    refine (hn.bound.pull (fun y : StepsOf src => y.1)).mono ?_
    intro y
    unfold v tally
    rw [unary_length]
    calc
      _ ≤ ∑ _k ∈ range y.2.val, 1 := sum_le_sum (fun _ _ => Bool.toNat_le _)
      _ ≤ n y.1 := by simpa using (hi y).le
  have hit := each (fun y : StepsOf src => y.1) (fun y => y.2.val) hi
    (fun h => h.up src v) (hn.bits.idx v)
  have body := acc.op hit.word .add
  refine (hn.bits.fold v init (body.bits.congr ?_)).congr ?_
  · intro y; simp [v,tally,sum_range_succ,Exec.Op.apply]
  · intro z; simp [v,tally]

theorem seedBit (hs : U m Γ seed) (idx : U m Γ i) (pay : Bound m (fun z => 2^i z)) :
    Bit m Γ (fun z => (seed z).testBit (i z)) := by
  refine (Bit.eq ((hs.op (power_word idx pay) .div).op (.const 2) .mod) (.const 1)).congr ?_
  intro z
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rfl

theorem dot_word (hd : U m Γ d) (hs : U m Γ seed) (ht : U m Γ t) (hx : C m Γ xs)
    (pay : Bound m (fun z => 2^(d z+d z))) : U m Γ (fun z => dot (d z) (seed z) (t z) (xs z)) := by
  let f := fun z i => (seed z).testBit (d z+i) && (xs z)[t z-d z+i]?.getD false
  refine (bitSum hd f ?_).congr ?_
  · intro Y e Δ r i hi lift idx
    have a : U e Δ (fun y => d (r y)+i y) := (lift.word hd).op idx .add
    have cap : U m Γ (fun z => 2^(d z+d z)) := power_word (hd.op hd .add) pay
    have w := seedBit (lift.word hs) a ((lift.word cap).bound.mono fun y =>
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_left (hi y).le _))
    have b : Bit e Δ (fun y => (xs (r y))[t (r y)-d (r y)+i y]?.getD false) :=
      (lift hx).bit (((lift.word ht).op (lift.word hd) .sub).op idx .add)
    exact (w.pick b (.const false)).congr fun y => by
      unfold f; cases (seed (r y)).testBit (d (r y)+i y) <;> rfl
  · intro z
    unfold dot f
    apply sum_congr rfl
    intro k _
    cases (seed z).testBit (d z+k) <;> cases (xs z)[t z-d z+k]?.getD false <;> rfl

/-- Cap the initial-bit position before exponentiating: once t≥d the
    recurrence branch is used, and forming 2^t could exceed the clock. -/
theorem next_bit (hd : U m Γ d) (hs : U m Γ seed) (ht : U m Γ t) (hx : C m Γ xs)
    (pay : Bound m (fun z => 2^(d z+d z))) :
    Bit m Γ (fun z => next (d z) (seed z) (t z) (xs z)) := by
  have initial := seedBit hs (ht.min hd) (pay.mono fun z => Nat.pow_le_pow_right (by decide)
    ((min_le_right _ _).trans (Nat.le_add_right _ _)))
  have sum := dot_word hd hs ht hx pay
  have odd := Bit.eq (sum.op (.const 2) .mod) (.const 1)
  refine ((Bit.lt ht hd).pick initial odd).congr ?_
  intro z
  by_cases h : t z < d z
  · simp [next,h,min_eq_left h.le]
  · by_cases oddBit : dot (d z) (seed z) (t z) (xs z) % 2 = 1 <;>
      simp [next,h,Exec.Op.apply,oddBit]

end Multi.Hard.LogRows
