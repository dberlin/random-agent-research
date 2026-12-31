module

public import HardAddress
public import HardCells

@[expose] public section
namespace Multi.Hard
open Multi.TM

variable {X : Type} {m : X → ℕ} {Γ : X → Store} {x y : X → List Bool} {a : X → ℕ}

/-- Doubling a unary word j times is allowed only after charging its whole
    final length to the ambient size parameter. -/
theorem power_word (ha : U m Γ a) (pay : Bound m (fun z => 2^a z)) :
    U m Γ (fun z => 2^a z) := by
  let s := fun z => unary (a z)
  let v := fun (_ : X) (i : ℕ) => unary (2^i)
  have acc : U (fun y : StepsOf s => m y.1) (frame Γ s v) (fun y => 2^y.2.val) := by
    apply C.acc s v
    refine (pay.pull (fun y : StepsOf s => y.1)).mono ?_
    intro y
    unfold v
    rw [unary_length]
    exact Nat.pow_le_pow_right (by decide) (by simpa [s] using y.2.isLt.le)
  have step := acc.op (U.const 2) .mul
  refine (ha.bits.fold v (U.const 1).bits (step.bits.congr ?_)).congr ?_
  · intro y; simp [v,Exec.Op.apply,pow_succ]
  · intro z; simp [v]

/-- Assemble the scalar input rank in reverse order, charging the full
    binary-to-unary conversion. -/
theorem rank_word (hx : C m Γ x) (pay : Bound m (fun z => 2^(x z).length)) :
    U m Γ (fun z => rank (x z)) := by
  let v := fun z i => unary (rank ((x z).drop i))
  have bound (z : X) (i : ℕ) (_hi : i ≤ (x z).length) : (v z i).length ≤ 2^(x z).length := by
    unfold v
    rw [unary_length]
    exact (rank_lt _).le.trans (Nat.pow_le_pow_right (by decide) (by simp))
  have init : C m Γ (fun z => v z (x z).length) := C.nil.congr fun z => by simp [v,rank,unary]
  refine (C_range hx.length v _ pay bound init ?_).congr fun z => by simp [v]
  intro Y d Δ r i hi lift idx rest
  have tail : U d Δ (fun z => rank ((x (r z)).drop (i z+1))) := rest
  refine (((U.const 2).op tail .mul).op ((lift hx).bit idx) .add).bits.congr ?_
  intro z
  simp only [Exec.Op.apply,v,List.getElem?_eq_getElem (hi z)]
  rw [List.drop_eq_getElem_cons (hi z),rank,Nat.bit_val]
  rfl

/-- Read rank modulo the printed length. Empty outputs and short inputs have
    the same total semantics as `address`, without an arity promise. -/
theorem read_word (hx : C m Γ x) (hy : C m Γ y) (pay : Bound m (fun z => 2^(x z).length)) :
    C m Γ (fun z => [address (x z) (y z)]) := by
  have hit := hy.bit ((rank_word hx pay).op hy.length .mod)
  refine (hit.bits.cond none (C.nil.cons false) (C.nil.cons true)).congr ?_
  intro z
  simp only [address,Exec.Op.apply]
  have emit (b : Bool) :
      (if (unary b.toNat).head? = none then [false] else [true]) = [b] := by
    cases b <;> rfl
  exact emit _

end Multi.Hard
