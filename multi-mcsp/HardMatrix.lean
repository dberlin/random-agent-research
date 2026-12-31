module

public import HardLadder
public import HardCells

@[expose] public section
noncomputable section
namespace Multi.Hard
open Multi.TM Classical

variable {X : Type} {m : X → ℕ} {Γ : X → Store} {j a b : X → ℕ}

private def Test (m : X → ℕ) (Γ : X → Store) (p : X → Prop) :=
  U m Γ (fun z => if p z then 1 else 0)

namespace Test
variable {p q : X → Prop}

private theorem eq (ha : U m Γ a) (hb : U m Γ b) : Test m Γ (fun z => a z = b z) := by
  refine (ha.op hb .eq).congr ?_
  intro z
  by_cases h : a z = b z <;> simp [Exec.Op.apply,h]

private theorem both (hp : Test m Γ p) (hq : Test m Γ q) : Test m Γ (fun z => p z ∧ q z) := by
  refine (U.op hp hq .and).congr ?_
  intro z; by_cases h : p z <;> by_cases t : q z <;> simp [Exec.Op.apply,h,t]

private theorem either (hp : Test m Γ p) (hq : Test m Γ q) : Test m Γ (fun z => p z ∨ q z) := by
  refine (U.op hp hq .or).congr ?_
  intro z; by_cases h : p z <;> by_cases t : q z <;> simp [Exec.Op.apply,h,t]

private theorem neg (hp : Test m Γ p) : Test m Γ (fun z => ¬p z) := by
  refine (U.op hp (U.const 0) .eq).congr ?_
  intro z; by_cases h : p z <;> simp [Exec.Op.apply,h]

private theorem iff (hp : Test m Γ p) (hq : Test m Γ q) : Test m Γ (fun z => p z ↔ q z) := by
  refine (U.op hp hq .eq).congr ?_
  intro z; by_cases h : p z <;> by_cases t : q z <;> simp [Exec.Op.apply,h,t]

private theorem link (size : U m Γ (fun z => (dyadic (j z)).b)) (ha : U m Γ a) (hb : U m Γ b) :
    Test m Γ (fun z => forward (dyadic (j z)) (oddWord (j z)) (a z) (b z)) := by
  have ia := ha.op (U.const 2) .div
  have ib := hb.op (U.const 2) .div
  have step := eq ib ((ia.op (U.const 1) .add).op size .mod)
  have side := eq (hb.op (U.const 2) .mod) (ha.op (U.const 2) .mod)
  have plain := (eq (ia.op size .mod) (U.const 0)).neg
  have h := step.both (side.iff plain)
  refine (U.congr h ?_)
  intro z
  simp [forward,oddWord,Exec.Op.apply]
  by_cases test : b z / 2 = (a z / 2 + 1) % (dyadic (j z)).b ∧
      (b z % 2 = a z % 2 ↔ ¬ a z / 2 % (dyadic (j z)).b = 0) <;> simp [test]

private theorem matrix (size : U m Γ (fun z => (dyadic (j z)).b)) (ha : U m Γ a) (hb : U m Γ b) :
    Test m Γ (fun z => entry (dyadic (j z)) (oddWord (j z)) (a z) (b z)) := by
  have rung := (eq (ha.op (U.const 2) .div) (hb.op (U.const 2) .div)).both
    (eq (ha.op (U.const 2) .mod) (hb.op (U.const 2) .mod)).neg
  exact rung.either ((link size ha hb).either (link size hb ha))

end Test

/-- Emit the whole labelled matrix with nested quotient and remainder for the
    row and column indices. No natural-number vertex names are supplied. -/
theorem matrix_word (size : U m Γ (fun z => (dyadic (j z)).b)) :
    C m Γ (fun z => adjacency (j z) (oddWord (j z))) := by
  let n := fun z => (dyadic (j z)).n
  have hn : U m Γ n := ((U.const 2).op size .mul).congr fun z => by
    simp only [n,Exec.Op.apply,(dyadic (j z)).n_eq,dyadic_chain,Nat.add_zero]
  let mat := fun z => adjacency (j z) (oddWord (j z))
  let v := fun z i => (mat z).drop i
  have length (z : X) : (mat z).length = n z * n z := by simp [mat,adjacency,n]
  have len : U m Γ (fun z => (mat z).length) := (hn.op hn .mul).congr fun z => (length z).symm
  have bound (z : X) (i : ℕ) (_hi : i ≤ (mat z).length) : (v z i).length ≤ (mat z).length := by
    simp [v]
  have init : C m Γ (fun z => v z (mat z).length) := C.nil.congr fun z => by simp [v]
  refine (C_range len v _ len.bound bound init ?_).congr fun z => by simp [v,mat]
  intro Y d Δ r i hi lift idx rest
  have check := Test.matrix (j := fun z => j (r z)) (lift.word size)
    (idx.op (lift.word hn) .div) (idx.op (lift.word hn) .mod)
  refine ((U.bits check).cond none (rest.cons false) (rest.cons true)).congr ?_
  intro z
  unfold v
  rw [List.drop_eq_getElem_cons (hi z)]
  simp only [mat,adjacency,List.getElem_map,List.getElem_range,n,Exec.Op.apply]
  by_cases test : entry (dyadic (j (r z))) (oddWord (j (r z)))
      (i z / (dyadic (j (r z))).n) (i z % (dyadic (j (r z))).n) <;> simp [test,unary]

end Multi.Hard
