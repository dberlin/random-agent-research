module

public import CopyPadded
import all ReferenceSelector
import all Synthesis

@[expose] public section
noncomputable section
namespace Multi.CopyPadded
open Finset Classical Lookup Clone Reference

attribute [local instance high] Reference.tableEq

variable {N k : ℕ}

/-- In a complete binary address space, reversal complements exactly the live bits. -/
theorem reverse_bit {w i j : ℕ} (hi : i < 2^w) (hj : j < w) :
    (2^w-1-i).testBit j = true ↔ ¬ i.testBit j = true := by
  have split : 2^w = 2^j * (2*2^(w-(j+1))) := by
    rw [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le hj]
  have pos : 0 < 2^j := by positivity
  have h : (2^w-1-i) / 2^j + i / 2^j + 1 = 2*2^(w-(j+1)) := by
    have a := Nat.div_add_mod i (2^j)
    have b := Nat.div_add_mod (2^w-1-i) (2^j)
    have c := Nat.mod_lt i pos
    have d := Nat.mod_lt (2^w-1-i) pos
    let q := (2^w-1-i) / 2^j + i / 2^j
    have hlt : 2^j * q < 2^j * (2*2^(w-(j+1))) := by
      unfold q
      rw [← split, Nat.mul_add]
      omega
    have hle : 2^j * (2*2^(w-(j+1))) < 2^j * (q+2) := by
      unfold q
      rw [Nat.mul_add, Nat.mul_add, ← split]
      omega
    have lo := Nat.lt_of_mul_lt_mul_left hlt
    have hi' := Nat.lt_of_mul_lt_mul_left hle
    change q + 1 = _
    omega
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  omega

private def reflectIndex (i : Fin N) : Fin (block N) :=
  ⟨block N - 1 - i.val, by have : 0 < block N := Nat.two_pow_pos _; omega⟩

/-- Rank decoding uses the opposite convention to the original vertex labels.
Shift the padded interval monotonically, then complement the address wires. -/
private theorem rawRead (h : Scale k (block N) N) :
    Reads N 0 (fun i : Fin N => mono (code N i ∩ univ)) (3*unitCost k) := by
  have cap : N ≤ block N := Nat.le_pow_clog (by decide) N
  have width : Nat.clog 2 (block N) = Nat.clog 2 N := Nat.clog_pow 2 _ (by decide)
  let shift : Fin (block N) → Fin N := fun i => ⟨i.val - (block N - N), by have := h.pos; omega⟩
  have monoShift : Monotone shift := fun _ _ le => Nat.sub_le_sub_right le _
  have base := orderedRead h (labelRead N univ) shift monoShift (by omega : 0 + block N ≤ block N)
  let pins := fun j : Addr (block N) =>
    neg (mono {(Sum.inr (j.cast width) : CodeBit N ⊕ Addr N)})
  have price : Fits (univ.image pins) (unitCost k) := by
    obtain ⟨p,hp,len,_,all⟩ := Multi.batch univ pins (l := []) .nil
      (fun _ _ => .inv (.inl (.inr ⟨_,rfl⟩)))
    refine ⟨p,hp,?_,?_⟩
    · rw [len, List.length_nil, zero_add, card_univ, Fintype.card_fin]
      have := h.bounds.2.1
      omega
    · intro f hf
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
      exact .inr (all i hi)
  have spec : ∀ (i : Fin N) b u, hit N 0 i.val b u → ∀ j, pins j b u ↔
      (reflectIndex (N := N) i).val.testBit j.val = true := by
    intro i b u hu j
    have lt : j.val < Nat.clog 2 N := width ▸ j.isLt
    have bit := reverse_bit (i.isLt.trans_le cap) lt
    rw [show (reflectIndex i).val = 2^Nat.clog 2 N - 1 - i.val from rfl, bit]
    simpa [pins, neg, mono, binaryCode] using not_congr (hu (j.cast width) (mem_univ _))
  refine (viaLookup base reflectIndex pins price spec).change (by have := h.bounds.1; omega) ?_
  intro i b u
  have eq : (shift (reflectIndex i)).rev = i := by
    apply Fin.ext
    rw [Fin.val_rev]
    simp only [shift, reflectIndex]
    omega
  rw [eq]

#print axioms reverse_bit
end Multi.CopyPadded
end
