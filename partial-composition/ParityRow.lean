module
public import ParityModel

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {N t : ℕ} {l : List ℕ}

private theorem row_affine (v : Valid N) (f : Group N → Mask (labels N))
    (u w z : ℕ) (b a : Draw N t l) :
    row v t l f (u ^^^ w ^^^ z) a = row v t l f u b * row v t l f w b * row v t l f z a := by
  unfold row
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← Mask.add, ← Mask.add]
  unfold out assemble
  rw [← finish_affine, ← half_add, ← half_add]
  simp

theorem reduce_row (v : Valid N) (f : Group N → Mask (labels N)) (x : ℕ)
    (b : Draw N t l) (h : ∀ a, row v t l f x a = row v t l f x b) :
    ∃ (g : Mask (labels N)) (s : ℝ), s*s = 1 ∧ ∀ y a, row v t l f y a = s * g.val y := by
  have sq (y : ℕ) : row v t l f y b * row v t l f y b = 1 := by
    unfold row
    rw [← prod_mul_distrib]
    exact prod_eq_one fun j _ => (f j).sq _
  have fixed (y : ℕ) (a : Draw N t l) : row v t l f y a = row v t l f y b := by
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, h a, mul_assoc, sq, mul_one]
      using row_affine v f y x x b a
  let s := row v t l f 0 b
  have hs : s * s = 1 := sq 0
  refine ⟨⟨fun y => s * row v t l f y b, hs, ?_, ?_⟩, s, hs, ?_⟩
  · intro y z
    have add := row_affine v f y z 0 b b
    rw [Nat.xor_zero] at add
    rw [add]
    unfold s
    ac_rfl
  · intro y
    have trunc : Fin.ofNat (2^labels N) (y % 2^labels N) = Fin.ofNat (2^labels N) y :=
      Fin.ext (Nat.mod_mod _ _)
    have bit (j : Group N) (r : ℕ) :
        halfBit v j (y % 2^labels N) r = halfBit v j y r :=
      congrArg (fun z => (selectPattern (reader N) z (v.count z) v.le (Fin.ofNat _ r)).val j) trunc
    simp only [row, out, assemble, bit]
  · intro y a
    dsimp only
    rw [← mul_assoc, hs, one_mul, fixed y a]

#check reduce_row
#print axioms reduce_row
end
end PartialComposition.Secret.Linear.ParityPrice
