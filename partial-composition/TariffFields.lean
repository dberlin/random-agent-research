module

public import TariffCode

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open LocalRead Finset
variable {N t : ℕ} {l : List ℕ}

abbrev Address (N : ℕ) := Bits (labels N)
abbrev Key (N : ℕ) (l : List ℕ) := Bits (weightBits (bits N) l)

def field (N t : ℕ) (l : List ℕ) (u : Address N) : Key N l :=
  fun j => read u (2*t+24+bits N+j.val)

def admissible (N t : ℕ) (u : Address N) : Bool :=
  decide (∀ j : Fin (labels N), j.val < 2*t+23 → u j = false) && read u (2*t+23)

private lemma low (N t : ℕ) (l : List ℕ) (j : ℕ) (h : j < 2*t+23) :
    finish t l (first N) 0 (2^j) false = 2^j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [finish_bit]
  split
  · rfl
  have hi : j ≠ i := by omega
  simp [first,hi]

private lemma signal (N t : ℕ) (l : List ℕ) : finish t l (first N) 0 0 true = 2^(2*t+23) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [finish_bit,Nat.testBit_two_pow]
  by_cases h : i = 2*t+23
  · subst i; simp
  simp [h,Ne.symm h,first]

lemma admissible_iff (N t : ℕ) (l : List ℕ) (u : Address N) :
    admissible N t u = true ↔ clean (N:=N) t l (decode u) ∧ half (N:=N) t l (decode u) = -1 := by
  rw [admissible,Bool.and_eq_true,decide_eq_true_eq,half,signal,at_bit]
  refine and_congr ?_ (tag_eq _ true).symm
  constructor
  · intro h a
    change (∏ j ∈ univ.filter (fun i => u i), -sgn ((finish t l (first N) 0 a false).testBit j.val)) = 1
    refine prod_eq_one fun j hj => ?_
    have ne : ¬ j.val < 2*t+23 := by
      intro lt
      exact Bool.false_ne_true ((h j lt).symm.trans (mem_filter.mp hj).2)
    simp [finish_bit,ne,first,sgn]
  · intro h j hj
    have e := h (2^j.val)
    rw [low N t l _ hj,at_position] at e
    exact (tag_eq _ false).mp e

private def slotCharacter (N t : ℕ) (l : List ℕ) (f : Mask (labels N)) : Mask (weightBits (bits N) l) where
  val := slot (N:=N) t l f
  zero := by
    have e : finish t l (first N) 0 0 false = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp [finish_bit,first]
    rw [slot,e,f.zero]
  add x y := by
    unfold slot
    rw [← f.add]
    apply congrArg f.val
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor,finish_bit]
    split_ifs <;> simp [first]
  trunc x := by
    unfold slot
    apply congrArg f.val
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [finish_bit,Nat.testBit_mod_two_pow]
    split_ifs <;> first | rfl | simp [show i-(2*t+24+bits N) < weightBits (bits N) l by omega]

lemma field_eq (N t : ℕ) (l : List ℕ) (u : Address N) (s : ℕ) :
    slot (N:=N) t l (decode u) s = (decode (field N t l u)).val s := by
  suffices slotCharacter N t l (decode u) = decode (field N t l u) from
    congrArg (fun f => f.val s) this
  apply mask_ext
  intro j
  have e : finish t l (first N) (2^j.val) 0 false = 2^(2*t+24+bits N+j.val) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [finish_bit,Nat.testBit_two_pow]
    by_cases h : i = 2*t+24+bits N+j.val
    · subst i
      simp [show ¬ 2*t+24+bits N+j.val < 2*t+23 by omega,
        show 2*t+24+bits N+j.val ≠ 2*t+23 by omega,
        show 2*t+24+bits N+j.val < 2*t+24+bits N+weightBits (bits N) l by omega]
    rw [Nat.testBit_two_pow,decide_eq_false (Ne.symm h)]
    split_ifs <;> first | rfl | exact decide_eq_false (by omega) | simp [first]
  change (decode u).val (finish t l (first N) (2^j.val) 0 false) = _
  rw [e,at_bit,at_position]
  rfl

end PartialComposition.Secret.Linear.ParityPrice.Tariff
