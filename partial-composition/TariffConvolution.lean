module

public import TariffScatter

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open Finset LocalRead
variable {m N t : ℕ} {l : List ℕ}

def blank (m : ℕ) : Bits m := fun _ => false
def shift (u v : Bits m) : Bits m := fun j => u j ^^ v j

lemma blank_value (s : ℕ) : (decode (blank m)).val s = 1 := by
  suffices decode (blank m) = unit m from congrArg (fun f => f.val s) this
  apply mask_ext
  intro j
  rw [at_position]
  rfl

lemma blank_iff (u : Bits m) : u = blank m ↔ ∀ s, 1 = (decode u).val s := by
  constructor
  · rintro rfl s; exact (blank_value _).symm
  · intro h
    funext j
    apply (tag_eq _ _).mp
    rw [← at_position,← h]
    rfl

lemma shift_value (u v : Bits m) (s : ℕ) :
    (decode (shift u v)).val s = (decode u).val s * (decode v).val s := by
  suffices decode (shift u v) = joinMask (decode u) (decode v) from congrArg (fun f => f.val s) this
  apply mask_ext
  intro j
  change (decode (shift u v)).val (2^j.val) = (decode u).val (2^j.val) * (decode v).val (2^j.val)
  rw [at_position,at_position,at_position]
  exact tag_xor _ _

def origin (m : ℕ) (s : Bits m) : Cost := if s = blank m then 0 else ⊤

def convolve (C D : Bits m → Cost) (s : Bits m) : Cost :=
  minimum fun u => C u + D (shift s u)

/-- Sequential rows, retaining the entry at the zero key at every step.
    A whole convolution is evaluated once, not once per parent mask. -/
def row (C : Bits m → Cost) : ℕ → Bits m → Cost
  | 0 => origin m
  | n+1 => convolve C (row C n)

def Carries (N t : ℕ) (l : List ℕ) (P : Price N) (S : Finset (Group N)) (s : Key N l)
    (F : Group N → Ticket N) : Prop :=
  (∀ j ∈ S, priced N t l P (F j).1 (F j).2) ∧
    ∀ z, ∏ j ∈ S, slot (N:=N) t l (F j).1 z = (decode s).val z

lemma one_step {p : Table N} {P : Price N} (rep : Represents N p P) (n d : ℕ) (s : Key N l) :
    row (scatter N t l p) (n+1) s ≤ (d : Cost) ↔
    ∃ (u : Address N) (c r : ℕ), priced N t l P (decode u) c ∧ c+r ≤ d ∧
      row (scatter N t l p) n (shift s (field N t l u)) ≤ (r : Cost) := by
  rw [row,convolve,minimum_le]
  simp only [add_le,scatter_le rep]
  constructor
  · rintro ⟨a,x,y,le,⟨u,c,b,h,rfl⟩,prev⟩
    exact ⟨u,c,y,h,(Nat.add_le_add_right b _).trans le,prev⟩
  · rintro ⟨u,c,r,h,le,prev⟩
    exact ⟨_,c,r,le,⟨u,c,le_rfl,h,rfl⟩,prev⟩

lemma toggled (u : Address N) (s : Key N l) (P : ℕ → ℝ) :
    (∀ z, P z = (decode (shift s (field N t l u))).val z) ↔
    ∀ z, slot (N:=N) t l (decode u) z * P z = (decode s).val z := by
  simp_rw [shift_value,field_eq]
  constructor
  · intro h z
    rw [h,mul_left_comm,Mask.sq,mul_one]
  · intro h z
    rw [← h, mul_right_comm,Mask.sq,one_mul]

end PartialComposition.Secret.Linear.ParityPrice.Tariff
