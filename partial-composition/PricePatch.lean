module

public import TariffMachine

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff.RAM
open LocalRead
variable {m N : ℕ}

/-- A packed mask is its own address: the j-th address line is the j-th
    mask bit. There is no search through the enumeration to obtain an index. -/
theorem address_bit (u : Bits m) (j : Fin m) :
    ((word m).symm u).val.testBit j.val = u j := by
  rw [← word_bit,Equiv.apply_symm_apply]

lemma restore {α : Type} (V : Vector α (2^m)) : store (load V) = V := by
  ext i hi
  simp [store,load]

/-- The update key comes from one contiguous slot field of a mask. -/
def write (N t : ℕ) (l : List ℕ) (P : Vector Cost (2^labels N)) (u : Address N)
    (A : Vector Cost (2^weightBits (bits N) l)) :=
  if admissible N t u then
    let j := ((word _).symm (field N t l u)).val
    let v := min (load P u) A[j]
    A.set j v
  else A

lemma write_spec (t : ℕ) (l : List ℕ) (P : Vector Cost (2^labels N)) (u : Address N)
    (A : Vector Cost (2^weightBits (bits N) l)) :
    load (write N t l P u A) = offer N t l (load P) u (load A) := by
  funext b
  rw [write,offer]
  split
  · by_cases e : b = field N t l u
    · subst b; simp [load]
    have ne : ((word _).symm (field N t l u)).val ≠ ((word _).symm b).val :=
      fun h => e ((word _).symm.injective (Fin.ext h.symm))
    rw [Function.update_of_ne e]
    simp [load,ne]
  · rfl

/-- Descend once through the masks. The accumulator always is the full
    current vector, never a stack of deferred functional updates. The
    initial scan writes all infinity flags, including for absent keys. -/
def fill (N t : ℕ) (l : List ℕ) (P : Vector Cost (2^labels N)) : List (Address N) →
    Vector Cost (2^weightBits (bits N) l) × ℕ
  | [] => (Vector.replicate _ ⊤,2^weightBits (bits N) l)
  | u::xs =>
    let a := fill N t l P xs
    (write N t l P u a.1,a.2+1)

lemma fill_spec (t : ℕ) (l : List ℕ) (P : Vector Cost (2^labels N)) (xs : List (Address N)) :
    load (fill N t l P xs).1 = xs.foldr (offer N t l (load P)) (fun _ => ⊤) ∧
      (fill N t l P xs).2 = 2^weightBits (bits N) l + xs.length := by
  induction xs with
  | nil => exact ⟨by funext j; simp [fill,load],rfl⟩
  | cons u xs ih =>
    simp only [fill,List.foldr_cons,write_spec,ih.1,ih.2,List.length_cons,Nat.add_assoc,and_self]

theorem fill_scan (t : ℕ) (l : List ℕ) (P : Vector Cost (2^labels N)) :
    fill N t l P (scan (labels N)) =
      (store (scatter N t l (load P)),2^weightBits (bits N) l + 2^labels N) := by
  obtain ⟨a,b⟩ := fill_spec t l P (scan (labels N))
  have z := congrArg store a
  rw [restore] at z
  rw [scan_length] at b
  exact Prod.ext z b

end PartialComposition.Secret.Linear.ParityPrice.Tariff.RAM
