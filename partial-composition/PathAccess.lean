module
public import PathDecode

@[expose] public section
namespace PartialComposition.Secret.Linear
namespace LocalRead
variable {N : ℕ}

/-- The default for out-of-range reads is immaterial by `sites_lt`. -/
def extend {n : ℕ} (b : Fin n → Bool) (i : ℕ) := if h : i < n then b ⟨i,h⟩ else false

def literal (large : 16 ≤ depth N) (j : Fin (groups N ^ (plan N).length))
    (b : Fin (indexBits N (plan N)) → Bool) : Bool × ℕ :=
  decode (valid large) (plan N) (position N (plan N) j) (extend b)

/-- Fixed reads of the *index* suffice for the color and one address of the
    actual printed entry. The position need not be the first in its group. -/
theorem local_access (large : 16 ≤ depth N) (j : Fin (groups N ^ (plan N).length)) :
    let S := sites N (plan N) (position N (plan N) j)
    S.length ≤ 1 + (1+4*(depth N+1)) * (2064 * Nat.log 2 N) ∧
    (∀ i ∈ S, i < indexBits N (plan N)) ∧
    (∀ b c : Fin (indexBits N (plan N)) → Bool,
      (∀ i : Fin (indexBits N (plan N)), i.val ∈ S → b i = c i) →
      literal large j b = literal large j c) ∧
    ∀ b : Fin (indexBits N (plan N)) → Bool,
      let term := emitTerm N large (bitIndex N (plan N) b)
      literal large j b = (term.1, term.2.1[j.val]) := by
  refine ⟨(sites_length _).le.trans (pathBits_bound large), fun _ hi => sites_lt _ hi, ?_, ?_⟩
  · intro b c agree
    apply decode_congr
    intro i hi
    have h := sites_lt _ hi
    simpa only [extend, dite_eq_left h] using agree ⟨i,h⟩ hi
  · intro b
    let x := bitIndex N (plan N) b
    let p := position N (plan N) j
    have eq : literal large j b = decode (valid large) (plan N) p (stream x.val) := by
      apply decode_congr
      intro i hi
      have h := sites_lt _ hi
      have bit := window_bit b ⟨i,h⟩
      change x.val / 2^i % 2 = _ at bit
      rw [extend, dite_eq_left h, stream, bit]
      cases b ⟨i,h⟩ <;> rfl
    rw [eq, decode_stream]
    exact Prod.ext rfl ((materialize_spec (valid large) _ (unpack N (plan N) x)).2 j).symm

#check local_access
#print axioms local_access
end LocalRead
end PartialComposition.Secret.Linear
