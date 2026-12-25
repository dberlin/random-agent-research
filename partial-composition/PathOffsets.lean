module
public import PathWindow
public import PathFields

@[expose] public section
namespace PartialComposition.Secret.Linear
namespace LocalRead
variable {N t : ℕ} {l : List ℕ}

def block (N t : ℕ) (l : List ℕ) := radixBits N t l * groups N ^ l.length

def start (N t : ℕ) (l : List ℕ) (p : Place N l) :=
  radixBits N t l * ((position N l).symm p).val

theorem fits (p : Place N l) : start N t l p + radixBits N t l ≤ block N t l := by
  rw [start, block, ← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ ((position N l).symm p).isLt

theorem within (j : Group N) : (2*t+23)*j.val + (2*t+23) ≤ (2*t+23)*groups N := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ j.isLt

/-- Strip the newest block, keeping the original seed and every older digit. -/
def parent (i : Fin (termCount N (t :: l))) : Fin (termCount N l) :=
  let a : Fin (termCount N l) × Fin (radix N t l ^ (groups N ^ l.length)) :=
    finProdFinEquiv.symm i
  a.1

theorem parent_val (i : Fin (termCount N (t :: l))) :
    (parent i).val = i.val / 2^block N t l := by
  change i.val / radix N t l ^ (groups N ^ l.length) = _
  rw [radix_dyadic, ← pow_mul]; rfl

def raw (i : Fin (termCount N (t :: l))) (p : Place N l) : Fin (radix N t l) :=
  let a : Fin (termCount N l) × Fin (radix N t l ^ (groups N ^ l.length)) :=
    finProdFinEquiv.symm i
  finFunctionFinEquiv.symm a.2 ((position N l).symm p)

theorem raw_val (i : Fin (termCount N (t :: l))) (p : Place N l) :
    (raw i p).val = window i.val (start N t l p) (radixBits N t l) := by
  let j := (position N l).symm p
  let r := radix N t l
  change i.val % (r ^ (groups N ^ l.length)) / r^j.val % r = _
  have dvd : r^j.val * r ∣ r^(groups N ^ l.length) := by
    rw [← pow_succ]; exact pow_dvd_pow r j.isLt
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd, Nat.mod_mul_right_div_self]
  unfold r
  rw [radix_dyadic, ← pow_mul]; rfl

/-- Absolute offsets in the original integer, without reading any sibling symbol. -/
theorem fields (i : Fin (termCount N (t :: l))) (p : Place N l) (j : Group N) :
    let a := (unpack N (t :: l) i).2 p
    let u := 2*t+23
    let h := u*groups N
    let s := start N t l p
    a.1.val = window i.val (s+(h+(groups N-labels N))) (weightBits (bits N) l) ∧
    a.2.1.val = window i.val (s+h) (groups N-labels N) ∧
    (a.2.2 j).val = window i.val (s+u*j.val) u := by
  let d := raw i p
  let a := digitAt N t l d
  have eq : (unpack N (t :: l) i).2 p = a := rfl
  dsimp only
  rw [eq]
  obtain ⟨slot,pat,letter⟩ := digit_fields d j
  have inside (b v : ℕ) (e : b+v ≤ radixBits N t l) :
      window d.val b v = window i.val (start N t l p+b) v := by
    rw [show d.val = _ from raw_val i p, window_inside _ _ _ _ _ e]
  have hs : a.1.val < 2^weightBits (bits N) l := by
    rw [← weight_dyadic]; exact a.1.isLt
  refine ⟨?_, pat.trans (inside _ _ (by unfold radixBits; omega)),
    letter.trans (inside _ _ (by have := within (t:=t) j; unfold radixBits; omega))⟩
  rw [← inside _ _ (by unfold radixBits; omega), window, ← slot]
  exact (Nat.mod_eq_of_lt hs).symm

#check fields
#print axioms fields
#check parent_val
#print axioms parent_val
end LocalRead
end PartialComposition.Secret.Linear
