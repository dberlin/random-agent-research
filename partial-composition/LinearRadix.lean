module
public import LinearIndex

@[expose] public section
namespace PartialComposition.Secret.Linear

variable {N n t : ℕ} {l : List ℕ} {P : Printed n}

/-- The radix per old literal, split as slot, pattern and symbol digits. -/
def radix (N t : ℕ) (l : List ℕ) :=
  weight (bits N) l * (2^(groups N - labels N) * (alphabet t / 2)^groups N)

theorem radix_exact (v : Valid N) :
    radix N t l * 2^labels N = weight (bits N) l * alphabet t ^ groups N := by
  have half : 2 * (alphabet t / 2) = alphabet t :=
    Nat.mul_div_cancel' (dvd_pow_self 2 (by omega : 2*(t+12) ≠ 0))
  unfold radix
  rw [mul_assoc, mul_right_comm (2^(groups N - labels N)), Nat.pow_sub_mul_pow 2 v.le,
    ← mul_pow, half]

def termCount (N : ℕ) : List ℕ → ℕ
  | [] => 2
  | t :: l => termCount N l * radix N t l ^ (groups N ^ l.length)

def position (N : ℕ) : (l : List ℕ) → Fin (groups N ^ l.length) ≃ Place N l
  | [] => ⟨fun _ => (), fun _ => ⟨0,by simp⟩, fun i => by
      apply Fin.ext; change 0 = i.val; have := i.isLt; simp at this; omega, fun _ => rfl⟩
  | _ :: l => (finCongr (pow_succ (groups N) l.length)).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (position N l) (Equiv.refl _)))

def digitAt (N t : ℕ) (l : List ℕ) : Fin (radix N t l) ≃ Fin (weight (bits N) l) × Digit N t :=
  let half := finCongr (show alphabet t / 2 = Fintype.card (Letter t) / 2 by simp [Letter])
  let symbols := finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl (Group N)) half)
  let digit := finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin (2^(groups N - labels N)))) symbols)
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) digit)

/-- Division and remainders only: the previous index and one new digit for
    each old occurrence. The least significant digit belongs to position 0. -/
def unpack (N : ℕ) : (l : List ℕ) → Fin (termCount N l) ≃ Choices N l
  | [] => finTwoEquiv
  | t :: l => finProdFinEquiv.symm.trans (Equiv.prodCongr (unpack N l)
      (finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (position N l) (digitAt N t l))))

def entry (v : Valid N) (l : List ℕ) (i : Fin (termCount N l)) :
    Bool × (Fin (groups N ^ l.length) → ℕ) :=
  let c := unpack N l i
  (colorAt N l c, fun j => keyAt v l c (position N l j))

theorem Access.count (a : Access N l P) : P.terms.card = termCount N l := by
  have h := Fintype.card_congr ((unpack N l).trans a.unrank)
  rw [Fintype.card_fin, Fintype.card_subtype] at h
  exact h.symm

/-- Both the term and position maps are bijective, even if distinct terms
    happen to describe the same conjunction. Padding does not change the keys. -/
theorem Access.indexed (a : Access N l P) (v : Valid N) :
    ∃ (terms : Fin (termCount N l) ≃ Kept P.family)
      (places : Fin (groups N ^ l.length) ≃ P.L),
      ∀ i, (entry v l i).1 = P.family.color (terms i).val ∧
        ∀ j, (entry v l i).2 j = (P.family.key (terms i).val (places j)).val := by
  exact ⟨(unpack N l).trans a.unrank, (position N l).trans a.place,
    fun i => ⟨(a.color _).symm, fun j => (a.key v _ _).symm⟩⟩

#check radix_exact
#print axioms radix_exact
#check Access.count
#print axioms Access.count
#check Access.indexed
#print axioms Access.indexed
end PartialComposition.Secret.Linear
