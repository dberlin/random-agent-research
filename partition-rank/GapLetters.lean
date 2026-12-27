module

public import GapRoot

@[expose] public section
noncomputable section
namespace PureWords.Gap

variable {D : Type}

abbrev Half (p d : ℕ) := Fin d → ZMod p
abbrev Letters (p d : ℕ) := Half p d × Half p d
abbrev Digits (d : ℕ) := Fin d ⊕ Fin d

def letter {p d : ℕ} (x : D) (i : D → Letters p d) : Digits d → ZMod p :=
  Sum.elim (i x).1 (i x).2

theorem letter_eq {p d : ℕ} (x : D) (i j : D → Letters p d) :
    letter x i = letter x j ↔ i x = j x := by
  constructor
  · intro h
    exact Prod.ext (funext fun w => congrFun h (.inl w)) (funext fun w => congrFun h (.inr w))
  · intro h; simp [letter,h]

end PureWords.Gap
end
