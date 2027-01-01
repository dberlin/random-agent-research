module

public import FaceStarBoxes

@[expose] public section
namespace PachSelection.Orthant.Star

lemma four (f : ℕ → Bool) (i : ℕ) (a : f i = true) (b : f (i+1) = true)
    (c : f (i+2) = true) (d : f (i+3) = true) : ∀ j < 4, f (i+j) = true := by
  intro j hj
  interval_cases j <;> assumption

lemma sixteen (f : ℕ → Bool) (a : ∀ j < 4, f (0+j) = true) (b : ∀ j < 4, f (4+j) = true)
    (c : ∀ j < 4, f (8+j) = true) (d : ∀ j < 4, f (12+j) = true) : ∀ j < 16, f j = true := by
  intro j hj
  rcases lt_or_ge j 4 with h|h
  · simpa only [zero_add] using a j h
  rcases lt_or_ge j 8 with h'|h'
  · simpa only [Nat.add_sub_of_le h] using b (j-4) (by omega)
  rcases lt_or_ge j 12 with h''|h''
  · simpa only [Nat.add_sub_of_le h'] using c (j-8) (by omega)
  simpa only [Nat.add_sub_of_le h''] using d (j-12) (by omega)

def Row (i : ℕ) := ∀ j < 16, tile i j = true

lemma ten {f : ℕ → Prop} {i : ℕ} (h₀ : f i) (h₁ : f (i+1)) (h₂ : f (i+2)) (h₃ : f (i+3))
    (h₄ : f (i+4)) (h₅ : f (i+5)) (h₆ : f (i+6)) (h₇ : f (i+7)) (h₈ : f (i+8)) (h₉ : f (i+9)) :
    ∀ j < 10, f (i+j) := by
  intro j hj
  interval_cases j <;> assumption

lemma hundred (f : ℕ → Prop) (h : ∀ i < 10, ∀ j < 10, f (10*i+j)) : ∀ k < 100, f k := by
  intro k hk
  simpa only [Nat.div_add_mod] using h (k/10) (by omega) (k%10) (by omega)

end PachSelection.Orthant.Star
