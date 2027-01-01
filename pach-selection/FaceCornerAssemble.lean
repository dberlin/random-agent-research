module

public import FaceCornerChecks

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

lemma ten (f : ℕ → Bool)
    (h₀ : f 0 = true) (h₁ : f 1 = true) (h₂ : f 2 = true) (h₃ : f 3 = true) (h₄ : f 4 = true)
    (h₅ : f 5 = true) (h₆ : f 6 = true) (h₇ : f 7 = true) (h₈ : f 8 = true) (h₉ : f 9 = true) :
    (List.range 10).all f = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have h := List.mem_range.mp hk
  interval_cases k <;> assumption

lemma row_decades {i : ℕ}
    (h₀ : decade i 0 = true) (h₁ : decade i 1 = true) (h₂ : decade i 2 = true)
    (h₃ : decade i 3 = true) (h₄ : decade i 4 = true) (h₅ : decade i 5 = true)
    (h₆ : decade i 6 = true) (h₇ : decade i 7 = true) (h₈ : decade i 8 = true)
    (h₉ : decade i 9 = true) : row i = true :=
  ten (decade i) h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉

lemma merge {n i j : ℕ} {t m u v : ℤ} (h : Lower (block n i) t m)
    (k : Lower (block n j) u v) (he : j = i+2^n) :
    Lower (block (n+1) i) (t+u) (min m (t+v)) := by
  subst j
  rw [block]; exact lower_join h k

end PachSelection.Orthant.Disphenoid.Band
