module
public import LinearDirectory

@[expose] public section
namespace PartialComposition.Secret.Linear.PrefixRank
variable {A : Type}

/-- At bit `j`, a high branch reduces the desired label to `step j s`. -/
def Counts [DecidableEq A] (zero : A) (step : ℕ → A → A) (C : ℕ → A → ℕ) : Prop :=
  (∀ s, C 0 s = if zero = s then 1 else 0) ∧
  ∀ j s, C (j+1) s = C j s + C j (step j s)

/-- The current high bit is zero precisely in the first block of ranks. -/
def select (step : ℕ → A → A) (C : ℕ → A → ℕ) : ℕ → A → ℕ → ℕ
  | 0, _, _ => 0
  | j+1, s, r =>
    let n := C j s
    if r < n then select step C j s r
    else 2^j + select step C j (step j s) (r-n)

/-- A split on the most significant bit; the low digits stay in numerical order. -/
def Split (read : ℕ → A) (step : ℕ → A → A) (k : ℕ) : Prop :=
  ∀ j < k, ∀ x < 2^j, ∀ s, read (2^j + x) = s ↔ read x = step j s

end PartialComposition.Secret.Linear.PrefixRank
