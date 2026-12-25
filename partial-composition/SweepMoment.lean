module
public import SweepCharacter
public import LinearPreprocess

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep
open Greedy Finset
variable {m : ℕ}

/-- Signed part of the original score, used only in the correctness proof. -/
def moment (w : Multiset (Finset (Fin m) × ℕ)) (y : Fin m → Bool) : ℤ :=
  (w.map fun p => (p.2 : ℤ) * chi p.1 y).sum

theorem score (w : Multiset (Finset (Fin m) × ℕ)) (y : Fin m → Bool) :
    (cost w y : ℤ) = 2 * ((w.map Prod.snd).sum : ℕ) + moment w y := by
  induction w using Multiset.induction_on with
  | empty => simp [cost, moment]
  | cons a w ih =>
    unfold cost moment at *
    simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, Nat.cast_mul, factor_eq, ih]
    ring

theorem translate (w : Multiset (Finset (Fin m) × ℕ)) (x y : Fin m → Bool) :
    moment (advance w x) y = 2 * moment w y + moment w (fun j => x j == y j) := by
  induction w using Multiset.induction_on with
  | empty => simp [moment, advance]
  | cons a w ih =>
    unfold moment advance at *
    simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_mul, factor_eq, chi_mul, ih]
    ring

theorem initial (y : Fin m → Bool) :
    1 + moment (pack fun _ => 1) y = if y = (fun _ => true) then (2:ℤ)^m else 0 := by
  rw [moment, pack, Multiset.map_map]
  change 1 + ∑ v ∈ rows (Fin m), ((1 : ℕ) : ℤ) * chi v y = _
  simpa only [Nat.cast_one, one_mul] using chi_sum y

#check score
#print axioms score
#check translate
#print axioms translate
#check initial
#print axioms initial
end PartialComposition.Secret.Linear.Sweep
