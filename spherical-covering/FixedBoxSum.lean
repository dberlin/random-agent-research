module

public import FixedBox

@[expose] public section
namespace SphericalCovering.FixedBox

def sum (n : ℕ) (f : ℕ → FixedBox) : FixedBox :=
  match n with
  | 0 => nat 0
  | j+1 => (sum j f).add (f j)

lemma sum_mem {n : ℕ} {f : ℕ → ℝ} {a : ℕ → FixedBox}
    (h : ∀ j < n, (a j).Contains (f j)) : (sum n a).Contains (∑ j ∈ Finset.range n, f j) := by
  induction n with
  | zero => simpa only [sum,Finset.range_zero,Finset.sum_empty,Nat.cast_zero] using nat_at 0
  | succ j ih =>
    rw [sum,Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h j (by omega))

end SphericalCovering.FixedBox
