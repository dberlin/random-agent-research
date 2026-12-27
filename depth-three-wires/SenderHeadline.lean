import SenderRate
import SenderNormalization

namespace DepthThree.Sender.Chronology.Funding.Normalization
open Placement Hierarchy
noncomputable section

/-- The denominator is independent of the wiring, input length and predicate. -/
def factor (d : ℕ) (sym : Bool) :=
  let h := height d sym
  2 * divisor (h+2) h * (2 * (h+2))

theorem factor_pos (d : ℕ) (sym : Bool) : 0 < factor d sym := by
  simp only [factor, divisor]
  positivity

/-- Theorem 22, both choices of top gate. Depth is measured on the original
DAG. Nonconstancy on one left coset suffices for the permutation alphabet. -/
theorem fixed_depth {m : ℕ} (d : ℕ) (sym : Bool) (hm : 2 ≤ m) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {W : ℕ} {B : Type} [Fintype B] {S : B → Type}
      [∀ b, CommMonoid (S b)] [∀ b, Fintype (S b)],
      (∀ b, Fintype.card (S b) ≤ m) → ∀ t : Top W m sym,
      (∀ C : Circuit G n W B S, C.DepthLE d → ∀ f : G → Bool,
        (∃ x y, f x ≠ f y) → (∀ z, C.eval t z = f (List.ofFn z).prod) →
        n * rate (height d sym) n < factor d sym * W) ∧
      (∀ C : Circuit Perm n W B S, C.DepthLE d → ∀ f : Perm → Bool,
        (∃ r : Perm, ∃ x y : G, f (r * x) ≠ f (r * y)) →
        (∀ z, C.eval t z = f (List.ofFn z).prod) →
        n * rate (height d sym) n < factor d sym * W) := by
  let h := height d sym
  obtain ⟨N,large⟩ := Circuit.obstruction d sym hm
  refine ⟨N + ceilingAt h (divisor (h+2) h) + 1, ?_⟩
  intro n hn W B _ S _ _ small t
  have big : ceilingAt h (divisor (h+2) h) < n := by omega
  have hn' : N ≤ n := by omega
  constructor
  · intro C depth f varies correct
    have lower := large n hn' C depth small t (fun _ x => x) f varies correct
    exact absorb big lower (le_refl (2 * (h+2) * W))
  · intro C depth f varies correct
    obtain ⟨r,hr⟩ := varies
    obtain ⟨g,hg,eq⟩ := coset (show 0 < n by omega) r f hr (C.eval t) correct
    have lower := large n hn' C depth small t (letters r) g hg eq
    exact absorb big lower (le_refl (2 * (h+2) * W))

end
end DepthThree.Sender.Chronology.Funding.Normalization
