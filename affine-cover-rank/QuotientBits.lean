import FlatMatching

namespace AffineCoverRank.Flats
open Finset Real

/-- Apply overlap in the lattice of subspaces containing `H`, with relative rank. -/
lemma quotient_bits {n : ℕ} {ι : Type*} [Fintype ι] (T : Finset (Cube n)) (H : Space n)
    (W : ι → Space n) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {c : ℝ} (hc : 0 ≤ c)
    (sep : ∀ x ∈ T, Isolated T H x)
    (cap : ∀ L : Space n, H ≤ L → ∑ i, p i * ((dim ((H ⊔ W i) ⊓ L) - dim H : ℕ) : ℝ) ≤
      c * ((dim L - dim H : ℕ) : ℝ)) :
    ∑ i, p i * bits T (H ⊔ W i) ≤ c * (T.card * logb 2 T.card) := by
  classical
  let r (L : Set.Ici H) := dim L.val - dim H
  have base (L : Set.Ici H) : dim H ≤ dim L.val := Submodule.finrank_mono L.property
  have add (L : Set.Ici H) : r L + dim H = dim L.val := Nat.sub_add_cancel (base L)
  have strict : StrictMono r := by
    intro A B h
    have lt : dim A.val < dim B.val :=
      Submodule.finrank_lt_finrank_of_lt (show A.val < B.val from h)
    exact (show ∀ a b c d k : ℕ, a + k = c → b + k = d → c < d → a < b by omega)
      _ _ _ _ _ (add A) (add B) lt
  have modular (A B : Set.Ici H) : r A + r B = r (A ⊓ B) + r (A ⊔ B) := by
    have e : dim A.val + dim B.val = dim (A ⊓ B).val + dim (A ⊔ B).val :=
      dim_mod A.val B.val
    rw [← add A, ← add B, ← add (A ⊓ B), ← add (A ⊔ B)] at e
    exact (show ∀ a b c d k : ℕ, a + k + (b + k) = c + k + (d + k) →
      a + b = c + d by omega) _ _ _ _ _ e
  have zero : r ⊥ = 0 := Nat.sub_self (dim H)
  have bound := overlap_supermodular r zero strict modular p hp
    (fun i => ⟨H ⊔ W i, show H ≤ H ⊔ W i from le_sup_left⟩) c (fun L => cap L.val L.property)
    (fun L => bits T L.val) (bits_zero sep) (fun _ _ h => bits_mono T h)
    (fun A B => bits_super T A.val B.val)
  exact bound.trans (mul_le_mul_of_nonneg_left (bits_le T le_rfl ⊤) hc)

end AffineCoverRank.Flats
