module

public import DenseHCNegativeMask

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

/-- Intermediate implication of the graph argument. No algorithm or choice
of a canonical partition is built into the definition. -/
def CompletionTheorem (α : ℝ) (K b n₀ : ℕ) :=
  ∀ n ≥ n₀, ∀ G : DGraph (Fin n), Legal false G → HasFactor α G →
    ∃ k ≤ K, ∃ p : Labels (Fin n) (Fin k), Imbalance p b ∧
      (Hamiltonian (virtual G p) ↔ Hamiltonian G)

variable {K b n₀ : ℕ} {α : ℝ}

namespace CompletionTheorem

noncomputable def slots (K b n₀ : ℕ) :=
  maskSlots K (budget K b) + n₀ + budget K b + 2

theorem cover (h : CompletionTheorem α K b n₀) (hk : 1 ≤ K) (n : ℕ) :
    Covers α (Color.family K (slots K b n₀) n) := by
  intro G legal no dense
  by_cases small : n ≤ slots K b n₀
  · exact ⟨G,Color.small small hk legal,no,fun _ _ he => he⟩
  unfold slots at small
  have : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun e =>
    Nat.zero_ne_one (congrArg Fin.val e)⟩⟩
  obtain ⟨k,hk',p,hb,eq⟩ := h n (by omega) G legal dense
  have hcard : Fintype.card (Fin k) ≤ K := by simpa using hk'
  have fit : budget K b < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨Z,hz,A,hn,hsub⟩ := negative_mask legal hcard hb le_rfl fit (fun hv => no (eq.mp hv))
  have hd : Z.card ≤ slots K b n₀ := by unfold slots; omega
  obtain ⟨c,hc⟩ := Color.encode G p Z A hk' hd
  exact ⟨mask G p Z A,mem_image.mpr ⟨c,mem_univ _,hc⟩,hn,hsub⟩

/-- The exact finite counting bound and a linear-order consequence, with
one rate independent of the list length, graph order, certificate and map. -/
theorem projection (h : CompletionTheorem α K b n₀) (hk : 1 ≤ K) :
    ∃ B : ℕ, ∀ {n w r : ℕ} {u : Bool} {F : Data w → DGraph (Fin n)},
      6 ≤ w → 1 ≤ r → Projection r u F →
      ((negatives α F).card * (2 ^ r) ^ (length w / (4 * r)) ≤
        2 ^ (length w + B * n) * (2 ^ r - 1) ^ (length w / (4 * r))) ∧
      (∀ d : ℕ, 2 ^ length w ≤ (negatives α F).card * 2 ^ d →
        length w < 4 * r * 2 ^ r * (B * n + d + 1)) := by
  let B := Color.rate K (slots K b n₀)
  refine ⟨B,?_⟩
  intro n w r u F hw hr hp
  have cv := h.cover hk n
  have cost := Color.family_size K (slots K b n₀) n
  constructor
  · let m := length w / (4 * r)
    have hm : r * m ≤ length w / 4 := by
      have h1 : 4 * r * m ≤ length w := Nat.mul_div_le _ _
      rw [mul_assoc] at h1
      omega
    calc
      _ ≤ _ := hp.count hw hr cv hm
      _ ≤ 2 ^ (B * n) * (2 ^ length w * (2 ^ r - 1) ^ m) := Nat.mul_le_mul_right _ cost
      _ = _ := by rw [pow_add,← mul_assoc,mul_comm (2 ^ (B * n))]
  · exact fun _ hd => hp.deficit hw hr cv cost hd

end CompletionTheorem
end DenseHC.Factor
