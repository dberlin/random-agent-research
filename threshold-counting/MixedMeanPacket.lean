module
public import MixedMeanInputs

@[expose] public section
namespace ThresholdCounting.Mixed
open Finset Counted ProductPanel

variable {I : Type} [DecidableEq I] (io : Order I)

/-- Read the original coordinate at each position in increasing order.
    This representation never has to search for the inverse permutation. -/
def numbered (s : Finset I) : Finset (Fin io.items.length) :=
  univ.filter fun k => io.items.get k ∈ s

theorem numbered_eq (s : Finset I) :
    numbered io s = s.map (orderEquiv io).symm.toEmbedding := by
  ext k
  rw [numbered,mem_filter,mem_map]
  simp only [mem_univ,true_and,Equiv.toEmbedding_apply]
  change orderEquiv io k ∈ s ↔ _
  constructor
  · exact fun h => ⟨_,h,(orderEquiv io).symm_apply_apply k⟩
  · rintro ⟨i,h,rfl⟩
    rwa [Equiv.apply_symm_apply]

/-- Order the mask bitvectors in the same pass that emits the rotations.
    For each k the mask costs a visit and at most n character comparisons;
    the probability costs a visit and at most n successive-update reads.
    The rotation list spine and arithmetic are charged by ctermRots.
    With n=0 the masks and probability vector have no cells to write. -/
def packet (p : I → ℚ) (rots : List (Finset I × ℚ)) (ξ : ℚ) : Counted (Request io.items.length) :=
  let n := io.items.length
  ⟨⟨fun k => p (io.items.get k),rots.map fun t => (numbered io t.1,t.2),ξ⟩,
    (rots.length + 1) * (n * (n+1))⟩

theorem packet_eq (p : I → ℚ) (rots : List (Finset I × ℚ)) (ξ : ℚ) :
    packet io p rots ξ = ⟨orderRequest io p rots ξ,
      (rots.length + 1)*(io.items.length*(io.items.length+1))⟩ := by
  simp only [packet,numbered_eq,orderRequest]
  rfl

/-- The original terminal tariff and returned word are unchanged when
    the abstract relabeling is implemented by the explicit scans. -/
theorem packet_call {R : ℕ} (O : MeanOracle R) (p : I → ℚ)
    (rots : List (Finset I × ℚ)) (ξ : ℚ) :
    (do let r ← packet io p rots ξ; O.run _ r : Counted (ℚ × ℚ)) =
    (do tick ((rots.length+1)*(io.items.length*(io.items.length+1)))
        O.run _ (orderRequest io p rots ξ) : Counted (ℚ × ℚ)) := by
  rw [packet_eq]
  rfl

end ThresholdCounting.Mixed
