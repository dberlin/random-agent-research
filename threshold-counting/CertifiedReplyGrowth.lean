module

public import CertifiedFamilyResponse

@[expose] public section
namespace ThresholdCounting.Certified.Cache
open ProductPanel Records Families Finset

variable {I F : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)] [Fintype F] [DecidableEq F] [Nonempty F]
    {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d e : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)
    (D U : ∀ i, K i → ℕ) (he : 0 < ε)

/-- The growth regimes apply to one complete preparation and one later
truth-table query, with a maximum over families rather than a product.
The families need not all use the same growth regime. -/
theorem family_response_growth (hd : ∀ i, Clears (frac (f i) (a i)) (D i))
    (hu : ∀ i y k, (scores (cleared (frac (f i) (a i)) (D i)) y k).natAbs ≤ U i k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1)
    (growth : ∀ i, WidthGrowth (U i)
      (Panel.input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε) e) :
    let L := Panel.largest w letters io ko js f a D U ε
    let out := computedFamilies ko fo U w letters io js f a D he
    ∀ (i : F) (po : Order (K i → Bool)) (event : (K i → Bool) → Bool),
      let r := askFamily letters io ko js fo f a i (truth (ko i) po event) out.val
      |r.val - eventMass w (event ∘ Families.answers f a i)| ≤ ε ∧
      out.cost + r.cost ≤ (Fintype.card F+1)^60 * (L + ⌈1/ε⌉₊)^((e+2)*(374410*2^d+3)) := by
  intro L out i po event r
  obtain ⟨_,_,_,_,_,reply⟩ := answer_families w letters io ko js fo f a D U he hd hu hw total
  obtain ⟨_,_,acc,fee⟩ := reply i po event
  have width := (Panel.growing_families w letters io ko js fo f a D U he hd hu hw total growth).1
  have h : Panel.input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε ≤ L :=
    le_sup (f:=fun j => Panel.input w letters io (ko j) (js j) (f j) (a j) (D j) (U j) ε)
      (mem_univ i)
  have big := (tis_two w letters io (ko i) (js i) (f i) (a i) ε).trans
    (show tableInputSize w letters io (ko i) (js i) (f i) (a i) ε ≤ L by
      unfold Panel.input at h
      omega)
  refine ⟨acc,fee.trans (Nat.mul_le_mul_left _ ?_)⟩
  unfold Panel.familySize
  rw [Nat.add_right_comm _ (Panel.widest U)]
  exact growth_cost big width

end ThresholdCounting.Certified.Cache
