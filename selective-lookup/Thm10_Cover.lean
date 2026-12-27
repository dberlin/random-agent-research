module

public import Thm10_Partition
public import Thm10_Ratios

/-! Put all layer patterns into affine spaces of the original parity layer.
No surjection from address tuples onto a separately encoded ball is assumed. -/

@[expose] public section
namespace SelectiveLookup.Feedback
open Finset Real
noncomputable section

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]

private def support (v : Vec ι) : Finset ι := univ.filter fun a => v a ≠ 0

private theorem weight (x : I → ι) : (support (oddVec x)).card ≤ Fintype.card I := by
  have h : support (oddVec x) ⊆ univ.image x := by
    intro i hi
    by_contra hh
    have he : (univ.filter fun j => x j = i) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun j hj he => hh (mem_image.mpr ⟨j,hj,he⟩)
    exact (mem_filter.mp hi).2 (by simp [oddVec, he])
  exact (card_le_card h).trans (card_image_le.trans card_univ.le)

omit [DecidableEq ι] in
private theorem match_value (v w : Vec ι) (i : ι) (h : i ∈ support v ↔ i ∈ support w) :
    v i = w i := by
  rcases FirstBit.zmod2_cases (v i) with hv | hv <;>
    rcases FirstBit.zmod2_cases (w i) with hw | hw <;> simp [support, hv, hw] at h ⊢

private theorem to_flats {J : Type} [Fintype J] {q : ℕ} (hq : q < Fintype.card ι)
    (F : J → Finset ι × Finset ι) (hc : ∀ j, (F j).1.card = q + 1)
    (hp : ∀ x : I → ι, ∃ j, ∀ a ∉ (F j).1, a ∈ support (oddVec x) ↔ a ∈ (F j).2) :
    affineCover (Set.range (oddVec : (I → ι) → Vec ι)) q ≤ Fintype.card J := by
  classical
  let good (j : J) (x : I → ι) := ∀ a ∉ (F j).1, a ∈ support (oddVec x) ↔ a ∈ (F j).2
  let u (j : J) := if h : ∃ x, good j x then oddVec h.choose else (0 : Vec ι)
  let e := Fintype.equivFin J
  apply Nat.sInf_le
  change Covered _ _ _
  refine ⟨fun i => (u (e.symm i), direction (F (e.symm i)).1ᶜ), ?_, ?_⟩
  · intro i
    apply le_trans (direction_dimension (F (e.symm i)).1ᶜ (by rw [card_compl, hc]; omega))
    rw [card_compl, hc]
    omega
  · rintro _ ⟨x,rfl⟩
    obtain ⟨j,hj⟩ := hp x
    have hg : ∃ y, good j y := ⟨x,hj⟩
    refine ⟨e j, ?_⟩
    simp only [Equiv.symm_apply_apply, u, hg, ↓reduceDIte]
    constructor
    · intro a ha
      have hn := mem_compl.mp ha
      exact sub_eq_zero.mpr (match_value _ _ a ((hj a hn).trans (hg.choose_spec a hn).symm))
    · have hs (y : I → ι) : ∑ i, oddVec y i = ∑ _ : I, (1 : ZMod 2) := by
        simpa [dotProduct] using (sum_lookup_eq y (1 : Vec ι)).symm
      simp only [Pi.sub_apply, sum_sub_distrib, hs, sub_self]

theorem affine_upper (I : Type) [Fintype I] {q : ℕ} (hq : q < Fintype.card ι)
    (hB : 2 * Fintype.card I ≤ Fintype.card ι) :
    (affineCover (Set.range (oddVec : (I → ι) → Vec ι)) q : ℝ) ≤
      (Fintype.card I + 1 : ℝ) ^ 2 * (2 + Fintype.card I * log (Fintype.card ι)) *
        ((parityCount (Fintype.card ι) (Fintype.card I) : ℝ) / parityCount (q + 1) (Fintype.card I)) := by
  let B := Fintype.card I
  let M := Fintype.card ι
  have hv (j : Fin (B + 1)) : 2 * j.val ≤ M := by unfold M B at *; omega
  choose F hF hcov using fun j : Fin (B + 1) => cover_layer ι (Nat.succ_le_of_lt hq) (hv j)
  let J := Σ j : Fin (B + 1), Fin (layerBudget M (q + 1) j)
  have h : affineCover (Set.range (oddVec : (I → ι) → Vec ι)) q ≤ Fintype.card J := by
    refine to_flats hq (fun i : J => F i.1 i.2) (fun i => hF _ _) ?_
    intro x
    let j : Fin (B + 1) := ⟨_, Nat.lt_succ_of_le (weight x)⟩
    obtain ⟨i,hi⟩ := hcov j (support (oddVec x)) rfl
    exact ⟨⟨j,i⟩,hi⟩
  simp only [J, Fintype.card_sigma, Fintype.card_fin] at h
  exact (Nat.cast_le.mpr h).trans (total_budget (Nat.succ_pos _) (Nat.succ_le_of_lt hq) hB)

end
end SelectiveLookup.Feedback
