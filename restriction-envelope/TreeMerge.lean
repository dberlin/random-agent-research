import TreeInformation
import TreeNoise
import TreeAverage

noncomputable section
namespace RestrictionEnvelope.Tree
open Finset Real
variable {Ω ι κ α : Type} [Fintype Ω] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (w : Ω → ℝ) (X : Ω → ι → Bool) (L : κ → Ω → α)
    {p γ η A : ℝ} {R h : ℕ}

omit [Fintype ι] [Nonempty ι] in
private theorem sample_right (l : List ι) (p : ℝ) (f : Finset ι → ℝ) (c : ℝ) :
    sample p l (fun F => f F*c) = sample p l f*c := by
  simp only [mul_comm _ c,sample_mul]

private theorem total (T : Levels κ h) (C : Finset (Finset κ)) (hC : C ⊆ T.nodes)
    (f : Finset κ → ℝ) (hf : ∀ I, 0 ≤ f I) :
    ∑ I ∈ C, f I ≤ ∑ d, ∑ I ∈ T.atDepth d, f I := by
  refine (sum_le_sum_of_subset_of_nonneg hC (fun i _ _ => hf i)).trans ?_
  unfold Levels.nodes
  suffices ∀ S : Finset (Fin (h+1)), ∑ I ∈ S.biUnion T.atDepth, f I ≤
      ∑ d ∈ S, ∑ I ∈ T.atDepth d, f I from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert d S hd ih =>
    have eq : (insert d S).biUnion T.atDepth = T.atDepth d ∪ S.biUnion T.atDepth := by
      ext I
      simp [mem_biUnion]
    rw [eq,sum_insert hd]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => hf i)

/-- The sampled volume is the only first moment of the random set of
flippable coordinates needed in the entropy estimate. -/
theorem merge (T : Levels κ h) (C : Finset (Finset κ))
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (hl : ∀ i x y, X x = X y → L i x = L i y)
    (hc : C.Nonempty) (hC : C ⊆ T.nodes) (hk : C.card ≤ R+1)
    (hp : 0 < p) (hp' : 2*p ≤ 1) (he : 0 < η) (he' : η ≤ 1/16)
    (hA : A = 8*((R:ℝ)+1)*logTwo (3*exp 1/η)) (hg : γ = exp (-A*log 2))
    (hv : 2*η*(p*Fintype.card ι) ≤ sample p univ.toList (fun F => volume w (allowed w X L C F))) :
    A*γ*η ≤ fraction (residualEntropy w X (labelTuple L (C.biUnion id))) p +
      ∑ d, ∑ I ∈ T.atDepth d, liveCorrelation w X (labelTuple L I) p := by
  have he1 : η ≤ 1 := by linarith
  obtain ⟨_,hγ,hγ',hh⟩ := parameters he he1 hA hg
  have hb := sample_mono hp.le (show p ≤ 1 by linarith) univ.toList
    (fun F => merge_at w X L C F hw hs hl hc hγ hγ' he he1 hh
      (fun _ _ hv hn => reverse_slack hv hn hγ hγ' he he'))
  have hn : 0 < p*(Fintype.card ι:ℝ) := mul_pos hp (by exact_mod_cast Fintype.card_pos)
  have gain := noise_gain he he1 hA hg hn.le hv (Nat.cast_nonneg C.card)
    (by exact_mod_cast hk : (C.card:ℝ) ≤ R+1)
  have nn (I : Finset κ) : 0 ≤ liveCorrelation w X (labelTuple L I) p := by
    unfold liveCorrelation
    rw [liveMarginals_eq]
    exact (correlation_bounds (residualEntropy_empty w X (labelTuple L I))
      (residualEntropy_supermodular w X (labelTuple L I) hw) hp hp').1
  refine le_trans ?_ (add_le_add le_rfl (total T C hC _ nn))
  unfold fraction liveCorrelation
  simp only [div_eq_mul_inv,← sum_mul,← add_mul]
  rw [← div_eq_mul_inv,le_div_iff₀ hn]
  simp only [sample_add,sample_sum,sample_sub,sample_mul,sample_right,sample_card,
    sum_add_distrib,sum_const,nsmul_eq_mul] at hb
  linarith only [hb,gain]

#print axioms merge
end RestrictionEnvelope.Tree
