module
public import WeightedPackets
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Certificate
open Finset

variable {I : Type} [Fintype I] {w : I → ℕ} {D : ℕ}

private def boxes (w : I → ℕ) (D : ℕ) (i : I) : Set ((I → ℝ) → ℝ) :=
  if w i ≤ D then packet w (D-w i) (fun z => 1-z i ^ 2) else {0}

private def envelope (w : I → ℕ) (D : ℕ) : Set ((I → ℝ) → ℝ) :=
  (fun (a : ((I → ℝ) → ℝ) × (I → (I → ℝ) → ℝ)) z => a.1 z + ∑ i, a.2 i z) ''
    ((packet w D (fun _ => 1)) ×ˢ Set.univ.pi (boxes w D))

private theorem compact_envelope (pos : ∀ i, 0 < w i) (D : ℕ) :
    IsCompact (envelope w D) := by
  have box (i : I) : IsCompact (boxes w D i) := by
    unfold boxes; split
    · exact packet_compact pos _ _
    · exact isCompact_singleton
  apply IsCompact.image ((packet_compact pos D (fun _ => 1)).prod (isCompact_univ_pi box))
  apply continuous_pi
  intro z
  fun_prop

private theorem envelope_cone {p : (I → ℝ) → ℝ} (hp : p ∈ envelope w D) :
    Cone w (fun i z => z i) D p := by
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩ := hp
  refine (packet_cone ha (d:=D) (fun q hq => ?_)).add (Cone.sum univ b ?_)
  · simpa only [one_mul] using Cone.square hq
  · intro i _
    have h : b i ∈ boxes w D i := hb i (Set.mem_univ i)
    unfold boxes at h
    split at h
    · rename_i le
      exact packet_cone h fun _ hq => Cone.generator i le hq
    · rw [Set.mem_singleton_iff.mp h]; exact Cone.zero

private theorem envelope_mem (pos : ∀ i, 0 < w i) {p : (I → ℝ) → ℝ}
    (hp : Cone w (fun i z => z i) D p) (bound : ∀ z, p z ≤ 1) : p ∈ envelope w D := by
  obtain ⟨n,a,b,ha,hb,hzero,he⟩ := hp.split
  let A (z : I → ℝ) := ∑ k, a k z ^ 2
  let B (i : I) (z : I → ℝ) := (1-z i ^ 2) * ∑ k, b i k z ^ 2
  have total (z) : A z + ∑ i, B i z ≤ 1 := (he z).symm.trans_le (bound z)
  have strict (z : I → ℝ) (hz : ∀ i, |z i| < 1) (i : I) : 0 < 1-z i ^ 2 := by
    obtain ⟨l,u⟩ := abs_lt.mp (hz i)
    nlinarith
  have nn (z) (hz : ∀ i, |z i| < 1) (i : I) : 0 ≤ B i z :=
    mul_nonneg (strict z hz i).le (sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨(A,B),⟨?_,?_⟩,funext fun z => (he z).symm⟩
  · have h := packet_mem (c:=fun _ => 1) pos (fun _ _ => zero_lt_one) a ha (by
      intro z hz
      rw [one_mul]
      exact (le_add_of_nonneg_right (sum_nonneg fun i _ => nn z hz i)).trans (total z))
    simpa only [one_mul] using h
  · intro i _
    unfold boxes
    split
    · apply packet_mem pos (fun z hz => strict z hz i) (b i) (hb i)
      intro z hz
      have lo : 0 ≤ A z := sum_nonneg fun _ _ => sq_nonneg _
      exact (single_le_sum (f:=fun j => B j z) (fun j _ => nn z hz j) (mem_univ i)).trans
        ((le_add_of_nonneg_left lo).trans (total z))
    · rename_i h
      apply Set.mem_singleton_iff.mpr
      funext z
      simp [B, hzero i (lt_of_not_ge h)]

/-- Compactness is in the topology of pointwise convergence on all of real
space. In particular no identity is lost at the boundary of the cube. -/
theorem compact_means (pos : ∀ i, 0 < w i) (D : ℕ) :
    IsCompact {m : (I → ℝ) → ℝ | Budget w (fun i z => z i) D m ∧
      Cone w (fun i z => z i) D (fun z => 1 - m z ^ 2)} := by
  let F (m : (I → ℝ) → ℝ) (z : I → ℝ) := 1 - m z ^ 2
  have cont : Continuous F := by unfold F; fun_prop
  have hc := (root_compact w pos D (fun _ => 1)).inter_right
    ((compact_envelope pos D).isClosed.preimage cont)
  refine Eq.mpr (congrArg IsCompact ?_) hc
  ext m
  constructor
  · rintro ⟨hm,h⟩
    refine ⟨⟨hm,fun z hz => ?_⟩,envelope_mem pos h (fun z => sub_le_self _ (sq_nonneg _))⟩
    exact (sq_le_one_iff_abs_le_one _).mp (sub_nonneg.mp (h.nonneg (z:=z) (fun i => (hz i).le)))
  · rintro ⟨⟨hm,_⟩,h⟩
    exact ⟨hm,envelope_cone h⟩

#check compact_means
#print axioms compact_means
end PartialComposition.Weighted.Certificate
