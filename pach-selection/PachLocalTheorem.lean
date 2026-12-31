module

public import PachLocalSlope
public import PachAngleTheorem

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant Filter Topology FacetWeights Finset
variable {n q : ℕ}
local notation "ι" => Fin (n+2)

lemma gram_distance (T : FacetSimplex n) :
    T.weights.distance = Orthant.frobenius (fun i j => T.u i ⬝ᵥ T.u j - regular n i j) := by
  unfold distance Orthant.frobenius
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change T.weights.H i j ^ 2 = (T.u i ⬝ᵥ T.u j - regular n i j) ^ 2
  rw [← T.gram,← T.weights.gap_eq]
  ring

lemma regular_distance_zero (T : FacetSimplex n) (hr : T.Regular) : T.weights.distance = 0 := by
  rw [T.gram_distance]
  simp [Orthant.frobenius,T.normals_of_regular hr]

/-- Theorem 11, local part. The same linear lower bound works throughout
one Frobenius neighborhood in the space of Gram matrices. -/
theorem theorem11_local (hP : Plackett ι) (hq : 2 ≤ q) (hqn : q ≤ n) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ T : FacetSimplex n, T.weights.distance < ε →
      c*T.weights.distance ≤ benchmark hqn - T.minimumAngle hqn := by
  by_contra! h
  let δ (k : ℕ) := 1/((k:ℝ)+1)
  have hδ (k : ℕ) : 0 < δ k := by unfold δ; positivity
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose T hsmall hbad using fun k => h (δ k) (δ k) (hδ k) (hδ k)
  let G (k : ℕ) := (T k).weights
  have hp (k : ℕ) : 0 < (G k).distance := by
    apply (G k).distance_pos
    apply (T k).nonflat
    intro hr
    have h' := hbad k
    rw [(T k).minimum_regular hqn hr,(T k).regular_distance_zero hr,mul_zero,sub_self] at h'
    exact lt_irrefl _ h'
  have ht : Tendsto (fun k => (G k).distance) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => (hp k).le) (fun k => (hsmall k).le)
  obtain ⟨A,φ,hφ,hA,hs,hd,hz,hne⟩ := limiting_direction G hp ht
  obtain ⟨I,hc,hpos⟩ := incidence_detect hq (by rw [Fintype.card_fin]; omega) hs hd hz.ge hne
  obtain ⟨b,hb,hder⟩ := local_slope hP (I := I) (G := fun k => G (φ k))
    (by omega) (by omega) (fun k => (T (φ k)).gram_positive I (by omega))
    (ht.comp hφ.tendsto_atTop) hA hd
  have hw (k : ℕ) : (regularAngle I - (G (φ k)).angle I)/(G (φ k)).distance ≤ δ (φ k) := by
    rw [div_le_iff₀ (hp _),← benchmark_eq hqn hc]
    have hm := (T (φ k)).minimum_le hqn hc
    rw [(T (φ k)).internalAngle_eq] at hm
    exact (sub_le_sub_left hm _).trans (hbad (φ k)).le
  exact (mul_pos hb hpos).not_ge (le_of_tendsto_of_tendsto hder (hlim.comp hφ.tendsto_atTop) (Eventually.of_forall hw))

theorem strict_local (hP : Plackett ι) (hq : 2 ≤ q) (hqn : q ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ T : FacetSimplex n, T.weights.distance < ε → ¬T.Regular →
      T.minimumAngle hqn < benchmark hqn := by
  obtain ⟨ε,c,hε,hc,h⟩ := theorem11_local hP hq hqn
  exact ⟨ε,hε,fun T ht hn => sub_pos.mp ((mul_pos hc (T.weights.distance_pos (T.nonflat hn))).trans_le
    (h T ht))⟩

end PachSelection.FacetSimplex
