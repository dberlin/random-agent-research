module

public import FaceDisphenoidCorner
public import FaceSelector

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Disphenoid
open Finset Real
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι} {i j k l : ι}
variable {x y z a b : ℝ}

lemma Quad.card (h : Quad I i j k l) : I.card = 4 := by
  rw [h.eq,show ({i,j,k,l} : Finset ι) = insert l {i,j,k} by ext; simp; tauto,
    card_insert_of_notMem h.hl,card_insert_of_notMem (by simp [h.hij,h.hki.symm]),
    card_insert_of_notMem (by simp [h.hkj.symm]),card_singleton]

lemma corner_mono (hP : Plackett ι) (h : Quad I i j k l)
    (ha : a < 1/2) (hb : b ≤ z) (hz : z ≤ a) (ht : 0 ≤ a+a+b) (ht' : a+a+z < 1) :
    probability I (model i j k l a a z) ≤ probability I (model i j k l a a b) := by
  have p := model_pattern h a a z
  have q := model_pattern h a a b
  refine probability_mono hP (positive h p (by linarith) ht' ha ha (by linarith))
    (positive h q ht (by linarith) ha ha (by linarith)) (fun r _ => (p.diag r).trans (q.diag r).symm)
    (fun r _ s _ => ?_)
  unfold model
  split_ifs <;> linarith

/-- The same angular endpoint suffices regardless of the ordering of the
three opposite-pair means. -/
theorem corner_comparison (hP : Plackett ι) (h : Quad I i j k l) (p : Pattern A i j k l x y z)
    {r : ℝ} (ha : a < 1/2) (hx : x ≤ a) (hy : y ≤ a) (hz : z ≤ a)
    (ht : 0 ≤ a+a+b) (hs : a+a+b ≤ x+y+z) (ht' : x+y+z < 1)
    (hend : ∀ i j k l, Quad I i j k l → probability I (model i j k l a a b) < r) :
    probability I A < r := by
  have aux {i j k l : ι} {x y z : ℝ} (hq : Quad I i j k l) (hp : Pattern A i j k l x y z)
      (hu : x ≤ a) (hv : y ≤ a) (hw : z ≤ a) (h₁ : z ≤ x) (h₂ : z ≤ y)
      (h₃ : a+a+b ≤ x+y+z) (h₄ : x+y+z < 1) : probability I A < r := by
    refine (corner hP hq hp (ht.trans h₃) h₄ ha hu hv h₁ h₂).trans_lt ?_
    exact (corner_mono hP hq ha (by linarith) (by linarith) ht (by linarith)).trans_lt
      (hend _ _ _ _ hq)
  rcases le_total z x with hzx | hxz
  · rcases le_total z y with hzy | hyz
    · exact aux h p hx hy hz hzx hzy hs ht'
    · exact aux h.swap_last p.swap_last hx hz hy (hyz.trans hzx) hyz (by linarith) (by linarith)
  · rcases le_total x y with hxy | hyx
    · exact aux h.rotate p.rotate hy hz hx hxy hxz (by linarith) (by linarith)
    · exact aux h.swap_last p.swap_last hx hz hy hyx (hyx.trans hxz) (by linarith) (by linarith)

end PachSelection.Orthant.Disphenoid

namespace PachSelection.FacetSimplex
open Finset FacetWeights Orthant Orthant.Disphenoid
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- The only two analytic comparisons required after localization.
`matching` compares actual and averaged opposite edges; `endpoint` is the
one-parameter symmetric extremal family. -/
theorem four_of_matching_endpoint (hN : 26 ≤ n+2) (hne : ¬T.Regular)
    (hm : T.weights.M ≤ 6.16*s n)
    (matching : ∀ I : Finset ι, ∀ i j k l, Quad I i j k l → T.weights.Passes i j k l →
      T.weights.angle I ≤ probability I (model i j k l
        ((T.weights.x i j+T.weights.x k l)/2) ((T.weights.x i k+T.weights.x j l)/2)
        ((T.weights.x i l+T.weights.x j k)/2)))
    (endpoint : ∀ I : Finset ι, ∀ i j k l, Quad I i j k l → ∀ t : ℝ, 0 < t → t ≤ 5.16*s n →
      probability I (model i j k l (s n+t) (s n+t) (s n-1.735*t)) < regularAngle I) :
    ∃ I : Finset ι, I.card = 4 ∧ T.internalAngle I < regularAngle I := by
  obtain ⟨i,j,k,l,hij,hki,hkj,hl,hpass⟩ := T.weights.four_selector_26 hN hm (T.nonflat hne)
  let I : Finset ι := {i,j,k,l}
  have hq : Quad I i j k l := ⟨hij,hki,hkj,hl,rfl⟩
  have hb := matching I i j k l hq hpass
  obtain ⟨t,ht,ht',hs,hx,hy,hz⟩ := hpass
  have hs₀ : 0 < s n := by unfold s; positivity
  have hs₁ : s n ≤ 0.04 := by
    have hn : 25 ≤ (n:ℝ)+1 := by exact_mod_cast (show 25 ≤ n+1 by omega)
    rw [s,div_le_iff₀ (by positivity)]; linarith
  unfold rawFour at hs
  refine ⟨I,hq.card,((T.internalAngle_eq I).trans_le hb).trans_lt ?_⟩
  exact corner_comparison (plackett ι) hq (model_pattern hq _ _ _) (a := s n+t)
    (b := s n-1.735*t) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (fun a b c d h => endpoint I a b c d h t ht ht')

end PachSelection.FacetSimplex
