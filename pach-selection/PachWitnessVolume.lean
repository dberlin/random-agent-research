module

public import PachDiamond
public import PachWitnessTransfer

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open MeasureTheory Matrix Real Finset
open scoped RealInnerProductSpace
variable {d : ℕ}
local notation "ι" => Fin d

lemma real_inner (x y : V d) : ⟪x,y⟫ = ∑ j, y j*x j := by
  simp [PiLp.inner_apply]

def weightedDiamond (v : V d) (r : ℝ) := {x : V d | ∑ j, v j*|x j| ≤ r}

lemma weighted_volume {v : V d} (hp : ∀ i, 0 < v i) {r : ℝ} (hr : 0 < r) :
    volume.real (weightedDiamond v r) = 2^d/(d.factorial:ℝ) * (r^d / ∏ j, v j) := by
  let a (i : ι) := r/v i
  let L := (diagonal a).toLin'
  have he : weightedDiamond v r = WithLp.ofLp ⁻¹' (L '' diamond d) := by
    ext x
    constructor
    · intro hx
      refine ⟨fun j => v j*x j/r,?_,?_⟩
      · change ∑ j, |v j*x j/r| ≤ 1
        have h (j : ι) : |v j*x j/r| = v j*|x j|/r := by
          rw [abs_div,abs_mul,abs_of_pos hr,abs_of_pos (hp j)]
        simp only [h,← sum_div,div_le_one hr]
        exact hx
      · funext j
        simp only [L,toLin'_apply,mulVec_diagonal,a]
        have h := hp j
        field_simp
    · rintro ⟨y,hy,he⟩
      have h (j : ι) : v j*|x j| = r*|y j| := by
        have hx : a j*y j = x j := by simpa [L,toLin'_apply,mulVec_diagonal] using congrFun he j
        rw [← hx,abs_mul,abs_of_pos (show 0 < a j from div_pos hr (hp j)),← mul_assoc]
        unfold a
        rw [mul_div_cancel₀ _ (hp j).ne']
      change ∑ j, v j*|x j| ≤ r
      simp only [h,← mul_sum]
      exact mul_le_of_le_one_right hr.le hy
  rw [Measure.real,he,(PiLp.volume_preserving_ofLp ι).measure_preimage_emb
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toHomeomorph.measurableEmbedding,
    Measure.addHaar_image_linearMap,LinearMap.det_toLin',det_diagonal,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (prod_pos fun j _ => div_pos hr (hp j)),mul_comm]
  change volume.real (diamond d) * (∏ j, r/v j) = _
  rw [diamond_volume,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]

lemma weighted_bound {E : ι → Set (V d)} (hs : SymmetricOn E univ)
    {v : V d} (hp : ∀ i, 0 < v i) (h : Supports E v) (i : ι) :
    volume.real (E i) ≤ 2^d/(d.factorial:ℝ) * ((v i)^d / ∏ j, v j) := by
  rw [← weighted_volume hp (hp i)]
  apply measureReal_mono
  · intro x hx
    have he := h i _ (absolute_mem hs i x hx)
    rw [real_inner,abs_of_pos (hp i)] at he
    exact he
  · intro htop
    have hq : 0 < volume.real (weightedDiamond v (v i)) := by
      rw [weighted_volume hp (hp i)]
      have := hp i
      have := prod_pos (s := univ) (f := fun j => v j) fun j _ => hp j
      positivity
    simp [Measure.real,htop] at hq

/-- Product form of Lemma 3, valid also for lower-dimensional sets.
A single surviving witness controls every volume, so its coordinates
cancel exactly after multiplication. -/
theorem volume_product {E : ι → Set (V d)} (hc : ∀ i, IsCompact (E i))
    (hv : ∀ i, Convex ℝ (E i)) (h : Admissible E) :
    ∏ i, volume.real (E i) ≤ (2^d/(d.factorial:ℝ))^d := by
  obtain ⟨F,hF,hs,hb⟩ := simultaneous h hc hv univ
  obtain ⟨v,hv',he⟩ := hF (fun _ => true)
  have hp (i : ι) : 0 < v i := by simpa using hv' i
  calc
    _ ≤ ∏ i, 2^d/(d.factorial:ℝ) * ((v i)^d / ∏ j, v j) := by
      refine Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun i _ => ?_
      rw [Measure.real,← (hb i).2.2]
      exact weighted_bound hs hp he i
    _ = _ := by
      have hp' := prod_pos (s := univ) (f := fun j => v j) fun j _ => hp j
      have cancel : (∏ i, (v i)^d / ∏ j, v j) = (1:ℝ) := by
        rw [Finset.prod_div_distrib,Finset.prod_const,card_univ,Fintype.card_fin,
          Finset.prod_pow,div_self (pow_pos hp' d).ne']
      rw [prod_mul_distrib,cancel,mul_one,prod_const,card_univ,Fintype.card_fin]

end PachSelection.OrthantWitness
