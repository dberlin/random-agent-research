module

public import PachRefineCover

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix Real
variable {d : ℕ} {ι : Type*} [Fintype ι] {Q : ι → Mat d}

lemma sublaw {p : ι → ℝ} (nn : ∀ i, 0 ≤ p i) (mass : ∑ i, p i ≤ 1) (i : ι)
    (pos : (Q i).PosSemidef) : Cover Q (∑ j, p j • Q j) := by
  classical
  let r := 1-∑ j, p j
  have rn : 0 ≤ r := sub_nonneg.mpr mass
  refine ⟨fun j => p j + if i = j then r else 0,
    fun j => add_nonneg (nn _) (by split; exact rn; exact le_rfl),?_,?_⟩
  · simp [sum_add_distrib,r]
  simp only [add_smul,sum_add_distrib,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true,
    add_sub_cancel_left]
  exact pos.smul rn

lemma triple {A H B : Mat d} (ha : Cover Q A) (hh : Cover Q H) (hb : Cover Q B)
    {q : ℝ} (hq : 0 < q) : Cover Q ((1+2*q)⁻¹ • (A+q • (H+B))) := by
  have mid : Cover Q ((1/2:ℝ) • H+(1/2:ℝ) • B) :=
    cover_convex Q hh hb (by norm_num) (by norm_num) (by norm_num)
  have z : Cover Q ((1+2*q)⁻¹ • A + (2*q/(1+2*q)) • ((1/2:ℝ) • H+(1/2:ℝ) • B)) :=
    cover_convex Q ha mid (by positivity) (by positivity) (by field_simp)
  rw [smul_add,smul_smul,smul_add]
  rw [smul_add,smul_smul,smul_smul,show 2*q/(1+2*q)*(1/2) = (1+2*q)⁻¹*q by field_simp] at z
  exact z

lemma normalization {q : Vec d} (hq : ∀ i, 0 < q i) :
    exp (-(2*∑ i, q i)) ≤ ∏ i, (1+2*q i)⁻¹ := by
  rw [mul_sum,← Finset.sum_neg_distrib,exp_sum]
  refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => ?_
  rw [exp_neg]
  have pos : 0 < 1+2*q i := by have := hq i; positivity
  simpa only [one_div] using one_div_le_one_div_of_le pos
    ((add_comm (1:ℝ) (2*q i)).le.trans (add_one_le_exp _))

variable {κ : Fin d → Type*} [∀ i, Fintype (κ i)] {D : ∀ i, κ i → Mat d}

/-- The pencil can charge different costs to narrow, fixed and missing colors.
The estimate is for a probability mixture on the original lists. -/
theorem mixture {q : Vec d} {v : Fin d → Vec d} {H B : Fin d → Mat d}
    (hq : ∀ i, 0 < q i) (hi : ∀ i, q i ≤ 1)
    (ph : ∀ i, (H i).PosSemidef) (pb : ∀ i, (B i).PosSemidef)
    (cv : ∀ i, Cover (D i) (vecMulVec (v i) (v i)))
    (ch : ∀ i, Cover (D i) (H i)) (cb : ∀ i, Cover (D i) (B i))
    {L : ℝ} (cap : ∀ z : Vec d, (∀ i, 0 < z i) → exp L*(∏ i, z i) ≤
      (∑ i, z i • (vecMulVec (v i) (v i) + q i^2 • (H i+B i))).det) :
    ∃ p : ∀ i, κ i → ℝ, law p ∧ exp (L-3*∑ i, q i) ≤ mixed (average D p) := by
  let G := fun i => q i • (H i+B i)
  let A := fun i => vecMulVec (v i) (v i)+G i
  have pg (i) : (G i).PosSemidef := ((ph i).add (pb i)).smul (hq i).le
  have pa (i) : (A i).PosSemidef := (outer_psd (v i)).add (pg i)
  have coeff : exp (-(∑ i, q i))*exp L ≤ mixed A := by
    refine pencil v pg hq hi ?_
    intro z hz
    simpa only [G,smul_smul,← sq] using cap z hz
  let w := fun i => (1+2*q i)⁻¹
  have cover (i) : Cover (D i) (w i • A i) := triple (cv i) (ch i) (cb i) (hq i)
  choose p nn mass dom using cover
  refine ⟨p,⟨nn,mass⟩,?_⟩
  have pw (i) : 0 ≤ w i := by have := hq i; unfold w; positivity
  refine le_trans ?_ (mixed_mono (A := fun i => w i • A i) (fun i => (pa i).smul (pw i)) dom)
  rw [mixed_smul pa w,show L-3*∑ i, q i = -(2*∑ i, q i)+(-(∑ i, q i)+L) by ring,exp_add,exp_add]
  exact mul_le_mul (normalization hq) coeff (by positivity) (prod_nonneg fun i _ => pw i)

end PachSelection.Refine
