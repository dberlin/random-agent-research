module

public import PachUpperSimplex

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open Matrix MeasureTheory Finset
variable {d : ℕ}
local notation "ι" => Fin d

def diamond (d : ℕ) := {x : Fin d → ℝ | ∑ j, |x j| ≤ 1}

def chamber (s : ι → Bool) := {x ∈ diamond d | ∀ j, 0 ≤ (if s j then x j else -x j)}

lemma chamber_compact (s : ι → Bool) : IsCompact (chamber s) := by
  have hc : IsClosed (diamond d) := isClosed_le (by fun_prop) continuous_const
  have hs : IsClosed {x : ι → ℝ | ∀ j, 0 ≤ (if s j then x j else -x j)} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    apply isClosed_le continuous_const
    by_cases h : s j = true
    · simp only [ite_eq_left h]
      exact continuous_apply j
    · simp only [ite_eq_right h]
      fun_prop
  apply (isCompact_Icc (a := fun _ : ι => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset (hc.inter hs)
  intro x hx
  have h (i : ι) := abs_le.mp ((single_le_sum (f := fun j => |x j|)
    (fun _ _ => abs_nonneg _) (mem_univ i)).trans (show ∑ j, |x j| ≤ 1 from hx.1))
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

lemma chamber_volume (s : ι → Bool) : volume.real (chamber s) = 1/(d.factorial:ℝ) := by
  let a (j : ι) : ℝ := if s j then 1 else -1
  let L := (diagonal a).toLin'
  let S := {x : ι → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}
  have hl (x : ι → ℝ) (i : ι) : L x i = a i*x i := by simp [L,toLin'_apply,mulVec_diagonal]
  have ha (i : ι) : |a i| = 1 := by unfold a; split <;> norm_num
  have he : chamber s = L '' S := by
    ext x
    constructor
    · rintro ⟨hx,hs⟩
      refine ⟨fun i => |x i|,⟨fun _ => abs_nonneg _,hx⟩,?_⟩
      funext i
      simp only [hl,a]
      have hi := hs i
      split_ifs at hi ⊢
      · rw [one_mul,abs_of_nonneg hi]
      · rw [abs_of_nonpos (neg_nonneg.mp hi)]; ring
    · rintro ⟨y,⟨hy,hys⟩,rfl⟩
      constructor
      · change ∑ i, |L y i| ≤ 1
        refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hys
        rw [hl,abs_mul,ha,one_mul,abs_of_nonneg (hy i)]
      · intro i
        simp only [hl,a]
        split <;> simpa using hy i
  rw [he,Measure.real,Measure.addHaar_image_linearMap,LinearMap.det_toLin',det_diagonal,
    Finset.abs_prod]
  simp only [ha,prod_const_one,ENNReal.ofReal_one,one_mul]
  exact coeff_simplex_volume d

lemma chamber_disjoint {s t : ι → Bool} (hne : s ≠ t) :
    AEDisjoint volume (chamber s) (chamber t) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have h : chamber s ∩ chamber t ⊆ {x : ι → ℝ | x j = 0} := by
    intro x hx
    have ha := hx.1.2 j
    have hb := hx.2.2 j
    change x j = 0
    cases hs : s j <;> cases ht : t j <;> simp [hs,ht] at hj ha hb <;> linarith
  exact measure_mono_null h (Measure.pi_hyperplane (α := fun _ : ι => ℝ) (fun _ => volume) j 0)

lemma diamond_volume (d : ℕ) : volume.real (diamond d) = 2^d/(d.factorial:ℝ) := by
  classical
  have he : diamond d = ⋃ s ∈ (univ : Finset (Fin d → Bool)), chamber s := by
    ext x
    simp only [mem_univ,Set.iUnion_true,Set.mem_iUnion]
    constructor
    · intro hx
      refine ⟨fun i => decide (0 ≤ x i),hx,fun i => ?_⟩
      simp only [decide_eq_true_eq]
      split <;> linarith
    · rintro ⟨s,hs⟩; exact hs.1
  rw [he,measureReal_biUnion_finset₀ (fun _ _ _ _ h => chamber_disjoint h)
    (fun s _ => (chamber_compact s).measurableSet.nullMeasurableSet)
    (fun s _ => (chamber_compact s).measure_lt_top.ne)]
  simp [chamber_volume,div_eq_mul_inv]

end PachSelection.OrthantWitness
