module

public import FaceLayerLog

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Layer
open Real Finset
variable {ι : Type} {X : ι → ι → ℝ} {I : Finset ι}

def row (X : ι → ι → ℝ) (I : Finset ι) (i : ι) := ∑ j ∈ I, X i j

def form (X : ι → ι → ℝ) (I : Finset ι) (v : ι → ℝ) := ∑ i ∈ I, ∑ j ∈ I, v i*X i j*v j

def energy (I : Finset ι) (v : ι → ℝ) := ∑ i ∈ I, v i^2

lemma energy_nonneg (I : Finset ι) (v : ι → ℝ) : 0 ≤ energy I v := sum_nonneg fun _ _ => sq_nonneg _

lemma rows_upper {C : ℝ} (hc : 0 ≤ C) (hr : energy I (row X I) ≤ C*I.card)
    {v w : ι → ℝ} (hv : ∀ i ∈ I, 0 ≤ v i) (hw : ∀ i ∈ I, v i ≤ w i) :
    (∑ i ∈ I, v i*row X I i) ≤ √C*√(energy I w)*√(I.card:ℝ) := by
  have he : energy I v ≤ energy I w := sum_le_sum fun i hi => pow_le_pow_left₀ (hv i hi) (hw i hi) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hc,Real.sq_sqrt (energy_nonneg _ _),Real.sq_sqrt (by positivity),
    mul_comm C, mul_assoc]
  exact (sum_mul_sq_le_sq_mul_sq I v (row X I)).trans
    (mul_le_mul he hr (energy_nonneg _ _) (energy_nonneg _ _))

lemma layer_cost (hs : ∀ i j, X i j = X j i) (hp : ∀ i j, 0 ≤ X i j)
    (v : ι → ℝ) (t : ℝ) :
    form X I v ≤ form X I (fun i => v i-t)+2*t*(∑ i ∈ I, v i*row X I i) := by
  have he' : (∑ i ∈ I, ∑ j ∈ I, v j*X i j) = ∑ i ∈ I, v i*row X I i := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [row,mul_sum]
    exact sum_congr rfl fun j _ => by rw [hs j i]
  have h (i j : ι) : v i*X i j*v j ≤ (v i-t)*X i j*(v j-t)+t*(v i*X i j)+t*(v j*X i j) := by
    linarith only [mul_nonneg (sq_nonneg t) (hp i j)]
  have ht := sum_le_sum (s := I) fun i _ => sum_le_sum (s := I) fun j _ => h i j
  simp only [sum_add_distrib,← mul_sum] at ht
  rw [he'] at ht
  unfold row at ht ⊢
  unfold form
  linarith only [ht]

variable [DecidableEq ι]

lemma erase_form (X : ι → ι → ℝ) (I : Finset ι) (v : ι → ℝ) {k : ι} (hk : v k = 0) :
    form X (I.erase k) v = form X I v := by
  have h (f : ι → ℝ) (hf : f k = 0) : (∑ i ∈ I.erase k, f i) = ∑ i ∈ I, f i := by
    refine sum_subset (erase_subset _ _) fun i hi hn => ?_
    have e : i = k := by_contra fun h' => hn (mem_erase.mpr ⟨h',hi⟩)
    rw [e,hf]
  unfold form
  refine Eq.trans (h (fun i => ∑ j ∈ I.erase k, v i*X i j*v j) (by simp [hk])) ?_
  exact sum_congr rfl fun i _ => h _ (by simp [hk])

end PachSelection.GramLift.Layer
