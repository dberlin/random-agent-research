module

public import PachOrthantWitness

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open Finset
variable {d : ℕ}

/-- The combination of two nonnegative multiples groups to one
representative, also when both coefficients vanish. -/
lemma group_pair {A : Set (V d)} (h : Convex ℝ A) {x y : V d} (hx : x ∈ A) (hy : y ∈ A)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z ∈ A, (a+b) • z = a • x + b • y := by
  rcases (add_nonneg ha hb).eq_or_lt with hz|hp
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    exact ⟨x,hx,by simp [ha',hb']⟩
  refine ⟨_,h hx hy (div_nonneg ha hp.le) (div_nonneg hb hp.le)
    (by rw [← add_div,div_self hp.ne']),?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']

def polarity (s : Fin d → Bool) (i : Fin d) : ℝ := if s i then 1 else -1

lemma polarity_ne (s : Fin d → Bool) (i : Fin d) : polarity s i ≠ 0 := by unfold polarity; split <;> norm_num

/-- Separation is imposed on choices in the convex hulls themselves. -/
def Independent (R : Fin d → Set (V d)) := ∀ y : Fin d → V d, (∀ i, y i ∈ R i) → LinearIndependent ℝ y

def mixes (s : Fin d → Bool) (R : Fin d → Set (V d)) := {x |
  ∃ (a : Fin d → ℝ) (y : Fin d → V d), (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ (∀ i, y i ∈ R i) ∧
    ∑ i, polarity s i • (a i • y i) = x}

variable {R : Fin d → Set (V d)}

lemma mixes_convex (s : Fin d → Bool) (h : ∀ i, Convex ℝ (R i)) : Convex ℝ (mixes s R) := by
  rintro _ ⟨a,x,ha,ha',hx,rfl⟩ _ ⟨b,y,hb,hb',hy,rfl⟩ t u ht hu htu
  choose z hz he using fun i => group_pair (h i) (hx i) (hy i)
    (mul_nonneg ht (ha i)) (mul_nonneg hu (hb i))
  refine ⟨fun i => t*a i+u*b i,z,fun i => add_nonneg (mul_nonneg ht (ha i))
    (mul_nonneg hu (hb i)),?_,hz,?_⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum,ha',hb',mul_one,mul_one,htu]
  · rw [Finset.smul_sum,Finset.smul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [he]
    module

lemma Independent.zero_out (h : Independent R) (s : Fin d → Bool) : (0:V d) ∉ mixes s R := by
  rintro ⟨a,y,_,ha,hy,he⟩
  have hz (i : Fin d) : a i = 0 := by
    simp only [smul_smul] at he
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp (h y hy) _ he i)).resolve_left
      (polarity_ne s i)
  simp [hz] at ha

lemma signed_mem (h : ∀ i, (R i).Nonempty) (s : Fin d → Bool) (i : Fin d) {x : V d} (hx : x ∈ R i) :
    polarity s i • x ∈ mixes s R := by
  choose y hy using h
  refine ⟨fun j => if j = i then 1 else 0,Function.update y i x,?_,?_,?_,?_⟩
  · intro j
    by_cases hj : j = i <;> simp [hj]
  · simp
  · intro j
    by_cases hj : j = i
    · subst j; simpa using hx
    · simpa [Function.update_of_ne hj] using hy j
  · rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro j _ hj; simp [hj]

end PachSelection.OrthantWitness
