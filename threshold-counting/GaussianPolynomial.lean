module

public import GaussianHybrid
public import Monomials

@[expose] public section

namespace ThresholdCounting
open MeasureTheory Finset
noncomputable section

variable {I K : Type} {J : K → Type}

def Monomial.degree (m : Monomial I) := (m.powers.map Prod.snd).sum

def Monomial.realValue (m : Monomial I) (x : I → ℝ) :=
  (m.coeff : ℝ) * (m.powers.map fun p => x p.1 ^ p.2).prod

lemma Monomial.continuous_realValue (m : Monomial I) : Continuous m.realValue := by
  suffices ∀ l : List (I × ℕ), Continuous (fun x : I → ℝ => (l.map fun p => x p.1 ^ p.2).prod) from
    continuous_const.mul (this m.powers)
  intro l
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact ((continuous_apply p.1).pow p.2).mul ih

namespace Independent
open Polynomial
variable [DecidableEq I]

/-- Substitute at one coordinate, retaining repeated powers and constants. -/
def sectionPoly (i : I) (x : I → ℝ) : List (I × ℕ) → Polynomial ℝ
  | [] => 1
  | (j,n) :: l => (if j = i then X ^ n else C (x j ^ n)) * sectionPoly i x l

lemma section_eval (i : I) (x : I → ℝ) (l : List (I × ℕ)) (z : ℝ) :
    (sectionPoly i x l).eval z = (l.map fun p => Function.update x i z p.1 ^ p.2).prod := by
  induction l with
  | nil => simp [sectionPoly]
  | cons p l ih =>
    obtain ⟨j,n⟩ := p
    by_cases h : j = i <;> simp [sectionPoly,h,ih]

lemma section_degree (i : I) (x : I → ℝ) (l : List (I × ℕ)) :
    (sectionPoly i x l).natDegree ≤ (l.map Prod.snd).sum := by
  induction l with
  | nil => simp [sectionPoly]
  | cons p l ih =>
    obtain ⟨j,n⟩ := p
    rw [sectionPoly,List.map_cons,List.sum_cons]
    refine (natDegree_mul_le ..).trans (Nat.add_le_add ?_ ih)
    split <;> simp

variable [∀ k, Fintype (J k)]

def slice (i : I) (x : I → ℝ) (f : ∀ k, J k → Monomial I) (a : K → ℚ) (k : K) :=
  (∑ j, C ((f k j).coeff : ℝ) * sectionPoly i x (f k j).powers) - C (a k : ℝ)

lemma slice_degree (i : I) (x : I → ℝ) (f : ∀ k, J k → Monomial I) (a : K → ℚ)
    {d : ℕ} (hd : ∀ k j, (f k j).degree ≤ d) (k : K) : (slice i x f a k).natDegree ≤ d := by
  rw [slice]
  refine (natDegree_sub_le ..).trans (max_le ?_ (by simp))
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_mul_le ..).trans ?_
  rw [natDegree_C,zero_add]
  exact (section_degree ..).trans (hd _ _)

/-- The event is evaluated on weak comparisons, including equality. -/
def query (f : ∀ k, J k → Monomial I) (a : K → ℚ) (event : (K → Bool) → Bool) (x : I → ℝ) : ℝ :=
  if event (fun k => decide ((a k : ℝ) ≤ ∑ j, (f k j).realValue x)) then 1 else 0

lemma query_slice (i : I) (x : I → ℝ) (f : ∀ k, J k → Monomial I) (a : K → ℚ)
    (event : (K → Bool) → Bool) (z : ℝ) :
    query f a event (Function.update x i z) =
    if event (fun k => decide (0 ≤ (slice i x f a k).eval z)) then 1 else 0 := by
  have e (k : K) : ((a k : ℝ) ≤ ∑ j, (f k j).realValue (Function.update x i z)) ↔
      0 ≤ (slice i x f a k).eval z := by
    simp only [slice,eval_sub,eval_finsetSum,eval_mul,eval_C,section_eval,Monomial.realValue,sub_nonneg]
  simp only [query,funext (fun k => decide_eq_decide.mpr (e k))]

variable [Fintype K] [Fintype I]

omit [DecidableEq I] in
lemma query_measurable (f : ∀ k, J k → Monomial I) (a : K → ℚ) (event : (K → Bool) → Bool) :
    Measurable (query f a event) := by
  classical
  let test (x : I → ℝ) (k : K) := decide ((a k : ℝ) ≤ ∑ j, (f k j).realValue x)
  have m : Measurable test := by
    apply Measurable.of_eval
    intro k
    have h : MeasurableSet {x : I → ℝ | (a k : ℝ) ≤ ∑ j, (f k j).realValue x} :=
      measurableSet_le measurable_const
        (continuous_finsetSum _ fun j _ => (f k j).continuous_realValue).measurable
    have eq : (fun x => test x k) = fun x => if x ∈ {x : I → ℝ | (a k : ℝ) ≤
        ∑ j, (f k j).realValue x} then true else false := by
      funext x
      simp only [test,Set.mem_ofPred_eq]
      split <;> simp_all
    rw [eq]
    exact measurable_const.ite h measurable_const
  exact (measurable_of_countable (fun b => if event b then (1 : ℝ) else 0)).comp m

/-- Independence gives a total error linear in the number of coordinates, not
in the number of sign patterns of the polynomial family. -/
theorem polynomial_product {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 ≤ η) (hw : ∀ r, |μ.real (Set.Ici r) - ν.real (Set.Ici r)| ≤ η)
    (hs : ∀ r, |μ.real (Set.Ioi r) - ν.real (Set.Ioi r)| ≤ η)
    (f : ∀ k, J k → Monomial I) (a : K → ℚ) {d : ℕ} (hd : ∀ k j, (f k j).degree ≤ d)
    (event : (K → Bool) → Bool) :
    |(∫ x, query f a event x ∂Measure.pi (fun _ => μ)) -
      ∫ x, query f a event x ∂Measure.pi (fun _ => ν)| ≤
      Fintype.card I * (2 * (Fintype.card K : ℝ) * d * η) := by
  classical
  refine telescope μ ν _ (query_measurable f a event) (fun x => by unfold query; split <;> simp) ?_
  intro i x
  let A := fun b : K → Prop => if event (fun k => decide (b k)) then (1 : ℝ) else 0
  have e (z : ℝ) : query f a event (Function.update x i z) =
      A (fun k => 0 ≤ (slice i x f a k).eval z) := by
    rw [query_slice]
  simp only [e]
  exact polynomial_boundary hη hw hs (slice i x f a) (slice_degree i x f a hd) A
    (by intro b c; unfold A; split <;> split <;> norm_num)

end Independent
end
end ThresholdCounting
