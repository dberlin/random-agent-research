module

public import PromiseSharpMarkov
public import PromiseGuardMass

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Polynomial PromiseGuard
open scoped Classical
variable {I : Type} [Fintype I] {d : ℕ}

def restrictExp (R : Finset I) (α : I → ℕ) (i : I) := if i ∈ R then α i else 0

def freeze (R : Finset I) (t : I → ℝ) (i : I) := if i ∈ R then 1 else t i

def slice (P : Series I) (R : Finset I) (β : I → ℕ) (t : I → ℝ) :=
  ∑ α ∈ P.support, if restrictExp R α = restrictExp R β then P.coeff α * mon α (freeze R t) else 0

omit [Fintype I] in
lemma same_restriction (R : Finset I) (α β : I → ℕ) :
    restrictExp R α = restrictExp R β ↔ ∀ i ∈ R, α i = β i := by
  constructor
  · intro eq i hi; simpa only [restrictExp,ite_eq_left hi] using congrFun eq i
  intro h
  funext i
  by_cases hi : i ∈ R
  · simp [restrictExp,hi,h i hi]
  simp [restrictExp,hi]

lemma slice_agree (P : Series I) (R : Finset I) (β : I → ℕ) {u v : I → ℝ}
    (h : ∀ i ∉ R, u i = v i) : slice P R β u = slice P R β v := by
  have eq : freeze R u = freeze R v := by
    funext i
    by_cases hi : i ∈ R
    · simp [freeze,hi]
    simp [freeze,hi,h i hi]
  rw [slice,slice,eq]

lemma mono_split (i : I) {R : Finset I} (hi : i ∉ R) (α : I → ℕ) (t : I → ℝ) (x : ℝ) :
    mon α (freeze R (Function.update t i x)) = mon α (freeze (insert i R) t)*x^(α i) := by
  rw [mon,mon,← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _
    (fun j => freeze (insert i R) t j ^ α j) (mem_univ i)]
  rw [show freeze R (Function.update t i x) i = x by simp [freeze,hi],
    show freeze (insert i R) t i = 1 by simp [freeze],one_pow,mul_one]
  congr 1
  apply prod_congr rfl
  intro j hj
  have ne := (mem_erase.mp hj).1
  simp [freeze,ne]

def line (P : Series I) (R : Finset I) (β : I → ℕ) (t : I → ℝ) (i : I) : ℝ[X] :=
  ∑ α ∈ P.support, C (if restrictExp R α = restrictExp R β then
    P.coeff α * mon α (freeze (insert i R) t) else 0)*X^(α i)

lemma line_eval (P : Series I) {R : Finset I} (β : I → ℕ) (t : I → ℝ) {i : I} (hi : i ∉ R) (x) :
    (line P R β t i).eval x = slice P R β (Function.update t i x) := by
  rw [line,eval_finsetSum,slice]
  apply sum_congr rfl
  intro α _
  rw [eval_mul,eval_C,eval_pow,eval_X,mono_split _ hi]
  split <;> simp [mul_assoc]

lemma line_coeff (P : Series I) (R : Finset I) (β : I → ℕ) (t : I → ℝ) (i : I) :
    (line P R β t i).coeff (β i) = slice P (insert i R) β t := by
  rw [line,finsetSum_coeff,slice]
  apply sum_congr rfl
  intro α _
  simp only [coeff_C_mul_X_pow,same_restriction,forall_mem_insert]
  by_cases e : α i = β i
  · simp [e]
  simp [e,Ne.symm e]

lemma slice_bound (P : Series I) (dp : 0 < d) (deg : ∀ α ∈ P.support, ∀ i, α i ≤ d)
    (unit : ∀ t, (∀ i, |t i| ≤ 1) → |P.value t| ≤ 1) (R : Finset I) (β : I → ℕ)
    (t : I → ℝ) (cap : ∀ i, |t i| ≤ 1) :
    |slice P R β t| ≤ (4*(d:ℝ)^2)^(∑ i ∈ R, β i) := by
  induction R using Finset.induction_on generalizing t with
  | empty =>
    have eq : freeze ∅ t = t := by ext i; simp [freeze]
    have all (α : I → ℕ) : restrictExp ∅ α = restrictExp ∅ β :=
      (same_restriction _ _ _).mpr (by simp)
    simpa only [slice,all,ite_true,eq,Series.value,sum_empty,pow_zero] using unit t cap
  | @insert i R hi ih =>
    have a : (line P R β t i).natDegree ≤ d := by
      unfold line
      apply natDegree_sum_le_of_forall_le
      intro α h
      exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (deg α h i))
    have b (x : ℝ) (hx : |x| ≤ 1) : |(line P R β t i).eval x| ≤ (4*(d:ℝ)^2)^(∑ j ∈ R, β j) := by
      rw [line_eval P β t hi]
      apply ih
      intro j
      by_cases e : j = i
      · simpa only [e,Function.update_self] using hx
      simpa only [Function.update_of_ne e] using cap j
    rw [← line_coeff,sum_insert hi,pow_add]
    exact coefficient_bound _ a dp b (by positivity) _

lemma collect (P : Series I) (R : Finset I) (t : I → ℝ) :
    P.value t = ∑ β ∈ P.support.image (restrictExp R), slice P R β t * mon β t := by
  rw [Series.value]
  have idem (α : I → ℕ) : restrictExp R (restrictExp R α) = restrictExp R α := by
    ext i; by_cases h : i ∈ R <;> simp [restrictExp,h]
  simp only [slice,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro α ha
  rw [sum_eq_single_of_mem (restrictExp R α) (mem_image_of_mem _ ha),idem,ite_eq_left rfl,mul_assoc]
  · congr 1
    rw [mon,mon,mon,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : i ∈ R <;> simp [freeze,restrictExp,h]
  intro β hb ne
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  rw [idem,ite_eq_right (Ne.symm ne)]

end PartialComposition.Sharp
