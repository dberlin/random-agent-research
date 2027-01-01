module

public import PromisePriceProjection

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw
open scoped Classical
variable {I : Type} {K R : Finset (Finset I)}

/-- A subgroup of the Boolean character group under symmetric difference. -/
structure Closed (K : Finset (Finset I)) : Prop where
  zero : ∅ ∈ K
  add : ∀ {S T}, S ∈ K → T ∈ K → symmDiff S T ∈ K

/-- A partial transversal. Only the cosets actually projected onto are counted. -/
def Separate (K R : Finset (Finset I)) : Prop :=
  ∀ S ∈ R, ∀ T ∈ R, symmDiff S T ∈ K → S = T

lemma cancel (S T : Finset I) : symmDiff S (symmDiff S T) = T := by
  rw [← symmDiff_assoc,symmDiff_self]
  simp

lemma move (S Z T : Finset I) : symmDiff S Z = T ↔ Z = symmDiff S T := by
  constructor
  · rintro rfl; exact (cancel S Z).symm
  · rintro rfl; exact cancel S T

lemma Separate.unique (h : Separate K R) (c : Closed K) {A B T : Finset I}
    (a : A ∈ R) (b : B ∈ R) (x : symmDiff A T ∈ K) (y : symmDiff B T ∈ K) : A = B := by
  apply h A a B b
  have e := c.add x y
  rw [symmDiff_assoc,symmDiff_comm B T,cancel] at e
  exact e

def kernel (K : Finset (Finset I)) (x y : Cube I) := ∑ Z ∈ K, walsh Z x * walsh Z y

lemma kernel_positive (c : Closed K) (x y : Cube I) : 0 ≤ kernel K x y := by
  let a (Z : Finset I) := walsh Z x * walsh Z y
  have translate (T) (ht : T ∈ K) : kernel K x y * a T = kernel K x y := by
    let shift (Z : ↥K) : ↥K := ⟨symmDiff Z.val T,c.add Z.property ht⟩
    have inv : Function.Involutive shift := by
      intro Z
      apply Subtype.ext
      change symmDiff (symmDiff Z.val T) T = Z.val
      rw [symmDiff_assoc,symmDiff_self]
      simp
    have e (Z : ↥K) : a (shift Z).val = a Z.val * a T := by
      change walsh (symmDiff Z.val T) x * walsh (symmDiff Z.val T) y = _
      rw [← walsh_mul,← walsh_mul]
      unfold a
      ring
    have h := Equiv.sum_comp inv.toPerm (fun Z : ↥K => a Z.val)
    change (∑ Z : ↥K, a (shift Z).val) = ∑ Z : ↥K, a Z.val at h
    simp_rw [e] at h
    rw [← sum_mul] at h
    change (∑ Z ∈ K, a Z) * a T = ∑ Z ∈ K, a Z
    rw [← sum_attach]
    exact h
  have idn : kernel K x y * kernel K x y = (K.card:ℝ) * kernel K x y := by
    calc
      _ = ∑ T ∈ K, kernel K x y * a T := mul_sum K a (kernel K x y)
      _ = ∑ _T ∈ K, kernel K x y := sum_congr rfl translate
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  by_cases zero : kernel K x y = 0
  · exact zero.ge
  rw [mul_comm (K.card:ℝ)] at idn
  rw [mul_left_cancel₀ zero idn]
  positivity

variable [Fintype I]

lemma kernel_test (K : Finset (Finset I)) (x : Cube I) (T : Finset I) :
    unifAvg (fun y => kernel K x y * walsh T y) = if T ∈ K then walsh T x else 0 := by
  simp only [kernel,sum_mul,unifAvg_sum,mul_assoc,unifAvg_mul_left,walsh_orthog]
  simp

lemma kernel_mass (c : Closed K) (x : Cube I) : unifAvg (kernel K x) = 1 := by
  simpa [c.zero,walsh] using kernel_test K x ∅

lemma kernel_energy (c : Closed K) (sep : Separate K R) (x : Cube I) :
    unifAvg (fun y => kernel K x y * (kernel R x y)^2) = R.card := by
  have pair (S T : Finset I) (y : Cube I) :
      kernel K x y * ((walsh S x*walsh S y)*(walsh T x*walsh T y)) =
        walsh S x * walsh T x * (kernel K x y * walsh (symmDiff S T) y) := by
    rw [← walsh_mul]; ring
  have square (y : Cube I) : kernel K x y * (kernel R x y)^2 =
      ∑ S ∈ R, ∑ T ∈ R, (walsh S x*walsh T x)*(kernel K x y*walsh (symmDiff S T) y) := by
    rw [sq,show kernel R x y = ∑ S ∈ R, walsh S x*walsh S y from rfl,sum_mul,mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun T _ => pair S T y
  simp_rw [square]
  simp only [unifAvg_sum,unifAvg_mul_left,kernel_test]
  calc
    _ = ∑ _S ∈ R, (1:ℝ) := by
      apply sum_congr rfl
      intro S hS
      rw [sum_eq_single_of_mem S hS]
      · rw [symmDiff_self,ite_eq_left (show (⊥ : Finset I) ∈ K from c.zero),← sq,walsh_sq]
        simp [walsh]
      intro T hT ne
      rw [ite_eq_right (fun h => ne (sep S hS T hT h).symm),mul_zero]
    _ = _ := by simp

end PartialComposition.PriceQuotient
