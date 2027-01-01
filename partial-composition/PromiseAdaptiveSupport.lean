module

public import PromiseAdaptiveTensor
public import PromiseTotalMinimum
public import JointSupport
public import SmallCorners

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Weighted ProductLaw FractionalPacking ParityReset
open WeightedRounding (tensor)
variable {I : Type} [Fintype I] {w : I → ℕ} {D j : ℕ} {p : Cube I → ℝ}


def slot (w : I → ℕ) (i : I) := Nat.log 2 (w i)

def band (w : I → ℕ) (S : Finset I) (j : ℕ) := S.filter fun i => slot w i = j

/-- A wire participates iff it appears in the actual nonzero Walsh support. -/
def used (p : Cube I → ℝ) := (active p).biUnion id

def bands (w : I → ℕ) (p : Cube I → ℝ) := (used p).image (slot w)

def occupancy (w : I → ℕ) (p : Cube I → ℝ) (j : ℕ) :=
  (active p).sup fun S => (band w S j).card

lemma in_used {S : Finset I} (hS : S ∈ active p) {i : I} (hi : i ∈ S) : i ∈ used p :=
  mem_biUnion.mpr ⟨S,hS,hi⟩

lemma participates (w : I → ℕ) {S : Finset I} (hS : S ∈ active p) :
    ∀ i ∈ S, slot w i ∈ bands w p := fun _ hi => mem_image_of_mem _ (in_used hS hi)

lemma weight_le (hp : Budget w bit D p) {i : I} (hi : i ∈ used p) : w i ≤ D := by
  obtain ⟨S,hS,e⟩ := mem_biUnion.mp hi
  exact (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (show i ∈ S from e)).trans
    (JointProfile.support_cost hp hS)

lemma fit (hp : Budget w bit D p) (hj : j ∈ bands w p) : j ≤ Nat.log 2 D := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact Nat.log_mono_right (weight_le hp hi)

lemma occupied_cost (hw : ∀ i, 0 < w i) (hp : Budget w bit D p) (j : ℕ) :
    2^j * occupancy w p j ≤ D := by
  by_cases h : (active p).Nonempty
  · obtain ⟨S,hS,e⟩ := exists_mem_eq_sup (active p) h (fun T => (band w T j).card)
    rw [occupancy,e,Nat.mul_comm,← smul_eq_mul,← sum_const]
    apply le_trans _ (JointProfile.support_cost hp hS)
    apply le_trans _ (sum_le_sum_of_subset (f:=w) (filter_subset (fun i => slot w i = j) S))
    apply sum_le_sum
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact Nat.pow_log_le_self _ (hw i).ne'
  simp [occupancy,not_nonempty_iff_eq_empty.mp h]

lemma tensor_eq (w : I → ℕ) (p : Cube I → ℝ) (y : ℕ → I → ℝ) :
    tensor (bands w p) (active p) (walshCoeff p) (raw (band w) y) =
      Interpolate.value p (fun i => y (slot w i) i) := by
  have e (x : Cube I) : p x = ∑ S ∈ active p, walshCoeff p S*Interpolate.χ S x := by
    refine (walsh_expansion p x).trans ?_
    symm
    exact sum_subset (filter_subset _ _) fun S _ no => by
      have z : walshCoeff p S = 0 := by simpa [active] using no
      rw [z,zero_mul]
  unfold Interpolate.value
  simp only [e,mul_sum]
  rw [sum_comm]
  unfold tensor
  apply sum_congr rfl
  intro S hS
  let r := fun i => y (slot w i) i
  have block : (∏ j ∈ bands w p, raw (band w) y S j) = ∏ i ∈ S, r i := by
    apply Eq.trans _ (prod_fiberwise_of_maps_to (participates w hS) r)
    apply prod_congr rfl
    intro j _
    unfold raw band
    apply prod_congr rfl
    intro i hi
    exact congrArg (fun l => y l i) (mem_filter.mp hi).2.symm
  rw [block,← Interpolate.char_value]
  unfold Interpolate.value
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  ring

lemma unit_tensor (w : I → ℕ) (cap : ∀ z, |p z| ≤ 1) :
    Bounded (bands w p) (active p) (walshCoeff p) (band w) := by
  intro y hy
  rw [tensor_eq]
  exact Interpolate.bounded (fun _ => hy _ _) cap

end PartialComposition.Adaptive
