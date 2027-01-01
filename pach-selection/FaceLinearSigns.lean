module

public import FaceLinearLow
public import FaceSignSavings

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant Real
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma sign_insert_average (b : ℝ) {R : Finset ι} {k : ι} (hk : k ∉ R) (v : ι → ℝ) :
    F.signValue b (insert k R) (Function.update v k 1) +
      F.signValue b (insert k R) (Function.update v k (-1)) = 2*F.signValue b R v := by
  have he (a : ℝ) : F.signValue b (insert k R) (Function.update v k a) =
      F.signValue b R v+a*(∑ i ∈ R, F.centeredEdge b k i*v i) := by
    have hu (i : ι) (hi : i ∈ R) : Function.update v k a i = v i :=
      Function.update_of_ne (fun h : i = k => hk (h ▸ hi)) a v
    have hs : F.signValue b R (Function.update v k a) = F.signValue b R v := by
      unfold signValue
      exact congrArg (· / 2) (sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hu i hi,hu j hj])
    rw [F.signValue_insert hk,hs,Function.update_self]
    exact congrArg (fun z => F.signValue b R v+a*z)
      (sum_congr rfl fun j hj => by rw [hu j hj])
  rw [he,he]; ring

lemma subcollection_sign {b B : ℝ} {R I : Finset ι} (hr : R ⊆ I)
    (h : ∀ v : ι → ℝ, (∀ i ∈ I, v i = 1 ∨ v i = -1) → F.signValue b I v ≤ B) :
    ∀ v : ι → ℝ, (∀ i ∈ R, v i = 1 ∨ v i = -1) → F.signValue b R v ≤ B := by
  suffices he : ∀ D : Finset ι, Disjoint R D →
      (∀ v : ι → ℝ, (∀ i ∈ R ∪ D, v i = 1 ∨ v i = -1) → F.signValue b (R ∪ D) v ≤ B) →
        ∀ v : ι → ℝ, (∀ i ∈ R, v i = 1 ∨ v i = -1) → F.signValue b R v ≤ B by
    exact he (I \ R) (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
      (by rw [union_sdiff_of_subset hr]; exact h)
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | @insert k D hk ih =>
    intro hd hD
    have hk' : k ∉ R := fun h' => disjoint_left.mp hd h' (mem_insert_self _ _)
    have hd' := hd.mono_right (subset_insert k D)
    apply ih hd'
    intro v hv
    rw [union_insert] at hD
    have hu (a : ℝ) (ha : a = 1 ∨ a = -1) : F.signValue b (insert k (R ∪ D)) (Function.update v k a) ≤ B := by
      apply hD
      intro i hi
      rcases mem_insert.mp hi with rfl|h'
      · simpa using ha
      have hn : i ≠ k := fun e => (show k ∉ R ∪ D by simp [hk,hk']) (e ▸ h')
      rw [Function.update_of_ne hn]; exact hv i h'
    have hh := F.sign_insert_average b (R := R ∪ D) (k := k) (by simp [hk,hk']) v
    linarith only [hu 1 (Or.inl rfl),hu (-1) (Or.inr rfl),hh]

end PachSelection.FacetWeights
