module

public import PachSplitFacet
public import PachMaxTriangle
public import PachLocalDirection

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex.Split
open Real FacetWeights Orthant Finset
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "κ" => Fin ((n+1)+2)

lemma unchanged {c t : ℝ} (hreg : T.Regular) {i j : Fin (n+1)} (hij : i ≠ j) :
    normal T c t i.succ.succ ⬝ᵥ normal T c t j.succ.succ = -s n := by
  have hi : parent (n := n) i.succ.succ ≠ 0 := i.succ_ne_zero
  have hj : parent (n := n) j.succ.succ ≠ 0 := j.succ_ne_zero
  have hne : parent (n := n) i.succ.succ ≠ parent (n := n) j.succ.succ :=
    fun h => hij (Fin.succ_injective _ h)
  rw [normal_dot,separated hne,factor,factor,ite_eq_right hi,ite_eq_right hj,
    T.normals_of_regular hreg,regular,ite_eq_right hne,zero_mul,zero_add,one_mul,one_mul]

lemma tilted_pair {c t : ℝ} (hu : c^2+t^2 = 1) (h : 2*t^2 = s (n+1))
    {i j : κ} (hij : i ≠ j) (hp : parent i = parent j) :
    normal T c t i ⬝ᵥ normal T c t j = 1-s (n+1) := by
  obtain ⟨hi,hs⟩ := coincident hij hp
  have hj := hp.symm.trans hi
  rw [normal_dot,hs,factor,factor,ite_eq_left hi,ite_eq_left hj,hp,T.unit]
  linarith only [hu,h]

lemma tilted_bound {c t : ℝ} (hreg : T.Regular) (hc : 0 < c) (hu : c^2+t^2 = 1)
    (h : 2*t^2 = s (n+1)) (i j : κ) (hij : i ≠ j) :
    -(normal T c t i ⬝ᵥ normal T c t j) ≤ s n := by
  by_cases he : parent i = parent j
  · rw [tilted_pair T hu h hij he]
    have hs : s (n+1) ≤ 1 := by unfold s; rw [div_le_one (by positivity)]; simp; positivity
    exact (neg_nonpos.mpr (sub_nonneg.mpr hs)).trans (by unfold s; positivity)
  have hc' : c ≤ 1 := by nlinarith [sq_nonneg t]
  have hi := factor_range hc hc' i
  have hj := factor_range hc hc' j
  rw [normal_dot,separated he,zero_mul,zero_add,T.normals_of_regular hreg,regular,ite_eq_right he,
    mul_neg,neg_neg]
  exact mul_le_of_le_one_left (by unfold s; positivity) ((mul_le_of_le_one_left hj.1.le hi.2).trans hj.2)

/-- The Gram discrepancy has one entry exactly `-1`. -/
lemma distance_one {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hu : c^2+t^2 = 1)
    (h : 2*t^2 = s (n+1)) : 1 ≤ (simplex T hc ht hu).weights.distance := by
  let U := simplex T hc ht hu
  have he : (0:κ) ≠ (0:ι).succ := (Fin.succ_ne_zero _).symm
  have h₁ : U.weights.H 0 (0:ι).succ = -1 := by
    rw [← U.weights.gap_eq,U.gram,regular,ite_eq_right he]
    change -s (n+1) - normal T c t 0 ⬝ᵥ normal T c t (0:ι).succ = -1
    rw [tilted_pair T hu h he rfl]; ring
  have h₂ := entry_frobenius U.weights.H 0 (0:ι).succ
  rw [h₁,abs_neg,abs_one] at h₂
  exact h₂

theorem exact_deficit (hn : 2 ≤ n) (hP : Plackett κ) (hreg : T.Regular)
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hu : c^2+t^2 = 1) (h : 2*t^2 = s (n+1)) :
    (simplex T hc ht hu).tripleDeficit (by omega) = 3*(arcsin (s n)-arcsin (s (n+1))) := by
  apply triple_deficit_eq _ hP _ (tilted_bound T hreg hc hu h)
  obtain ⟨I,_,hI⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (n+1))))
    (show 3 ≤ (univ : Finset (Fin (n+1))).card by simp; omega)
  obtain ⟨i,j,k,hij,hik,hjk,_⟩ := card_eq_three.mp hI
  have hne (a b : Fin (n+1)) (hab : a ≠ b) : a.succ.succ ≠ b.succ.succ := fun he =>
    hab (Fin.succ_injective _ (Fin.succ_injective _ he))
  exact ⟨i.succ.succ,j.succ.succ,k.succ.succ,hne i j hij,hne i k hik,hne j k hjk,
    unchanged T hreg hij,unchanged T hreg hik,unchanged T hreg hjk⟩

/-- A fixed, nonzero tilt in each dimension suffices. No singular limit or
continuity across a singular covariance is required. -/
theorem exists_example (hn : 2 ≤ n) (hP : Plackett κ) :
    ∃ U : FacetSimplex (n+1), 1 ≤ U.weights.distance ∧
      U.tripleDeficit (by omega) = 3*(arcsin (s n)-arcsin (s (n+1))) := by
  obtain ⟨S,hS⟩ := regular_exists n
  have hs : 0 < s (n+1) := by unfold s; positivity
  have hs' : s (n+1) ≤ 1 := by unfold s; rw [div_le_one (by positivity)]; simp; positivity
  let t := √(s (n+1)/2)
  let c := √(1-s (n+1)/2)
  have ht : 0 < t := sqrt_pos_of_pos (by positivity)
  have hc : 0 < c := sqrt_pos_of_pos (by linarith)
  have h : 2*t^2 = s (n+1) := by unfold t; rw [sq_sqrt (by positivity)]; ring
  have hu : c^2+t^2 = 1 := by unfold c; rw [sq_sqrt (by linarith)]; linarith only [h]
  exact ⟨simplex S hc ht hu,distance_one S hc ht hu h,exact_deficit S hn hP hS hc ht hu h⟩

end PachSelection.FacetSimplex.Split
