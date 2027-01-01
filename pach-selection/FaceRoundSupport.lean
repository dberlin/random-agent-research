module

public import FaceRoundMaximum
public import FaceRoundEstimate

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {m : ℕ} {X : ι → ι → ℝ}

def restrictTo (R : Finset ι) (p : ι → ℝ) (i : ↥R) := p i.val

def blockOf (X : ι → ι → ℝ) (R : Finset ι) (i j : ↥R) := X i.val j.val

variable [DecidableEq ι]

def liftTo (R : Finset ι) : (↥R → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := if h : i ∈ R then v ⟨i,h⟩ else 0
  map_add' x y := by funext i; by_cases h : i ∈ R <;> simp [h]
  map_smul' t x := by funext i; by_cases h : i ∈ R <;> simp [h]

omit [Fintype ι] in
lemma lift_in (R : Finset ι) (v : ↥R → ℝ) (i : ι) (hi : i ∈ R) : liftTo R v i = v ⟨i,hi⟩ := by
  simp [liftTo,hi]

omit [Fintype ι] in
lemma lift_out (R : Finset ι) (v : ↥R → ℝ) (i : ι) (hi : i ∉ R) : liftTo R v i = 0 := by
  simp [liftTo,hi]

omit [DecidableEq ι] in
lemma sum_supported (R : Finset ι) (f : ι → ℝ) (hf : ∀ i ∉ R, f i = 0) :
    (∑ i, f i) = ∑ i : ↥R, f i.val := by
  rw [← sum_subset (subset_univ R) (fun i _ hi => hf i hi),← sum_attach]
  rfl

lemma lift_sum (R : Finset ι) (v : ↥R → ℝ) : (∑ i, liftTo R v i) = ∑ i, v i := by
  rw [sum_supported R _ (lift_out R v)]
  exact sum_congr rfl fun i _ => lift_in R v _ i.property

lemma lift_form (X : ι → ι → ℝ) (R : Finset ι) (v w : ↥R → ℝ) :
    bilinear X (liftTo R v) (liftTo R w) = bilinear (blockOf X R) v w := by
  unfold bilinear
  rw [sum_supported R _ (fun i hi => by simp [lift_out R v i hi])]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_supported R _ (fun j hj => by simp [lift_out R w j hj])]
  exact sum_congr rfl fun j _ => by rw [lift_in R v _ i.property,lift_in R w _ j.property]; rfl

omit [DecidableEq ι] in
lemma NegativeOn.restrict {R : Finset ι} (h : NegativeOn X R) : NegativeOn (blockOf X R) univ := by
  classical
  intro v _ hv
  rw [← lift_form]
  exact h _ (lift_out R v) ((lift_sum R v).trans hv)

omit [DecidableEq ι] in
lemma NegativeOn.nonneg {R : Finset ι} (h : NegativeOn X R)
    (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0) {i j : ι} (hi : i ∈ R) (hj : j ∈ R) : 0 ≤ X i j := by
  classical
  have he := h (oneAt i-oneAt j) (fun k hk => by
    have h₁ : k ≠ i := by rintro rfl; contradiction
    have h₂ : k ≠ j := by rintro rfl; contradiction
    simp [oneAt,h₁,h₂]) (by simp [Pi.sub_apply,sum_sub_distrib,oneAt])
  rw [bilinear_sub,bilinear_symm hs (oneAt i),bilinear_symm hs (oneAt j),bilinear_sub,bilinear_sub,
    one_pair,one_pair,one_pair,one_pair,hd,hd,hs j i] at he
  linarith only [he]

omit [DecidableEq ι] in
lemma Feasible.mass_split (h : Feasible m p) :
    ((chosen p).card:ℝ)+(∑ i : ↥(fractional p), p i.val) = m := by
  classical
  have he : (∑ i, if p i = 1 then (1:ℝ) else 0) = (chosen p).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  change ((chosen p).card:ℝ)+(∑ i, restrictTo (fractional p) p i) = m
  rw [← he,← lift_sum,← sum_add_distrib,← h.2]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ fractional p
  · rw [ite_eq_right (mem_fractional.mp hi).2.ne,lift_in _ _ _ hi,zero_add]; rfl
  rw [lift_out _ _ _ hi,add_zero]
  rcases h.boundary hi with e|e <;> simp [e]

omit [DecidableEq ι] in
lemma Feasible.fractional_mass (h : Feasible m p) (hn : (fractional p).Nonempty) :
    ∃ r : ℕ, 0 < r ∧ r ≤ m ∧ Feasible r (restrictTo (fractional p) p) := by
  let r := m-(chosen p).card
  have : Nonempty ↥(fractional p) := by obtain ⟨i,hi⟩ := hn; exact ⟨⟨i,hi⟩⟩
  have hp : 0 < ∑ i : ↥(fractional p), p i.val := sum_pos
    (fun i _ => (mem_fractional.mp i.property).1) univ_nonempty
  have hh := h.mass_split
  have ht : ((chosen p).card:ℝ) < m := by linarith only [hp,hh]
  have he : (chosen p).card < m := by exact_mod_cast ht
  refine ⟨r,Nat.sub_pos_of_lt he,Nat.sub_le _ _,fun i => h.1 _,?_⟩
  unfold r
  rw [Nat.cast_sub he.le]
  unfold restrictTo; linarith only [hh]

end PachSelection.GramLift.Rounding
