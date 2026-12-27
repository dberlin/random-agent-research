module

public import LayerFaces

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin
open scoped BigOperators symmDiff

variable {I : Type*} [DecidableEq I] [Fintype I]

def signs (x : Cube I) : ℝ := ∑ i, walsh {i} x

def homogeneous (I : Type*) [Fintype I] (r : ℕ) := sym (univ : Finset I) r

theorem coeff_hom (r : ℕ) (S : Finset I) :
    coeff (homogeneous I r) S = if S.card = r then 1 else 0 := by
  rw [homogeneous,coeff_sym]; simp

theorem coeff_signs (f : Cube I → ℝ) (S : Finset I) :
    coeff (fun x => signs x * f x) S = ∑ i, coeff f (S ∆ {i}) := by
  simp only [signs,sum_mul]
  rw [coeff_sum_scalar]
  exact sum_congr rfl fun i _ => RationalWalsh.translate f {i} S

theorem radial_multiply {f : Cube I → ℝ} {c : ℕ → ℝ} (hf : ∀ S, coeff f S = c S.card)
    (S : Finset I) : coeff (fun x => signs x * f x) S =
      S.card * c (S.card-1) + ((Fintype.card I-S.card:ℕ):ℝ) * c (S.card+1) := by
  rw [coeff_signs,← sum_filter_add_sum_filter_not univ (fun i => i ∈ S)]
  have he : univ.filter (· ∈ S) = S := by ext; simp
  have hn : univ.filter (· ∉ S) = Sᶜ := by ext; simp
  rw [he,hn]
  have ha (i) (hi : i ∈ S) : coeff f (S ∆ {i}) = c (S.card-1) := by
    have h : S ∆ {i} = S.erase i := by ext; simp [mem_symmDiff]; grind
    rw [hf,h,card_erase_of_mem hi]
  have hb (i) (hi : i ∈ Sᶜ) : coeff f (S ∆ {i}) = c (S.card+1) := by
    have hi' := mem_compl.mp hi
    have h : S ∆ {i} = insert i S := by ext; simp [mem_symmDiff]; grind
    rw [hf,h,card_insert_of_notMem hi']
  rw [sum_congr rfl ha,sum_congr rfl hb,sum_const,sum_const,card_compl,nsmul_eq_mul,nsmul_eq_mul]

theorem radial_recurrence (I : Type*) [DecidableEq I] [Fintype I] (r : ℕ) (x : Cube I) :
    signs x * homogeneous I r x = (r+1:ℕ) * homogeneous I (r+1) x +
      (if r = 0 then 0 else ((Fintype.card I-(r-1):ℕ):ℝ) * homogeneous I (r-1) x) := by
  let g (y : Cube I) := signs y * homogeneous I r y
  have he (S) : coeff g S =
      ((r+1:ℕ):ℝ) * coeff (homogeneous I (r+1)) S +
      (if r = 0 then 0 else ((Fintype.card I-(r-1):ℕ):ℝ) * coeff (homogeneous I (r-1)) S) := by
    unfold g
    rw [radial_multiply (c := fun k => if k = r then 1 else 0) (coeff_hom r), coeff_hom, coeff_hom]
    split_ifs <;> simp_all <;> try omega
    grind
  have h (t : ℕ) (c : ℝ) : (∑ S, walsh S x * (c * coeff (homogeneous I t) S)) =
      c * homogeneous I t x := by
    conv_rhs => rw [← expansion (allPoly (homogeneous I t)) x]
    simp only [smul_eq_mul,mul_sum,mul_left_comm c]
  change g x = _
  conv_lhs => rw [← expansion (allPoly g) x]
  simp only [he,smul_eq_mul,mul_add,sum_add_distrib,h]
  split <;> simp only [*,mul_zero,sum_const_zero]

/-- Scalar Parseval polarization. -/
theorem polar (f g : Cube I → ℝ) : (𝔼 x, f x * g x) = ∑ S, coeff f S * coeff g S := by
  have eq (u : Cube I → ℝ) : (∑ S, coeff u S^2) = 𝔼 x, u x^2 := by
    change (∑ S, RationalWalsh.coeff u S^2) = _
    simpa using RationalWalsh.parseval u
  have h := eq (fun x => f x + g x)
  simp only [coeff_add,add_sq,sum_add_distrib,expect_add_distrib,mul_assoc,eq,← mul_sum,← mul_expect] at h
  linarith

theorem orthog (I : Type*) [DecidableEq I] [Fintype I] (r l : ℕ) :
    (𝔼 x, homogeneous I r x * homogeneous I l x) =
      if r = l then ((Fintype.card I).choose r:ℝ) else 0 := by
  rw [polar]
  by_cases he : r = l
  · subst l
    simp only [homogeneous,coeff_sym,← sq,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,
      show univ.filter (· ∈ (univ:Finset I).powersetCard r) = (univ:Finset I).powersetCard r by ext; simp,
      sum_const,card_powersetCard,card_univ,nsmul_eq_mul,mul_one,ite_true]
  rw [ite_eq_right he]
  apply sum_eq_zero
  intro S _
  rw [coeff_hom,coeff_hom]; split_ifs <;> simp_all

end Layer
#print axioms Layer.radial_multiply
#print axioms Layer.orthog
