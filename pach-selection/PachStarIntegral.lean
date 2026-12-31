module

public import PachStarFactor
public import PachModerate

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Finset Real
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι} {i j k l : ι}

/-- The derivative of the isolated arcsine summand in the star primitive. -/
lemma arm_derivative {b t : ℝ} (hb : b^2 < 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun x => arcsin (x*b)) (b / √(1-(t*b)^2)) t := by
  have hx : (t*b)^2 < 1 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg b) (by nlinarith [ht.1, ht.2])).trans_lt hb
  have h := (hasDerivAt_arcsin (x := t*b) (by intro h; rw [h] at hx; norm_num at hx)
    (by intro h; rw [h] at hx; norm_num at hx)).comp t ((hasDerivAt_id' t).mul_const b)
  rw [one_mul, div_mul_eq_mul_div, one_mul] at h
  exact h

theorem star_integral (hP : Plackett ι) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hl : l ∉ ({i,j,k} : Finset ι)) (hI : I = {i,j,k,l})
    {m b c d : ℝ} (hm : m ≤ 0.275) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (hs : b+c+d = 0) : -0.2*m^3 ≤ dropAt I (adverse i j k l 0 0 b c d) := by
  let B := adverse i j k l 0 0 b c d
  have hB : Positive I B := by
    rw [hI]
    exact adverse_positive hij hki hkj hl hm (by linarith) le_rfl le_rfl hb hc hd hs
  have hdiag (p : ι) : B p p = 1 := by simp [B,adverse]
  have hdiag' : ∀ p ∈ I, 0 < B p p := by simp [hdiag]
  have hsym (p q : ι) : B p q = B q p := adverse_symm _ _ _ _ _ _ _ _ _ p q
  have hdsym (p q : ι) : diag B p q = diag B q p := by
    by_cases h : p = q
    · subst q; rfl
    · simp [diag,h,Ne.symm h]
  have hm₀ : 0 ≤ m := by linarith
  have hsq : b^2 + c^2 + d^2 < 1 := by
    linarith only [star_sq hb hc hd hs, pow_le_pow_left₀ hm₀ hm 2]
  let f (t : ℝ) := arcsin (t*b) + arcsin (t*c) + arcsin (t*d) - 2/π*(t^3*starCharge (b*c*d))
  suffices he : f 1 - f 0 ≤ dropAt I B - dropAt I (diag B) by
    have he₀ : dropAt I (diag B) = 0 := by rw [dropAt,ratio_diag I B hdiag',sub_self,mul_zero]
    simp only [f,one_mul,one_pow,zero_mul,arcsin_zero,zero_pow (by decide : 3 ≠ 0),mul_zero,
      add_zero,sub_zero,he₀] at he
    exact (star_endpoint hb hc hd hs hm).trans he
  apply dropAt_compare hP (positive_diagonal hdiag') hB (by simp [diag])
  intro t ht
  have hdv := (((arm_derivative (b := b) (by nlinarith) ht).add
    (arm_derivative (b := c) (by nlinarith) ht)).add (arm_derivative (b := d) (by nlinarith) ht)).sub
      ((((hasDerivAt_id' t).pow 3).mul_const (starCharge (b*c*d))).const_mul (2/π))
  refine ⟨_,hdv,?_⟩
  let C := segment (diag B) B t
  have hC : Positive I C := positive_segment_closed (positive_diagonal hdiag') hB ht
  have hCsym (p q : ι) : C p q = C q p := by rw [show C = segment (diag B) B t from rfl,
    segment,segment,hdsym p q,hsym p q]
  have hCdiag (p : ι) : C p p = 1 := by simp [C,segment,diag,hdiag]
  obtain ⟨hl₁,hl₂,hl₃⟩ := (show l ≠ i ∧ l ≠ j ∧ l ≠ k by
    simpa only [mem_insert, mem_singleton, not_or] using hl)
  have hi : i ∈ I := by simp [hI]
  have hj : j ∈ I := by simp [hI]
  have hk : k ∈ I := by simp [hI]
  have hl' : l ∈ I := by simp [hI]
  have hcard : I.card = 4 := by simp [hI,hij,hki.symm,hkj.symm,hl₁.symm,hl₂.symm,hl₃.symm]
  have entries : B i j = -0 ∧ B i k = -0 ∧ B j k = 0 ∧ B i l = -b ∧ B j l = -c ∧ B k l = -d :=
    adverse_entries hij hki hkj hl 0 0 b c d
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := entries
  have hoff (p q : ι) (hpq : p ≠ q) : C p q = t * B p q := by simp [C, segment, diag, hpq]
  have c₁ : C i j = 0 := by rw [hoff i j hij,e₁,neg_zero,mul_zero]
  have c₂ : C i k = 0 := by rw [hoff i k hki.symm,e₂,neg_zero,mul_zero]
  have c₃ : C j k = 0 := by rw [hoff j k hkj.symm,e₃,mul_zero]
  have c₄ : C i l = -(t*b) := by rw [hoff i l hl₁.symm,e₄,mul_neg]
  have c₅ : C j l = -(t*c) := by rw [hoff j l hl₂.symm,e₅,mul_neg]
  have c₆ : C k l = -(t*d) := by rw [hoff k l hl₃.symm,e₆,mul_neg]
  have hb' := star_factor_lower hP hC hi hl' hj hk hcard hl₁.symm hij hki.symm hl₂ hl₃ hkj.symm
    hm hb hc hd hs ht hCdiag c₄ ((hCsym j i).trans c₁) c₅ ((hCsym k i).trans c₂) c₆ c₃
  have hc' := star_factor_lower hP hC hj hl' hi hk hcard hl₂.symm hij.symm hkj.symm hl₁ hl₃ hki.symm
    hm hc hb hd (by linarith) ht hCdiag c₅ c₁ c₄ ((hCsym k j).trans c₃) c₆ c₂
  have hd' := star_factor_lower hP hC hk hl' hi hj hcard hl₃.symm hki hkj hl₁ hl₂ hij
    hm hd hb hc (by linarith) ht hCdiag c₆ c₂ c₄ c₃ c₅ c₁
  rw [show c*b*d = b*c*d by ring] at hc'
  rw [show d*b*c = b*c*d by ring] at hd'
  rw [edgeSum_four hij hki hkj hl hI hdsym hsym hCsym (by simp [diag])]
  have hzero (p q : ι) (hpq : p ≠ q) : diag B p q = 0 := ite_eq_right hpq
  rw [hzero i j hij,hzero i k hki.symm,hzero j k hkj.symm,hzero i l hl₁.symm,
    hzero j l hl₂.symm,hzero k l hl₃.symm,e₁,e₂,e₃,e₄,e₅,e₆]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  linarith only [hb',hc',hd']

end PachSelection.Orthant
