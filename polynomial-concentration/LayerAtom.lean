module

public import LayerFaces

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin
open scoped BigOperators

variable {I : Type*} [DecidableEq I] [Fintype I] {A B : Finset I} {j r a : ℕ}

def atom (A B : Finset I) (r a : ℕ) (x : Cube I) : ℝ :=
  sym B a x / Real.sqrt (B.card.choose a) * (1 - sym A r x / A.card.choose r)

theorem atom_poly (A B : Finset I) (r a : ℕ) : Poly univ (a+r) (atom A B r a) := by
  apply polyOfCoeff
  intro S hs
  have h₁ : RationalWalsh.Degree a (fun x => sym B a x / Real.sqrt (B.card.choose a)) := by
    simp only [div_eq_inv_mul,← smul_eq_mul]
    exact (asDegree (sym_poly B a)).scale _
  have h₂ : RationalWalsh.Degree r (fun x => (1:ℝ) - sym A r x / A.card.choose r) := by
    simp only [sub_eq_add_neg,div_eq_inv_mul,← smul_eq_mul,← neg_smul]
    exact .add (.const _ _) ((asDegree (sym_poly A r)).scale _)
  exact (h₁.mulVec h₂).vanish hs

theorem atom_prob (A B : Finset I) (hr : r ≤ A.card) (a : ℕ) :
    prob (atom A B r a) 0 (point A) = 1 := by
  have hn : rmsSq (point A) ≠ 0 := by
    intro he
    rw [rmsSq,Fintype.expect_eq_sum_div_card,div_eq_zero_iff] at he
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun x _ => sq_nonneg ‖point A x‖)).mp
      (he.resolve_right (by positivity))
    exact point_ne A (funext fun x => norm_eq_zero.mp (sq_eq_zero_iff.mp (hz x (mem_univ x))))
  apply (div_eq_iff hn).mpr
  rw [one_mul]
  apply expect_congr rfl
  intro x _
  by_cases he : point A x = 0
  · simp [he]
  have hp : (A.card.choose r:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  simp [ball,atom,sym_at_point x he r,div_self hp]

omit [Fintype I] in
private theorem cuts (hd : Disjoint A B) {S T : Finset I} (hs : S ⊆ A) (ht : T ⊆ B) :
    (S ∪ T) ∩ A = S ∧ (S ∪ T) ∩ B = T := by
  constructor
  · ext i; simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right fun hi => disjoint_left.mp hd h.2 (ht hi),fun hi => ⟨.inl hi,hs hi⟩⟩
  ext i; simp only [mem_inter,mem_union]
  exact ⟨fun h => h.1.resolve_left fun hi => disjoint_left.mp hd (hs hi) h.2,fun hi => ⟨.inr hi,ht hi⟩⟩

private theorem coeff_cross (hd : Disjoint A B) (r a : ℕ) (R : Finset I) :
    coeff (fun x => sym A r x * sym B a x) R =
      ∑ S ∈ A.powersetCard r, ∑ T ∈ B.powersetCard a, if R = S ∪ T then 1 else 0 := by
  have he : (fun x => sym A r x * sym B a x) =
      fun x => ∑ S ∈ A.powersetCard r, ∑ T ∈ B.powersetCard a, walsh (S ∪ T) x := by
    funext x
    unfold sym
    rw [sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun S hs => sum_congr rfl fun T ht => ?_
    exact (prod_union (hd.mono (mem_powersetCard.mp hs).1 (mem_powersetCard.mp ht).1)).symm
  rw [he,coeff_sum_scalar]
  refine sum_congr rfl fun S _ => ?_
  rw [coeff_sum_scalar]
  refine sum_congr rfl fun T _ => ?_
  simpa using coeff_term (S ∪ T) R (1:ℝ)

private theorem coeff_atom (hd : Disjoint A B) (r a : ℕ) (R : Finset I) :
    coeff (atom A B r a) R = (Real.sqrt (B.card.choose a))⁻¹ * coeff (sym B a) R +
      (-((Real.sqrt (B.card.choose a))⁻¹ / (A.card.choose r:ℝ))) *
      (∑ S ∈ A.powersetCard r, ∑ T ∈ B.powersetCard a, if R = S ∪ T then 1 else 0) := by
  let c := (Real.sqrt (B.card.choose a))⁻¹
  have he : atom A B r a = fun x => c • sym B a x + (-(c/(A.card.choose r:ℝ))) • (sym A r x * sym B a x) := by
    funext; unfold atom c; simp only [smul_eq_mul]; ring
  have hsc (f : Cube I → ℝ) (u : ℝ) : coeff (fun x => u • f x) R = u * coeff f R :=
    RationalWalsh.coeff_smul f u R
  rw [he,coeff_add,hsc,hsc,coeff_cross hd]

/-- The two kinds of monomials are disjoint and the old/fresh split is unique.
    The test function can select any upper tail and any set of incidences. -/
theorem atom_sum (hd : Disjoint A B) (hr : 0 < r) (a : ℕ) (f : Finset I → ℝ) :
    (∑ R, f R * w (atom A B r a) R) =
      (∑ T ∈ B.powersetCard a, f T) / B.card.choose a +
      (∑ S ∈ A.powersetCard r, ∑ T ∈ B.powersetCard a, f (S ∪ T)) /
        ((B.card.choose a:ℝ) * (A.card.choose r:ℝ)^2) := by
  let X := A.powersetCard r
  let Y := B.powersetCard a
  let Z := (X ×ˢ Y).image fun p => p.1 ∪ p.2
  have inj : Set.InjOn (fun p : Finset I × Finset I => p.1 ∪ p.2) ↑(X ×ˢ Y) := by
    rintro ⟨S,T⟩ h ⟨S',T'⟩ h' he
    obtain ⟨hs,ht⟩ := mem_product.mp h
    obtain ⟨hs',ht'⟩ := mem_product.mp h'
    obtain ⟨h₁,h₂⟩ := cuts hd (mem_powersetCard.mp hs).1 (mem_powersetCard.mp ht).1
    obtain ⟨h₃,h₄⟩ := cuts hd (mem_powersetCard.mp hs').1 (mem_powersetCard.mp ht').1
    change S ∪ T = S' ∪ T' at he
    exact Prod.ext (h₁.symm.trans (by rw [he,h₃])) (h₂.symm.trans (by rw [he,h₄]))
  have dis : Disjoint Y Z := by
    apply disjoint_left.mpr
    intro R hr' hz
    obtain ⟨⟨S,T⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,ht⟩ := mem_product.mp h
    have hc := (mem_powersetCard.mp hr').2
    change (S ∪ T).card = a at hc
    rw [card_union_of_disjoint (hd.mono (mem_powersetCard.mp hs).1 (mem_powersetCard.mp ht).1),
      (mem_powersetCard.mp hs).2,(mem_powersetCard.mp ht).2] at hc
    omega
  have cz (R) : (∑ S ∈ X, ∑ T ∈ Y, if R = S ∪ T then (1:ℝ) else 0) = if R ∈ Z then 1 else 0 := by
    rw [← sum_product']
    change (∑ p ∈ X ×ˢ Y, if R = p.1 ∪ p.2 then (1:ℝ) else 0) = _
    have he : (∑ S ∈ Z, if R = S then (1:ℝ) else 0) = if R ∈ Z then 1 else 0 := by simp
    rw [← he,sum_image inj]
  have ew (R) : w (atom A B r a) R =
      (if R ∈ Y then 1/(B.card.choose a:ℝ) else 0) +
      (if R ∈ Z then 1/((B.card.choose a:ℝ)*(A.card.choose r:ℝ)^2) else 0) := by
    rw [w,coeff_atom hd,coeff_sym,Real.norm_eq_abs,sq_abs,cz]
    change (_ * (if R ∈ Y then (1:ℝ) else 0) + _ )^2 = _
    by_cases hy : R ∈ Y
    · simp [hy,disjoint_left.mp dis hy,inv_pow,Real.sq_sqrt]
    by_cases hz : R ∈ Z <;> simp [hy,hz,mul_pow,inv_pow,Real.sq_sqrt,div_eq_mul_inv,mul_comm]
  simp only [ew,mul_add,mul_ite,mul_zero,← mul_div_assoc,mul_one,sum_add_distrib,
    ← sum_filter,← sum_div]
  rw [show univ.filter (· ∈ Y) = Y by ext; simp,show univ.filter (· ∈ Z) = Z by ext; simp,
    sum_image inj,sum_product]

end Layer
#print axioms Layer.atom_sum
#print axioms Layer.atom_prob
