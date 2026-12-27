import Mathlib
import MinimalSimple

/-!
# Label classes from finitely many explicit checks

Let `π : S →* G` be a surjective homomorphism onto a simple group and `rep : Fin k → S` a finite
family of elements of `S`.  The union `Cls π rep` of the images of the conjugacy classes of the
`rep i` is a label class of `G` (`HasLabelClass G`) as soon as each `rep i` carries a certificate
`Cert E rep (rep i)`: finitely many identities between explicit elements of `S`, where `E` is a
relation on `S` that implies equality after `π` (equality, or equality up to the sign in `SL₂`).
No classification of conjugacy classes is used.

The second half specializes to `S = SL(n, K)`, `G = PSL(n, F)` for a ring isomorphism `K ≃+* F`,
so that the computation can be done over a concrete computable ring `K`.
-/

namespace DepthThree
namespace SmallGroups

open Function

section Abstract

variable {S : Type} [Group S]

/-- `a` is, up to `E`, an explicit conjugate of a representative. -/
def InC (E : S → S → Prop) {k : ℕ} (rep : Fin k → S) (a : S) : Prop :=
  ∃ (i : Fin k) (g gi : S), g * gi = 1 ∧ E a (g * rep i * gi)

/-- `v` is, up to `E`, an explicit commutator. -/
def IsComm (E : S → S → Prop) (v : S) : Prop :=
  ∃ a ai b bi : S, a * ai = 1 ∧ b * bi = 1 ∧ E (a * b * ai * bi) v

/-- `v` is, up to `E`, a product of two explicit conjugates of representatives. -/
def IsTwo (E : S → S → Prop) {k : ℕ} (rep : Fin k → S) (v : S) : Prop :=
  ∃ c d : S, InC E rep c ∧ InC E rep d ∧ E (c * d) v

/-- The certificate for one representative `r`: the three properties of a label class that are
not automatic, witnessed by explicit elements. -/
structure Cert (E : S → S → Prop) {k : ℕ} (rep : Fin k → S) (r : S) : Prop where
  /-- the inverse of `r` is conjugate to a representative -/
  inv : ∃ ri : S, r * ri = 1 ∧ InC E rep ri
  /-- `r = [b a b⁻¹, a]` with `a`, `b` conjugate to representatives -/
  comm : ∃ a ai b bi e ei : S, a * ai = 1 ∧ b * bi = 1 ∧ b * a * bi = e ∧ b * ai * bi = ei ∧
    InC E rep a ∧ InC E rep b ∧ E (e * a * ei * ai) r
  /-- `r = v w` with `v`, `w` of square one, each a commutator and a product of two conjugates of
  representatives -/
  split : ∃ v w : S, E r (v * w) ∧ E (v * v) 1 ∧ E (w * w) 1 ∧ IsComm E v ∧ IsComm E w ∧
    IsTwo E rep v ∧ IsTwo E rep w

variable {G : Type} [Group G]

/-- The union of the images of the conjugacy classes of the representatives. -/
def Cls (π : S →* G) {k : ℕ} (rep : Fin k → S) : Set G :=
  {x | ∃ (i : Fin k) (g : S), x = π (g * rep i * g⁻¹)}

variable {E : S → S → Prop} {k : ℕ} {rep : Fin k → S} {π : S →* G}

theorem mem_cls_of_inC (hE : ∀ x y, E x y → π x = π y) {a : S} (h : InC E rep a) :
    π a ∈ Cls π rep := by
  obtain ⟨i, g, gi, hg, he⟩ := h
  obtain rfl : gi = g⁻¹ := eq_inv_of_mul_eq_one_right hg
  exact ⟨i, g, hE _ _ he⟩

theorem cls_conj (hπ : Surjective π) : ∀ u ∈ Cls π rep, ∀ h : G, h * u * h⁻¹ ∈ Cls π rep := by
  rintro _ ⟨i, g, rfl⟩ h
  obtain ⟨s, rfl⟩ := hπ h
  exact ⟨i, s * g, by simp [mul_assoc]⟩

theorem comm_of_isComm (hE : ∀ x y, E x y → π x = π y) {v : S} (h : IsComm E v) (t : G) :
    ∃ a b : G, a * b * a⁻¹ * b⁻¹ = t * π v * t⁻¹ := by
  obtain ⟨a, ai, b, bi, ha, hb, he⟩ := h
  obtain rfl : ai = a⁻¹ := eq_inv_of_mul_eq_one_right ha
  obtain rfl : bi = b⁻¹ := eq_inv_of_mul_eq_one_right hb
  refine ⟨t * π a * t⁻¹, t * π b * t⁻¹, ?_⟩
  rw [← hE _ _ he]
  simp only [map_mul, map_inv]
  group

theorem two_of_isTwo (hπ : Surjective π) (hE : ∀ x y, E x y → π x = π y) {v : S}
    (h : IsTwo E rep v) (t : G) :
    ∃ c d : G, c ∈ Cls π rep ∧ d ∈ Cls π rep ∧ c * d = t * π v * t⁻¹ := by
  obtain ⟨c, d, hc, hd, he⟩ := h
  refine ⟨t * π c * t⁻¹, t * π d * t⁻¹, cls_conj hπ _ (mem_cls_of_inC hE hc) t,
    cls_conj hπ _ (mem_cls_of_inC hE hd) t, ?_⟩
  rw [← hE _ _ he]
  simp only [map_mul]
  group

/-- The form of the two splitting properties obtained from a certificate. -/
theorem split_of_cert (hπ : Surjective π) (hE : ∀ x y, E x y → π x = π y)
    (hc : ∀ i, Cert E rep (rep i)) : ∀ u ∈ Cls π rep, ∃ v w : G, u = v * w ∧ v * v = 1 ∧
      w * w = 1 ∧ (∃ a b : G, a * b * a⁻¹ * b⁻¹ = v) ∧ (∃ a b : G, a * b * a⁻¹ * b⁻¹ = w) ∧
      (∃ c d : G, c ∈ Cls π rep ∧ d ∈ Cls π rep ∧ c * d = v) ∧
      (∃ c d : G, c ∈ Cls π rep ∧ d ∈ Cls π rep ∧ c * d = w) := by
  rintro _ ⟨i, g, rfl⟩
  obtain ⟨v, w, hr, hv, hw, hcv, hcw, htv, htw⟩ := (hc i).split
  have hr' := hE _ _ hr
  have hv' := hE _ _ hv
  have hw' := hE _ _ hw
  simp only [map_mul, map_one] at hr' hv' hw'
  refine ⟨π g * π v * (π g)⁻¹, π g * π w * (π g)⁻¹, ?_, ?_, ?_, comm_of_isComm hE hcv _,
    comm_of_isComm hE hcw _, two_of_isTwo hπ hE htv _, two_of_isTwo hπ hE htw _⟩
  · simp only [map_mul, map_inv, hr']
    group
  · calc π g * π v * (π g)⁻¹ * (π g * π v * (π g)⁻¹) = π g * (π v * π v) * (π g)⁻¹ := by group
      _ = 1 := by rw [hv']; group
  · calc π g * π w * (π g)⁻¹ * (π g * π w * (π g)⁻¹) = π g * (π w * π w) * (π g)⁻¹ := by group
      _ = 1 := by rw [hw']; group

/-- **Label class from certificates.** -/
theorem hasLabelClass_of_cert [IsSimpleGroup G] (π : S →* G) (hπ : Surjective π)
    (E : S → S → Prop) (hE : ∀ x y, E x y → π x = π y) {k : ℕ} (rep : Fin k → S)
    (hc : ∀ i, Cert E rep (rep i)) (hne : ∃ i, π (rep i) ≠ 1) : HasLabelClass G := by
  have hconj := cls_conj (rep := rep) hπ
  have hsplit := split_of_cert hπ hE hc
  refine ⟨Cls π rep, ⟨?_, hconj, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, g, rfl⟩
    obtain ⟨ri, h1, h2⟩ := (hc i).inv
    obtain rfl : ri = (rep i)⁻¹ := eq_inv_of_mul_eq_one_right h1
    have h3 := hconj _ (mem_cls_of_inC hE h2) (π g)
    have h4 : (π (g * rep i * g⁻¹))⁻¹ = π g * π (rep i)⁻¹ * (π g)⁻¹ := by
      simp only [map_mul, map_inv]
      group
    rw [h4]
    exact h3
  · rintro _ ⟨i, g, rfl⟩
    obtain ⟨a, ai, b, bi, e, ei, ha, hb, he, hei, hA, hB, hr⟩ := (hc i).comm
    obtain rfl : ai = a⁻¹ := eq_inv_of_mul_eq_one_right ha
    obtain rfl : bi = b⁻¹ := eq_inv_of_mul_eq_one_right hb
    subst he hei
    refine ⟨π g * π a * (π g)⁻¹, hconj _ (mem_cls_of_inC hE hA) _, π g * π b * (π g)⁻¹,
      hconj _ (mem_cls_of_inC hE hB) _, ?_⟩
    have h := hE _ _ hr
    simp only [map_mul, map_inv] at h ⊢
    rw [← h]
    group
  · intro u hu
    obtain ⟨v, w, h1, h2, h3, ⟨av, bv, h4⟩, ⟨aw, bw, h5⟩, -, -⟩ := hsplit u hu
    exact ⟨v, w, av, bv, aw, bw, h1, h2, h3, h4, h5⟩
  · have hn : (Subgroup.closure (Cls π rep)).Normal := by
      have h : Subgroup.closure (Cls π rep) = Subgroup.normalClosure (Cls π rep) := by
        apply le_antisymm Subgroup.closure_le_normalClosure
        refine Subgroup.closure_mono (fun x hx => ?_)
        obtain ⟨b, hb, hbx⟩ := Group.mem_conjugatesOfSet_iff.1 hx
        obtain ⟨c, rfl⟩ := isConj_iff.1 hbx
        exact hconj b hb c
      rw [h]
      exact Subgroup.normalClosure_normal
    rcases hn.eq_bot_or_eq_top with h | h
    · exfalso
      obtain ⟨i, hi⟩ := hne
      have hm : π (rep i) ∈ Subgroup.closure (Cls π rep) :=
        Subgroup.subset_closure ⟨i, 1, by simp⟩
      rw [h, Subgroup.mem_bot] at hm
      exact hi hm
    · exact h
  · intro u hu
    obtain ⟨v, w, h1, h2, h3, -, -, ⟨c₁, c₂, h4, h5, h6⟩, ⟨c₃, c₄, h7, h8, h9⟩⟩ := hsplit u hu
    exact ⟨v, w, c₁, c₂, c₃, c₄, h1, h2, h3, h4, h5, h7, h8, h6, h9⟩

end Abstract

/-! ### Special linear groups -/

section SL

open Matrix

variable {n : Type} [DecidableEq n] [Fintype n] {K F : Type} [CommRing K] [CommRing F]

/-- `SL(n, K) → PSL(n, F)` for a ring isomorphism `K ≃+* F`. -/
noncomputable def proj (e : K ≃+* F) :
    SpecialLinearGroup n K →* ProjectiveSpecialLinearGroup n F :=
  (QuotientGroup.mk' _).comp (SpecialLinearGroup.mapEquiv n e).toMonoidHom

theorem proj_surjective (e : K ≃+* F) : Surjective (proj (n := n) e) :=
  (QuotientGroup.mk'_surjective _).comp (SpecialLinearGroup.mapEquiv n e).surjective

theorem proj_eq_one_iff (e : K ≃+* F) (x : SpecialLinearGroup n K) :
    proj e x = 1 ↔ x ∈ Subgroup.center (SpecialLinearGroup n K) := by
  have h1 : proj e x = 1 ↔
      SpecialLinearGroup.mapEquiv n e x ∈ Subgroup.center (SpecialLinearGroup n F) :=
    QuotientGroup.eq_one_iff _
  rw [h1, Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro h y
    apply (SpecialLinearGroup.mapEquiv n e).injective
    simpa using h (SpecialLinearGroup.mapEquiv n e y)
  · intro h y
    obtain ⟨z, rfl⟩ := (SpecialLinearGroup.mapEquiv n e).surjective y
    rw [← map_mul, ← map_mul, h z]

theorem proj_ne_one (e : K ≃+* F) {x y : SpecialLinearGroup n K} (h : x * y ≠ y * x) :
    proj e x ≠ 1 := by
  rw [Ne, proj_eq_one_iff, Subgroup.mem_center_iff]
  exact fun hx => h (hx y).symm

/-- Equality, as a relation with a `Decidable` instance. -/
def E1 {S : Type} (x y : S) : Prop := x = y

instance {S : Type} [DecidableEq S] : DecidableRel (E1 (S := S)) :=
  fun x y => inferInstanceAs (Decidable (x = y))

/-- **Label class of `PSL(n, F)`** from certificates over a ring `K ≃+* F`, with exact
identities. -/
theorem hasLabelClass_sl (e : K ≃+* F) [IsSimpleGroup (ProjectiveSpecialLinearGroup n F)]
    {k : ℕ} (rep : Fin k → SpecialLinearGroup n K) (hc : ∀ i, Cert E1 rep (rep i))
    (hne : ∃ (i : Fin k) (x : SpecialLinearGroup n K), rep i * x ≠ x * rep i) :
    HasLabelClass (ProjectiveSpecialLinearGroup n F) := by
  obtain ⟨i, x, hx⟩ := hne
  exact hasLabelClass_of_cert (proj e) (proj_surjective e) E1 (fun x y h => congrArg _ h) rep hc
    ⟨i, proj_ne_one e hx⟩

/-- The matrix `-1` of `SL₂`. -/
def negI : SpecialLinearGroup (Fin 2) K := ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩

theorem negI_mem_center : (negI : SpecialLinearGroup (Fin 2) K) ∈ Subgroup.center _ := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨-1, by simp, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [negI]

/-- Equality up to sign in `SL₂`. -/
def E2 (x y : SpecialLinearGroup (Fin 2) K) : Prop := x = y ∨ x = negI * y

instance [DecidableEq K] : DecidableRel (E2 (K := K)) :=
  fun x y => inferInstanceAs (Decidable (x = y ∨ x = negI * y))

theorem proj_eq_of_E2 (e : K ≃+* F) (x y : SpecialLinearGroup (Fin 2) K) (h : E2 x y) :
    proj e x = proj e y := by
  rcases h with rfl | rfl
  · rfl
  · rw [map_mul, (proj_eq_one_iff e negI).2 negI_mem_center, one_mul]

/-- **Label class of `PSL(2, F)`** from certificates over a ring `K ≃+* F`, with identities up to
sign. -/
theorem hasLabelClass_sl2 (e : K ≃+* F) [IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) F)]
    {k : ℕ} (rep : Fin k → SpecialLinearGroup (Fin 2) K) (hc : ∀ i, Cert E2 rep (rep i))
    (hne : ∃ (i : Fin k) (x : SpecialLinearGroup (Fin 2) K), rep i * x ≠ x * rep i) :
    HasLabelClass (ProjectiveSpecialLinearGroup (Fin 2) F) := by
  obtain ⟨i, x, hx⟩ := hne
  exact hasLabelClass_of_cert (proj e) (proj_surjective e) E2 (proj_eq_of_E2 e) rep hc
    ⟨i, proj_ne_one e hx⟩

end SL

/-! ### A computable field with nine elements -/

instance : Fact (¬ IsSquare (2 : ZMod 3)) := ⟨by decide⟩

/-- The field `𝔽₃[i]`, `i² = 2 = -1`, with nine elements; `⟨a, b⟩` is `a + b i`. -/
abbrev K9 : Type := QuadraticAlgebra (ZMod 3) 2 0

instance : Fintype K9 := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (2 : ZMod 3) 0).symm

theorem card_K9 : Fintype.card K9 = 9 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (2 : ZMod 3) 0)]
  simp [ZMod.card]

end SmallGroups
end DepthThree
