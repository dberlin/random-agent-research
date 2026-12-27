import Mathlib
import PSL2.Basic

/-!
# Proposition 16(b), characteristic two

`PSL(2,F)` has a label class for a finite field `F` of characteristic two with at least four
elements: the set of all nonidentity elements.
-/

namespace DepthThree
namespace PSL2

variable {F : Type} [Field F] [Fintype F]

/-- The nonidentity elements. -/
def Ceven (F : Type) [Field F] : Set (SL2 F) := {x | x ≠ 1}

omit [Fintype F] in
theorem two_eq_zero_of_even (hF : ringChar F = 2) : (2 : F) = 0 := by
  have : CharP F 2 := ringChar.of_eq hF
  exact CharTwo.two_eq_zero

omit [Fintype F] in
theorem conj_ne_one {x : SL2 F} (hx : x ≠ 1) (g : SL2 F) : g * x * g⁻¹ ≠ 1 := by
  intro h
  apply hx
  have : x = g⁻¹ * (g * x * g⁻¹) * g := by group
  rw [this, h]; group

omit [Fintype F] in
theorem upper_ne_one {β : F} (hβ : β ≠ 0) : upper β ≠ 1 := by
  rw [upper, one_eq_mk, Ne, mk_inj]
  exact fun h => hβ h.2.1

omit [Fintype F] in
theorem upper_mul_upper (α β : F) : upper α * upper β = upper (α + β) := by
  rw [upper, upper, upper, mk_mul_mk, mk_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- A field with at least three elements has an element other than `0` and `1`. -/
theorem exists_ne_zero_one (hq : 4 ≤ Fintype.card F) : ∃ l : F, l ≠ 0 ∧ l ≠ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have : (Finset.univ : Finset F) ⊆ {0, 1} := by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · simp [hcon x hx]
  have h1 := Finset.card_le_card this
  have h2 : ({0, 1} : Finset F).card ≤ 2 := Finset.card_insert_le _ _
  rw [Finset.card_univ] at h1
  omega

omit [Fintype F] in
/-- In characteristic two an element of trace zero squares to the identity. -/
theorem mul_self_of_tr_zero (h2 : (2 : F) = 0) (v : SL2 F) (hv : tr v = 0) : v * v = 1 := by
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mk v
  rw [tr_mk] at hv
  rw [mk_mul_mk, one_eq_mk, mk_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination a * hv - h - h2
  · linear_combination b * hv
  · linear_combination c * hv
  · linear_combination d * hv - h - h2

/-- A nonidentity element of trace two is conjugate to an upper unitriangular matrix. -/
theorem exists_conj_upper (hF : ringChar F = 2) (v : SL2 F) (hv : tr v = 2) (hv1 : v ≠ 1) :
    ∃ P : SL2 F, v = P * upper 1 * P⁻¹ := by
  have h2 := two_eq_zero_of_even hF
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mk v
  rw [tr_mk] at hv
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · exfalso
      apply hv1
      subst hc hb
      have ha : (a - 1) ^ 2 = 0 := by linear_combination a * hv - h
      have ha' : a = 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ha)
      have hd : d = 1 := by linear_combination hv - ha'
      rw [one_eq_mk, mk_inj]
      exact ⟨ha', rfl, rfl, hd⟩
    · obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two hF b⁻¹
      have hbr : b * (r * r) = 1 := by rw [← hr]; exact mul_inv_cancel₀ hb
      refine ⟨mk (b * r) 0 ((d - 1) * r) r (by linear_combination hbr), ?_⟩
      rw [eq_mul_inv_iff_mul_eq, upper, mk_mul_mk, mk_mul_mk, mk_inj]
      subst hc
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination (b * r) * hv
      · ring
      · linear_combination (d * r) * hv - r * h
      · ring
  · obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two hF c⁻¹
    have hcr : c * (r * r) = 1 := by rw [← hr]; exact mul_inv_cancel₀ hc
    refine ⟨mk ((a - 1) * r) r (c * r) 0 (by linear_combination -hcr - h2), ?_⟩
    rw [eq_mul_inv_iff_mul_eq, upper, mk_mul_mk, mk_mul_mk, mk_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (a * r) * hv - r * h
    · ring
    · linear_combination (c * r) * hv
    · ring

/-- In characteristic two a nonidentity element of trace zero is a commutator and a product of two
nonidentity elements. -/
theorem goodInv_even (hF : ringChar F = 2) (hq : 4 ≤ Fintype.card F) (v : SL2 F) (hv : tr v = 0)
    (hv1 : v ≠ 1) : GoodInv (proj F) (Ceven F) v := by
  have h2 := two_eq_zero_of_even hF
  refine ⟨proj_mul_self_of_tr_zero v hv, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := exists_conj_upper hF v (by rw [hv, h2]) hv1
    obtain ⟨l, hl0, hl1⟩ := exists_ne_zero_one hq
    have hl2 : l ^ 2 - 1 ≠ 0 := by
      intro h
      have : (l - 1) ^ 2 = 0 := by linear_combination h - (l - 1) * h2
      exact hl1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
    refine ⟨P * mk l 0 0 l⁻¹ (by field_simp; ring) * P⁻¹, P * upper (l ^ 2 - 1)⁻¹ * P⁻¹, ?_⟩
    have e : mk l 0 0 l⁻¹ (by field_simp; ring) * upper (l ^ 2 - 1)⁻¹ *
        (mk l 0 0 l⁻¹ (by field_simp; ring))⁻¹ * (upper (l ^ 2 - 1)⁻¹)⁻¹ = upper 1 := by
      simp only [upper, mk_mul_mk, mk_inv, mk_inj]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
    rw [hP, ← e]
    group
  · by_cases hvu : v = upper 1
    · refine ⟨mk 1 0 1 1 (by ring), ?_, (mk 1 0 1 1 (by ring))⁻¹ * v, ?_, mul_inv_cancel_left _ _⟩
      · show _ ≠ _
        rw [one_eq_mk, Ne, mk_inj]
        simp
      · show _ ≠ _
        intro h
        have h' := eq_of_inv_mul_eq_one h
        rw [hvu, upper, mk_inj] at h'
        simp at h'
    · refine ⟨upper 1, upper_ne_one one_ne_zero, (upper 1)⁻¹ * v, ?_, mul_inv_cancel_left _ _⟩
      intro h
      exact hvu (eq_of_inv_mul_eq_one h).symm

/-- In characteristic two every nonidentity element is a product of two involutions. -/
theorem split_even (hF : ringChar F = 2) (hq : 4 ≤ Fintype.card F) (u : SL2 F) (hu : u ≠ 1) :
    ∃ v w : SL2 F, u = v * w ∧ GoodInv (proj F) (Ceven F) v ∧ GoodInv (proj F) (Ceven F) w := by
  have h2 := two_eq_zero_of_even hF
  by_cases hτ : tr u = 0
  · obtain ⟨P, hP⟩ := exists_conj_upper hF u (by rw [hτ, h2]) hu
    obtain ⟨l, hl0, hl1⟩ := exists_ne_zero_one hq
    have hl1' : 1 - l ≠ 0 := sub_ne_zero.2 (Ne.symm hl1)
    have htr : ∀ β : F, tr (P * upper β * P⁻¹) = 0 := by
      intro β
      rw [tr_conj, upper, tr_mk]
      linear_combination h2
    refine ⟨P * upper l * P⁻¹, P * upper (1 - l) * P⁻¹, ?_,
      goodInv_even hF hq _ (htr _) (conj_ne_one (upper_ne_one hl0) P),
      goodInv_even hF hq _ (htr _) (conj_ne_one (upper_ne_one hl1') P)⟩
    have : upper (1 : F) = upper l * upper (1 - l) := by
      rw [upper_mul_upper]; congr 1; ring
    rw [hP, this]
    group
  · -- an involution `j` with `j * u` an involution
    obtain ⟨j, hj, hj1, hju⟩ : ∃ j : SL2 F, tr j = 0 ∧ j ≠ 1 ∧ tr (j * u) = 0 := by
      obtain ⟨a, b, c, d, h, rfl⟩ := exists_mk u
      rw [tr_mk] at hτ
      by_cases hc : c = 0
      · by_cases hb : b = 0
        · refine ⟨mk 0 1 1 0 (by linear_combination -h2), by simp, ?_, ?_⟩
          · rw [one_eq_mk, Ne, mk_inj]
            simp
          · rw [mk_mul_mk, tr_mk, hb, hc]
            ring
        · obtain ⟨k, hk⟩ : ∃ k : F, k * b = a + d := ⟨(a + d) / b, by field_simp⟩
          refine ⟨mk 1 0 k 1 (by ring), ?_, ?_, ?_⟩
          · rw [tr_mk]; linear_combination h2
          · rw [one_eq_mk, Ne, mk_inj]
            rintro ⟨-, -, rfl, -⟩
            exact hτ (by rw [← hk]; ring)
          · rw [mk_mul_mk, tr_mk]
            linear_combination hk + (a + d) * h2
      · obtain ⟨k, hk⟩ : ∃ k : F, k * c = a + d := ⟨(a + d) / c, by field_simp⟩
        refine ⟨mk 1 k 0 1 (by ring), ?_, ?_, ?_⟩
        · rw [tr_mk]; linear_combination h2
        · rw [one_eq_mk, Ne, mk_inj]
          rintro ⟨-, rfl, -, -⟩
          exact hτ (by rw [← hk]; ring)
        · rw [mk_mul_mk, tr_mk]
          linear_combination hk + (a + d) * h2
    have hjj := mul_self_of_tr_zero h2 j hj
    refine ⟨j, j * u, by rw [← mul_assoc, hjj, one_mul], goodInv_even hF hq j hj hj1,
      goodInv_even hF hq _ hju ?_⟩
    intro h
    apply hτ
    rw [eq_inv_of_mul_eq_one_right h, tr_inv, hj]

/-- In characteristic two every nonidentity element is `[b a b⁻¹, a]` with `a`, `b ≠ 1`. -/
theorem comm_even (hF : ringChar F = 2) (hq : 4 ≤ Fintype.card F) (u : SL2 F) (hu : u ≠ 1) :
    ∃ a ∈ Ceven F, ∃ b ∈ Ceven F, (b * a * b⁻¹) * a * (b * a * b⁻¹)⁻¹ * a⁻¹ = u := by
  have h2 := two_eq_zero_of_even hF
  obtain ⟨l, hl0, hl1⟩ := exists_ne_zero_one hq
  by_cases hτ : tr u = 0
  · obtain ⟨P, hP⟩ := exists_conj_upper hF u (by rw [hτ, h2]) hu
    have hl2 : 1 - l ^ 2 ≠ 0 := by
      intro h
      have : (l - 1) ^ 2 = 0 := by linear_combination -h - (l - 1) * h2
      exact hl1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
    have hβ : ((1 - l ^ 2) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hl2)
    set a₀ : SL2 F := mk l 0 0 l⁻¹ (by field_simp; ring) with ha₀
    set b₀ : SL2 F := upper ((1 - l ^ 2) ^ 2)⁻¹ with hb₀
    have e : (b₀ * a₀ * b₀⁻¹) * a₀ * (b₀ * a₀ * b₀⁻¹)⁻¹ * a₀⁻¹ = upper 1 := by
      simp only [ha₀, hb₀, upper, mk_mul_mk, mk_inv, mk_inj]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
    refine ⟨P * a₀ * P⁻¹, conj_ne_one ?_ P, P * b₀ * P⁻¹, conj_ne_one (upper_ne_one hβ) P, ?_⟩
    · rw [ha₀, one_eq_mk, Ne, mk_inj]
      exact fun h => hl1 h.1
    · rw [hP, ← e]
      group
  · obtain ⟨σ, hσ⟩ := FiniteField.isSquare_of_char_two hF (tr u)
    obtain ⟨ρ, hρ⟩ := FiniteField.isSquare_of_char_two hF σ
    have hρ0 : ρ ≠ 0 := by
      rintro rfl
      apply hτ
      rw [hσ, hρ]; ring
    set β := l * ρ with hβ
    have hβ0 : β ≠ 0 := mul_ne_zero hl0 hρ0
    have hsum : ρ ^ 2 + β ^ 2 ≠ 0 := by
      intro h
      have h' : (β - ρ) ^ 2 = 0 := by linear_combination h - ρ * β * h2
      have h'' : (l - 1) * ρ = 0 := by
        have := pow_eq_zero_iff two_ne_zero |>.1 h'
        linear_combination this
      exact hl1 (sub_eq_zero.1 ((mul_eq_zero.1 h'').resolve_right hρ0))
    obtain ⟨t, ht⟩ : ∃ t : F, t * β = ρ ^ 2 + β ^ 2 := ⟨(ρ ^ 2 + β ^ 2) / β, by field_simp⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hsum (by rw [← ht]; ring)
    set a₀ : SL2 F := comp t with ha₀
    set b₀ : SL2 F := upper β with hb₀
    have hxa : tr (b₀ * a₀ * b₀⁻¹ * a₀) = t ^ 2 - β ^ 2 - 2 := by
      simp only [ha₀, hb₀, comp, upper, mk_mul_mk, mk_inv, tr_mk]
      ring
    have hk : tr ((b₀ * a₀ * b₀⁻¹) * a₀ * (b₀ * a₀ * b₀⁻¹)⁻¹ * a₀⁻¹) = tr u := by
      rw [tr_comm, hxa, tr_conj, ha₀, tr_comp, hσ, hρ]
      linear_combination (-(β ^ 2) - (t * β + ρ ^ 2 + β ^ 2)) * ht +
        (-(ρ * ρ * (ρ * ρ)) - ρ ^ 2 * β ^ 2 + 2 * β ^ 2 + 1 - β ^ 4) * h2 +
        β ^ 2 * ht + β ^ 4 * h2
    obtain ⟨g, hg⟩ := conj_of_tr_eq _ u (rep_even hF _ (by rw [hk]; exact hτ))
      (rep_even hF u hτ) hk
    refine ⟨g * a₀ * g⁻¹, conj_ne_one ?_ g, g * b₀ * g⁻¹, conj_ne_one (upper_ne_one hβ0) g, ?_⟩
    · rw [ha₀, comp, one_eq_mk, Ne, mk_inj]
      simp
    · rw [← hg]
      group

end PSL2

open DepthThree.PSL2 in
/-- **Proposition 16(b), characteristic two.**  `PSL(2,F)` has a label class when `F` is a finite
field of characteristic two with at least four elements. -/
theorem hasLabelClass_psl2_even (F : Type) [Field F] [Fintype F]
    (h2 : ringChar F = 2) (hF : 4 ≤ Fintype.card F) :
    HasLabelClass (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
  have : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple
      (by rw [Nat.card_eq_fintype_card]; omega)
  refine hasLabelClass_of_surjective (proj F) (QuotientGroup.mk'_surjective _) (Ceven F) ?_ ?_
    (comm_even h2 hF) (split_even h2 hF) ?_
  · intro u hu
    exact inv_ne_one.2 hu
  · intro u hu g
    exact conj_ne_one hu g
  · refine ⟨upper 1, upper_ne_one one_ne_zero, ?_⟩
    rw [Ne, proj_eq_one_iff]
    intro h
    have := h (mk 1 0 1 1 (by ring))
    rw [upper, mk_mul_mk, mk_mul_mk, mk_inj] at this
    simpa using this.1

end DepthThree
