import Mathlib
import MinimalSimple

/-!
# Proposition 16(b): generalities on `SL(2,F)`

Elements of `SL(2,F)` by their four entries, the trace, the trace of a commutator, conjugacy to
the companion matrix, and the passage from a set of `SL(2,F)` to a label class of a simple
quotient.
-/

namespace DepthThree
namespace PSL2

/-! ### From a group to a simple quotient -/

/-- `v` maps to an involution (or the identity) of the quotient, is a commutator, and is a product
of two elements of `C₀`. -/
def GoodInv {S G : Type} [Group S] [Group G] (π : S →* G) (C₀ : Set S) (v : S) : Prop :=
  π (v * v) = 1 ∧ (∃ a b : S, a * b * a⁻¹ * b⁻¹ = v) ∧ ∃ c₁ ∈ C₀, ∃ c₂ ∈ C₀, c₁ * c₂ = v

theorem hasLabelClass_of_surjective {S G : Type} [Group S] [Group G] [IsSimpleGroup G]
    (π : S →* G) (hπ : Function.Surjective π) (C₀ : Set S)
    (hinv : ∀ u ∈ C₀, u⁻¹ ∈ C₀)
    (hconj : ∀ u ∈ C₀, ∀ g : S, g * u * g⁻¹ ∈ C₀)
    (hcomm : ∀ u ∈ C₀, ∃ a ∈ C₀, ∃ b ∈ C₀, (b * a * b⁻¹) * a * (b * a * b⁻¹)⁻¹ * a⁻¹ = u)
    (hsplit : ∀ u ∈ C₀, ∃ v w : S, u = v * w ∧ GoodInv π C₀ v ∧ GoodInv π C₀ w)
    (hne : ∃ u ∈ C₀, π u ≠ 1) : HasLabelClass G := by
  have hconjC : ∀ u ∈ π '' C₀, ∀ g : G, g * u * g⁻¹ ∈ π '' C₀ := by
    rintro _ ⟨u, hu, rfl⟩ g
    obtain ⟨g, rfl⟩ := hπ g
    exact ⟨g * u * g⁻¹, hconj u hu g, by simp⟩
  refine ⟨π '' C₀, ⟨?_, hconjC, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u⁻¹, hinv u hu, by simp⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hcomm u hu
    exact ⟨π a, ⟨a, ha, rfl⟩, π b, ⟨b, hb, rfl⟩, by rw [← hab]; simp⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, w, huvw, ⟨hv, ⟨av, bv, hcv⟩, -⟩, ⟨hw, ⟨aw, bw, hcw⟩, -⟩⟩ := hsplit u hu
    refine ⟨π v, π w, π av, π bv, π aw, π bw, by rw [huvw, map_mul], by rw [← map_mul, hv],
      by rw [← map_mul, hw], by rw [← hcv]; simp, by rw [← hcw]; simp⟩
  · obtain ⟨u, hu, hu1⟩ := hne
    have hle : Subgroup.normalClosure (π '' C₀) ≤ Subgroup.closure (π '' C₀) := by
      apply Subgroup.closure_mono
      intro x hx
      obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.1 hx
      obtain ⟨c, rfl⟩ := isConj_iff.1 hax
      exact hconjC a ha c
    rcases (Subgroup.normalClosure_normal (s := π '' C₀)).eq_bot_or_eq_top with h | h
    · exfalso
      have : π u ∈ Subgroup.normalClosure (π '' C₀) := Subgroup.subset_normalClosure ⟨u, hu, rfl⟩
      rw [h, Subgroup.mem_bot] at this
      exact hu1 this
    · exact top_le_iff.1 (h ▸ hle)
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, w, huvw, ⟨hv, -, c₁, h₁, c₂, h₂, h₁₂⟩, ⟨hw, -, c₃, h₃, c₄, h₄, h₃₄⟩⟩ := hsplit u hu
    exact ⟨π v, π w, π c₁, π c₂, π c₃, π c₄, by rw [huvw, map_mul], by rw [← map_mul, hv],
      by rw [← map_mul, hw], ⟨c₁, h₁, rfl⟩, ⟨c₂, h₂, rfl⟩, ⟨c₃, h₃, rfl⟩, ⟨c₄, h₄, rfl⟩,
      by rw [← map_mul, h₁₂], by rw [← map_mul, h₃₄]⟩

/-! ### `SL(2,F)` by entries -/

/-- `SL(2,F)`. -/
abbrev SL2 (F : Type) [Field F] := Matrix.SpecialLinearGroup (Fin 2) F

variable {F : Type} [Field F]

/-- The element of `SL(2,F)` with rows `(a, b)` and `(c, d)`. -/
def mk (a b c d : F) (h : a * d - b * c = 1) : SL2 F :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

/-- The trace. -/
def tr (x : SL2 F) : F := x.1 0 0 + x.1 1 1

theorem tr_eq_trace (x : SL2 F) : tr x = Matrix.trace x.1 := by
  rw [Matrix.trace_fin_two]; rfl

@[simp] theorem tr_mk (a b c d : F) (h : a * d - b * c = 1) : tr (mk a b c d h) = a + d := rfl

theorem exists_mk (x : SL2 F) : ∃ (a b c d : F) (h : a * d - b * c = 1), x = mk a b c d h := by
  refine ⟨x.1 0 0, x.1 0 1, x.1 1 0, x.1 1 1, ?_, ?_⟩
  · have := x.2
    rw [Matrix.det_fin_two] at this
    exact this
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

theorem mk_inj {a b c d a' b' c' d' : F} {h : a * d - b * c = 1} {h' : a' * d' - b' * c' = 1} :
    mk a b c d h = mk a' b' c' d' h' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro e
    have e' : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) F) = !![a', b'; c', d'] :=
      congrArg Subtype.val e
    exact ⟨congrFun (congrFun e' 0) 0, congrFun (congrFun e' 0) 1, congrFun (congrFun e' 1) 0,
      congrFun (congrFun e' 1) 1⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

theorem mk_mul_mk (a b c d a' b' c' d' : F) (h : a * d - b * c = 1)
    (h' : a' * d' - b' * c' = 1) :
    mk a b c d h * mk a' b' c' d' h' =
      mk (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d')
        (by linear_combination (a' * d' - b' * c') * h + h') := by
  apply Subtype.ext
  show (!![a, b; c, d] * !![a', b'; c', d'] : Matrix (Fin 2) (Fin 2) F) = _
  rw [Matrix.mul_fin_two]
  rfl

theorem one_eq_mk : (1 : SL2 F) = mk 1 0 0 1 (by ring) := by
  apply Subtype.ext
  show (1 : Matrix (Fin 2) (Fin 2) F) = _
  rw [Matrix.one_fin_two]
  rfl

theorem mk_inv (a b c d : F) (h : a * d - b * c = 1) :
    (mk a b c d h)⁻¹ = mk d (-b) (-c) a (by linear_combination h) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mk_mul_mk, one_eq_mk, mk_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h
  · ring
  · ring
  · linear_combination h

/-! ### Traces -/

theorem tr_mul_comm (x y : SL2 F) : tr (x * y) = tr (y * x) := by
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mk x
  obtain ⟨a', b', c', d', h', rfl⟩ := exists_mk y
  simp only [mk_mul_mk, tr_mk]
  ring

theorem tr_inv (x : SL2 F) : tr x⁻¹ = tr x := by
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mk x
  simp only [mk_inv, tr_mk]
  ring

theorem tr_conj (g x : SL2 F) : tr (g * x * g⁻¹) = tr x := by
  rw [tr_mul_comm, inv_mul_cancel_left]

/-- The trace of a commutator. -/
theorem tr_comm (x y : SL2 F) :
    tr (x * y * x⁻¹ * y⁻¹) =
      tr x ^ 2 + tr y ^ 2 + tr (x * y) ^ 2 - tr x * tr y * tr (x * y) - 2 := by
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mk x
  obtain ⟨a', b', c', d', h', rfl⟩ := exists_mk y
  simp only [mk_mul_mk, mk_inv, tr_mk]
  linear_combination ((a + d) ^ 2 - 2) * h' + ((a' + d') ^ 2 - 2 * (a' * d' - b' * c')) * h

theorem tr_mul_mul_self (b y : SL2 F) : tr (b * y * y) = tr y * tr (b * y) - tr b := by
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mk b
  obtain ⟨a', b', c', d', h', rfl⟩ := exists_mk y
  simp only [mk_mul_mk, tr_mk]
  linear_combination (-(a + d)) * h'

/-! ### The centre and elements of trace zero -/

/-- The quotient map onto `PSL(2,F)`. -/
abbrev proj (F : Type) [Field F] : SL2 F →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F :=
  QuotientGroup.mk' (Subgroup.center (SL2 F))

theorem proj_eq_one_iff (x : SL2 F) : proj F x = 1 ↔ ∀ g : SL2 F, g * x = x * g := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]

theorem proj_mul_self_of_tr_zero (v : SL2 F) (hv : tr v = 0) : proj F (v * v) = 1 := by
  rw [proj_eq_one_iff]
  intro g
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mk v
  obtain ⟨a', b', c', d', h', rfl⟩ := exists_mk g
  rw [tr_mk] at hv
  have e : mk a b c d h * mk a b c d h = mk (-1) 0 0 (-1) (by ring) := by
    rw [mk_mul_mk, mk_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination a * hv - h
    · linear_combination b * hv
    · linear_combination c * hv
    · linear_combination d * hv - h
  rw [e, mk_mul_mk, mk_mul_mk, mk_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-! ### Conjugacy to the companion matrix -/

/-- The companion matrix of `X² - t X + 1`. -/
def comp (t : F) : SL2 F := mk 0 (-1) 1 t (by ring)

/-- Upper unitriangular. -/
def upper (β : F) : SL2 F := mk 1 β 0 1 (by ring)

@[simp] theorem tr_comp (t : F) : tr (comp t) = t := by simp [comp]

/-- The quadratic form `v ↦ det [v | x v]` represents `1`. -/
def Rep (x : SL2 F) : Prop :=
  ∃ v₁ v₂ : F, x.1 1 0 * v₁ ^ 2 + (x.1 1 1 - x.1 0 0) * v₁ * v₂ - x.1 0 1 * v₂ ^ 2 = 1

theorem rep_mk {a b c d : F} {h : a * d - b * c = 1} :
    Rep (mk a b c d h) ↔ ∃ v₁ v₂ : F, c * v₁ ^ 2 + (d - a) * v₁ * v₂ - b * v₂ ^ 2 = 1 := Iff.rfl

theorem exists_conj_comp (x : SL2 F) (hx : Rep x) : ∃ P : SL2 F, x = P * comp (tr x) * P⁻¹ := by
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mk x
  obtain ⟨v₁, v₂, hv⟩ := rep_mk.1 hx
  refine ⟨mk v₁ (a * v₁ + b * v₂) v₂ (c * v₁ + d * v₂) (by linear_combination hv), ?_⟩
  rw [eq_mul_inv_iff_mul_eq, comp, tr_mk, mk_mul_mk, mk_mul_mk, mk_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring
  · linear_combination (-v₁) * h
  · ring
  · linear_combination (-v₂) * h

theorem conj_of_tr_eq (x y : SL2 F) (hx : Rep x) (hy : Rep y) (h : tr x = tr y) :
    ∃ g : SL2 F, g * x * g⁻¹ = y := by
  obtain ⟨P, hP⟩ := exists_conj_comp x hx
  obtain ⟨Q, hQ⟩ := exists_conj_comp y hy
  refine ⟨Q * P⁻¹, ?_⟩
  rw [hQ, ← h]
  conv_lhs => rw [hP]
  group

theorem rep_of_ne {a b c d : F} {h : a * d - b * c = 1} (hc : c = 0) (hda : d ≠ a) :
    Rep (mk a b c d h) := by
  have hda' : d - a ≠ 0 := sub_ne_zero.2 hda
  refine rep_mk.2 ⟨1 + b / (d - a) ^ 2, 1 / (d - a), ?_⟩
  rw [hc]
  field_simp
  ring

/-- A sum of two quadratic polynomials in different variables has a zero over a finite field of
odd characteristic. -/
theorem exists_quad [Fintype F] (hF : ringChar F ≠ 2) {A B : F} (hA : A ≠ 0) (hB : B ≠ 0)
    (α β γ : F) : ∃ X Y : F, A * X ^ 2 + α * X + B * Y ^ 2 + β * Y + γ = 0 := by
  obtain ⟨X, Y, h⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C α * Polynomial.X + Polynomial.C 0)
    (g := Polynomial.C B * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ)
    (Polynomial.degree_quadratic hA) (Polynomial.degree_quadratic hB)
    (FiniteField.odd_card_of_char_ne_two hF)
  refine ⟨X, Y, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at h
  linear_combination h

theorem rep_odd [Fintype F] (hF : ringChar F ≠ 2) (x : SL2 F) (hx : tr x ^ 2 ≠ 4) : Rep x := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mk x
  rw [tr_mk] at hx
  by_cases hc : c = 0
  · refine rep_of_ne hc ?_
    rintro rfl
    apply hx
    rw [hc] at h
    linear_combination 4 * h
  · have hΔ : -((a + d) ^ 2 - 4) ≠ 0 := neg_ne_zero.2 (sub_ne_zero.2 hx)
    obtain ⟨X, Y, hXY⟩ := exists_quad hF (one_ne_zero (α := F)) hΔ 0 0 (-(4 * c))
    obtain ⟨v₁, hv₁⟩ : ∃ v₁ : F, 2 * c * v₁ = X - (d - a) * Y :=
      ⟨(X - (d - a) * Y) / (2 * c), by field_simp⟩
    refine rep_mk.2 ⟨v₁, Y, ?_⟩
    have h4 : 4 * c * (c * v₁ ^ 2 + (d - a) * v₁ * Y - b * Y ^ 2 - 1) = 0 := by
      linear_combination hXY + (2 * c * v₁ + (d - a) * Y + X) * hv₁ + 4 * Y ^ 2 * h
    have h4c : 4 * c ≠ 0 := mul_ne_zero (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2) hc
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left h4c)

theorem rep_even [Fintype F] (hF : ringChar F = 2) (x : SL2 F) (hx : tr x ≠ 0) : Rep x := by
  have : CharP F 2 := ringChar.of_eq hF
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mk x
  rw [tr_mk] at hx
  by_cases hc : c = 0
  · refine rep_of_ne hc ?_
    rintro rfl
    apply hx
    linear_combination d * h2
  · obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two hF c⁻¹
    refine rep_mk.2 ⟨r, 0, ?_⟩
    have : c * (r * r) = 1 := by rw [← hr]; exact mul_inv_cancel₀ hc
    linear_combination this

end PSL2
end DepthThree
