import Mathlib
import PSL2.Basic

/-!
# Proposition 16(b), odd characteristic

`PSL(2,F)` has a label class for a finite field `F` of odd characteristic with at least `17`
elements: the images of the elements of trace different from `±2`.  The only result used that is
not proved here is the Hasse bound for one family of elliptic curves.
-/

namespace DepthThree

/-- The Hasse bound for the affine curves `y² = a x (x² + b x + c)` whose cubic has three distinct
roots (H. Hasse, *Zur Theorie der abstrakten elliptischen Funktionenkörper I–III*, J. reine
angew. Math. 175 (1936); see J. H. Silverman, *The Arithmetic of Elliptic Curves*, Theorem
V.1.1): the projective curve has at least `q + 1 - 2 √q` points, one of which is at infinity. -/
def HasseBoundCubic : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 → ∀ a b c : F, a ≠ 0 → c ≠ 0 →
    b ^ 2 ≠ 4 * c →
    (Fintype.card F : ℝ) - 2 * Real.sqrt (Fintype.card F) ≤
      Nat.card {p : F × F // p.2 ^ 2 = a * p.1 * (p.1 ^ 2 + b * p.1 + c)}

namespace PSL2

variable {F : Type} [Field F] [Fintype F]

/-- The elements of trace different from `±2`. -/
def Codd (F : Type) [Field F] : Set (SL2 F) := {x | tr x ^ 2 ≠ 4}

omit [Fintype F] in
theorem four_ne_zero_of_odd (hF : ringChar F ≠ 2) : (4 : F) ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have : (4 : F) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

omit [Fintype F] in
theorem mem_codd_of_tr_zero (hF : ringChar F ≠ 2) {x : SL2 F} (hx : tr x = 0) : x ∈ Codd F := by
  show tr x ^ 2 ≠ 4
  rw [hx]
  intro h
  exact four_ne_zero_of_odd hF (by linear_combination -h)

/-- An element of trace different from `±2` is inverted, up to sign, by an element of trace
zero. -/
theorem exists_tr_zero_mul (hF : ringChar F ≠ 2) (x : SL2 F) (hx : tr x ^ 2 ≠ 4) :
    ∃ j : SL2 F, tr j = 0 ∧ tr (j * x) = 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  obtain ⟨P, hP⟩ := exists_conj_comp x (rep_odd hF x hx)
  set t := tr x with ht
  have hΔ : -(t ^ 2 - 4) ≠ 0 := neg_ne_zero.2 (sub_ne_zero.2 hx)
  obtain ⟨X, Y, hXY⟩ := exists_quad hF (one_ne_zero (α := F)) hΔ 0 0 4
  obtain ⟨p, hp⟩ : ∃ p : F, 2 * p = X - t * Y := ⟨(X - t * Y) / 2, by field_simp⟩
  have h4 : 4 * (p ^ 2 + t * p * Y + Y ^ 2 + 1) = 0 := by
    linear_combination hXY + (2 * p + t * Y + X) * hp
  have hq : p ^ 2 + t * p * Y + Y ^ 2 + 1 = 0 :=
    (mul_eq_zero.1 h4).resolve_left (four_ne_zero_of_odd hF)
  let j₀ : SL2 F := mk p (Y + p * t) Y (-p) (by linear_combination -hq)
  have hj₀ : tr j₀ = 0 := by simp [j₀]
  have hj₀x : tr (j₀ * comp t) = 0 := by
    simp only [j₀, comp, mk_mul_mk, tr_mk]
    ring
  refine ⟨P * j₀ * P⁻¹, by rw [tr_conj, hj₀], ?_⟩
  have e : P * j₀ * P⁻¹ * x = P * (j₀ * comp t) * P⁻¹ := by
    rw [hP]; group
  rw [e, tr_conj, hj₀x]

/-- An element of trace zero is a commutator. -/
theorem exists_comm_of_tr_zero (hF : ringChar F ≠ 2) (v : SL2 F) (hv : tr v = 0) :
    ∃ a b : SL2 F, a * b * a⁻¹ * b⁻¹ = v := by
  obtain ⟨p, r, hpr⟩ := exists_quad hF (one_ne_zero (α := F)) (one_ne_zero (α := F)) (-1) 1 1
  let x₀ : SL2 F := mk 0 (-1) 1 0 (by ring)
  let y₀ : SL2 F := mk p (r + 1) r (1 - p) (by linear_combination -hpr)
  have hk : tr (x₀ * y₀ * x₀⁻¹ * y₀⁻¹) = 0 := by
    rw [tr_comm]
    simp only [x₀, y₀, mk_mul_mk, tr_mk]
    ring
  have h0 : ∀ z : SL2 F, tr z = 0 → Rep z := fun z hz =>
    rep_odd hF z (mem_codd_of_tr_zero hF hz)
  obtain ⟨g, hg⟩ := conj_of_tr_eq _ v (h0 _ hk) (h0 _ hv) (hk.trans hv.symm)
  refine ⟨g * x₀ * g⁻¹, g * y₀ * g⁻¹, ?_⟩
  rw [← hg]
  group

theorem goodInv_of_tr_zero (hF : ringChar F ≠ 2) (v : SL2 F) (hv : tr v = 0) :
    GoodInv (proj F) (Codd F) v := by
  refine ⟨proj_mul_self_of_tr_zero v hv, exists_comm_of_tr_zero hF v hv, ?_⟩
  obtain ⟨j, hj, hjv⟩ := exists_tr_zero_mul hF v (mem_codd_of_tr_zero hF hv)
  exact ⟨j⁻¹, mem_codd_of_tr_zero hF (by rw [tr_inv, hj]), j * v, mem_codd_of_tr_zero hF hjv,
    inv_mul_cancel_left j v⟩

omit [Fintype F] in
/-- A monic quadratic polynomial has at most two roots. -/
theorem card_le_two_of_quad (b c : F) (s : Finset F) (hs : ∀ x ∈ s, x ^ 2 + b * x + c = 0) :
    s.card ≤ 2 := by
  by_contra hcard
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (not_le.1 hcard)
  have h1 : (x - y) * (x + y + b) = 0 := by linear_combination hs x hx - hs y hy
  have h2 : (x - z) * (x + z + b) = 0 := by linear_combination hs x hx - hs z hz
  have h1' := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hxy)
  have h2' := (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hxz)
  exact hyz (by linear_combination h1' - h2')

/-- The traces `t`, `t`, `s` of a pair whose commutator has trace `τ`, from a point of an
elliptic curve. -/
theorem exists_traces (hH : HasseBoundCubic) (hF : ringChar F ≠ 2) (hq : 17 ≤ Fintype.card F)
    (τ : F) (hτ : τ ^ 2 ≠ 4) :
    ∃ t s : F, t ≠ 0 ∧ t ^ 2 ≠ 4 ∧ s ^ 2 - t ^ 2 * s + 2 * t ^ 2 - 2 - τ = 0 := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_odd hF
  obtain ⟨a, ha⟩ : ∃ a : F, 2 * a = -1 := ⟨-1 / 2, by field_simp⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have hc0 : 8 - 4 * τ ≠ 0 := by
    intro h
    apply hτ
    have : τ = 2 := by
      have h' : 4 * (τ - 2) = 0 := by linear_combination -h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left h4)
    rw [this]; norm_num
  have hb : (-8 : F) ^ 2 ≠ 4 * (8 - 4 * τ) := by
    intro h
    apply hτ
    have : τ = -2 := by
      have h' : 4 * (4 * (τ + 2)) = 0 := by linear_combination h
      have h'' := (mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_left h4)).resolve_left h4
      linear_combination h''
    rw [this]; norm_num
  have hcount := hH F hF a (-8) (8 - 4 * τ) ha0 hc0 hb
  by_contra hno
  push Not at hno
  -- the points with a forbidden coordinate
  let B₁ : Finset (F × F) :=
    (Finset.univ.filter (fun x : F => x = 0 ∨ x ^ 2 + (-8) * x + (8 - 4 * τ) = 0)).image
      (fun x => (x, 0))
  let B₃ : Finset (F × F) :=
    Finset.univ.filter (fun p : F × F => p.1 ^ 2 + 0 * p.1 + (8 - 4 * τ) = 0 ∧
      p.2 ^ 2 = a * p.1 * (p.1 ^ 2 + (-8) * p.1 + (8 - 4 * τ)))
  have hB₁ : B₁.card ≤ 3 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.filter_or]
    refine (Finset.card_union_le _ _).trans ?_
    have e1 : (Finset.univ.filter (fun x : F => x = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2]
    have e2 := card_le_two_of_quad (-8) (8 - 4 * τ)
      (Finset.univ.filter (fun x : F => x ^ 2 + (-8) * x + (8 - 4 * τ) = 0))
      (fun x hx => (Finset.mem_filter.1 hx).2)
    omega
  have hB₃ : B₃.card ≤ 4 := by
    have hfib : ∀ l ∈ B₃.image Prod.fst, (B₃.filter (fun p => p.1 = l)).card ≤ 2 := by
      intro l _
      rw [← Finset.card_image_of_injOn (f := Prod.snd)]
      · refine card_le_two_of_quad 0 (-(a * l * (l ^ 2 + (-8) * l + (8 - 4 * τ)))) _ ?_
        intro w hw
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨hp1, rfl⟩ := Finset.mem_filter.1 hp
        have := (Finset.mem_filter.1 hp1).2.2
        linear_combination this
      · intro p hp p' hp' e
        have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hp')).2
        exact Prod.ext (h1.trans h2.symm) e
    have himg : (B₃.image Prod.fst).card ≤ 2 := by
      refine card_le_two_of_quad 0 (8 - 4 * τ) _ ?_
      intro l hl
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hl
      exact (Finset.mem_filter.1 hp).2.1
    have := Finset.card_le_mul_card_image B₃ 2 hfib
    omega
  have hsub : {p : F × F | p.2 ^ 2 = a * p.1 * (p.1 ^ 2 + (-8) * p.1 + (8 - 4 * τ))} ⊆
      ((B₁ ∪ B₃ : Finset (F × F)) : Set (F × F)) := by
    rintro ⟨l, w⟩ hp
    have hp' : w ^ 2 = a * l * (l ^ 2 + (-8) * l + (8 - 4 * τ)) := hp
    rw [Finset.mem_coe, Finset.mem_union]
    by_cases h3 : l ^ 2 + 0 * l + (8 - 4 * τ) = 0
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, hp'⟩)
    by_cases hw : w = 0
    · left
      subst hw
      refine Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have : a * l * (l ^ 2 + (-8) * l + (8 - 4 * τ)) = 0 := by rw [← hp']; ring
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl ((mul_eq_zero.1 h).resolve_left ha0)
      · exact Or.inr h
    by_cases hl : l = 0
    · exfalso
      subst hl
      apply hw
      have : w ^ 2 = 0 := by rw [hp']; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exfalso
    -- a good point
    obtain ⟨t, ht⟩ : ∃ t : F, t * l = w := ⟨w / l, by field_simp⟩
    obtain ⟨s, hs⟩ : ∃ s : F, 2 * s = 2 * t ^ 2 + l - 4 :=
      ⟨(2 * t ^ 2 + l - 4) / 2, by field_simp⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hw (by rw [← ht]; ring)
    have hlK : l * (2 * t ^ 2 * l + l ^ 2 - 8 * l + 8 - 4 * τ) = 0 := by
      rw [← ht] at hp'
      linear_combination 2 * hp' + l * (l ^ 2 + (-8) * l + (8 - 4 * τ)) * ha
    have hK := (mul_eq_zero.1 hlK).resolve_left hl
    have ht4 : t ^ 2 ≠ 4 := by
      intro h
      apply h3
      linear_combination hK - 2 * l * h
    refine hno t s ht0 ht4 ?_
    have h4G : 4 * (s ^ 2 - t ^ 2 * s + 2 * t ^ 2 - 2 - τ) = 0 := by
      linear_combination (2 * s + (2 * t ^ 2 + l - 4) - 2 * t ^ 2) * hs + hK
    exact (mul_eq_zero.1 h4G).resolve_left h4
  have hle : Nat.card {p : F × F // p.2 ^ 2 = a * p.1 * (p.1 ^ 2 + (-8) * p.1 + (8 - 4 * τ))}
      ≤ 7 := by
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 := Finset.card_union_le B₁ B₃
    exact (h1.trans h2).trans (by omega)
  have hle' : (Nat.card {p : F × F // p.2 ^ 2 = a * p.1 * (p.1 ^ 2 + (-8) * p.1 + (8 - 4 * τ))}
      : ℝ) ≤ 7 := by exact_mod_cast hle
  have hq' : (17 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hs0 := Real.sqrt_nonneg (Fintype.card F : ℝ)
  have hss := Real.sq_sqrt (show (0 : ℝ) ≤ Fintype.card F by positivity)
  nlinarith [mul_nonneg (sub_nonneg.2 (hcount.trans hle'))
    (show (0 : ℝ) ≤ 2 * Real.sqrt (Fintype.card F) + ((Fintype.card F : ℝ) - 7) by linarith)]

/-- Elements with prescribed traces `t`, `t`, `s`, for `t ≠ ±2` (a case of Macbeath's theorem on
trace triples). -/
theorem exists_tr_triple (hF : ringChar F ≠ 2) (t s : F) (ht : t ^ 2 ≠ 4) :
    ∃ x y : SL2 F, tr x = t ∧ tr y = t ∧ tr (x * y) = s := by
  have hΔ : -(t ^ 2 - 4) ≠ 0 := neg_ne_zero.2 (sub_ne_zero.2 ht)
  obtain ⟨X, Y, hXY⟩ := exists_quad hF (one_ne_zero (α := F)) hΔ (-(2 * t))
    (2 * t ^ 2 + 4 * (s - t ^ 2)) 4
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  obtain ⟨p, hp⟩ : ∃ p : F, 2 * p = X - t * Y := ⟨(X - t * Y) / 2, by field_simp⟩
  have h4 : 4 * (p ^ 2 + t * p * Y + Y ^ 2 - t * p + (s - t ^ 2) * Y + 1) = 0 := by
    linear_combination hXY + (2 * p + t * Y + X - 2 * t) * hp
  have hE := (mul_eq_zero.1 h4).resolve_left (four_ne_zero_of_odd hF)
  refine ⟨comp t, mk p (Y + t * p + (s - t ^ 2)) Y (t - p) (by linear_combination -hE),
    tr_comp t, by simp, ?_⟩
  simp only [comp, mk_mul_mk, tr_mk]
  ring

omit [Fintype F] in
theorem exists_tr_sq_ne (hF : ringChar F ≠ 2) {t : F} (ht0 : t ≠ 0) (ht : t ^ 2 ≠ 4)
    (T₀ T₁ : F) : T₀ ^ 2 ≠ 4 ∨ T₁ ^ 2 ≠ 4 ∨ (t * T₁ - T₀) ^ 2 ≠ 4 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1, h3⟩ := hcon
  have e1 : 2 * (t * (2 * t - T₀ * T₁)) = 0 := by
    linear_combination h3 - t ^ 2 * h1 - h0
  have e2 := (mul_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left h2)).resolve_left ht0
  have e3 : 4 * (t ^ 2 - 4) = 0 := by
    linear_combination (2 * t + T₀ * T₁) * e2 + T₁ ^ 2 * h0 + 4 * h1
  exact ht (sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left (four_ne_zero_of_odd hF)))

/-- Every element of trace different from `±2` is `[b a b⁻¹, a]` with `a`, `b` of trace different
from `±2`. -/
theorem comm_odd (hH : HasseBoundCubic) (hF : ringChar F ≠ 2) (hq : 17 ≤ Fintype.card F)
    (u : SL2 F) (hu : u ∈ Codd F) :
    ∃ a ∈ Codd F, ∃ b ∈ Codd F, (b * a * b⁻¹) * a * (b * a * b⁻¹)⁻¹ * a⁻¹ = u := by
  obtain ⟨t, s, ht0, ht, hts⟩ := exists_traces hH hF hq (tr u) hu
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_tr_triple hF t s ht
  have hrx : Rep x := rep_odd hF x (by rw [hx]; exact ht)
  have hry : Rep y := rep_odd hF y (by rw [hy]; exact ht)
  obtain ⟨g₀, hg₀⟩ := conj_of_tr_eq y x hry hrx (hy.trans hx.symm)
  -- adjust the conjugating element inside the centralizer of `y`
  obtain ⟨b, hb, hbt⟩ : ∃ b : SL2 F, b * y * b⁻¹ = x ∧ tr b ^ 2 ≠ 4 := by
    rcases exists_tr_sq_ne hF ht0 ht (tr g₀) (tr (g₀ * y)) with h | h | h
    · exact ⟨g₀, hg₀, h⟩
    · exact ⟨g₀ * y, by rw [← hg₀]; group, h⟩
    · refine ⟨g₀ * y * y, by rw [← hg₀]; group, ?_⟩
      rw [tr_mul_mul_self, hy]
      exact h
  have hk : tr (x * y * x⁻¹ * y⁻¹) = tr u := by
    rw [tr_comm, hx, hy, hxy]
    linear_combination hts
  obtain ⟨g, hg⟩ := conj_of_tr_eq _ u (rep_odd hF _ (by rw [hk]; exact hu)) (rep_odd hF u hu) hk
  refine ⟨g * y * g⁻¹, ?_, g * b * g⁻¹, ?_, ?_⟩
  · show tr (g * y * g⁻¹) ^ 2 ≠ 4
    rw [tr_conj, hy]; exact ht
  · show tr (g * b * g⁻¹) ^ 2 ≠ 4
    rw [tr_conj]; exact hbt
  · rw [← hg, ← hb]
    group

end PSL2

open DepthThree.PSL2 in
/-- **Proposition 16(b), odd characteristic.**  `PSL(2,F)` has a label class when `F` is a finite
field of odd characteristic with at least `17` elements. -/
theorem hasLabelClass_psl2_odd (hH : HasseBoundCubic) (F : Type) [Field F] [Fintype F]
    (h2 : ringChar F ≠ 2) (hF : 17 ≤ Fintype.card F) :
    HasLabelClass (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := by
  have : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple
      (by rw [Nat.card_eq_fintype_card]; omega)
  refine hasLabelClass_of_surjective (proj F) (QuotientGroup.mk'_surjective _) (Codd F) ?_ ?_
    (comm_odd hH h2 hF) ?_ ?_
  · intro u hu
    show tr u⁻¹ ^ 2 ≠ 4
    rw [tr_inv]; exact hu
  · intro u hu g
    show tr (g * u * g⁻¹) ^ 2 ≠ 4
    rw [tr_conj]; exact hu
  · intro u hu
    obtain ⟨j, hj, hju⟩ := exists_tr_zero_mul h2 u hu
    exact ⟨j⁻¹, j * u, (inv_mul_cancel_left j u).symm,
      goodInv_of_tr_zero h2 _ (by rw [tr_inv, hj]), goodInv_of_tr_zero h2 _ hju⟩
  · refine ⟨mk 0 (-1) 1 0 (by ring), mem_codd_of_tr_zero h2 (by simp), ?_⟩
    rw [Ne, proj_eq_one_iff]
    intro h
    have := h (upper 1)
    rw [upper, mk_mul_mk, mk_mul_mk, mk_inj] at this
    simpa using this.1

end DepthThree
