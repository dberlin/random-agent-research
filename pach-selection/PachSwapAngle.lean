module

public import PachSwapCenter
public import PachSwapMatrix

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex.Parameters
open Orthant Finset Real Matrix
variable {n : ℕ} {T : FacetSimplex n} (P : T.Parameters)
local notation "ι" => Fin (n+2)
variable {F I : Finset (Fin (n+2))} {a b : Fin (n+2)}

/-- Normalizing only one ray exhibits the angle in the manuscript's
exchange coordinates. Arbitrary index relabelings are built in. -/
theorem marked_angle {κ : Type} [Fintype κ] [DecidableEq κ] (p : κ) (d : κ → ℝ)
    (e : κ ≃ ↥I) (hc : I.card < n+2) (he : (e p).val = a)
    (hd : ∀ i, i ≠ p → P.a (e i).val = d i)
    (hp : ∀ i ∈ F, 0 < P.a i) (hb : b ∉ F) (hI : Iᶜ = insert b F) :
    0 < P.a a+P.level F b ∧
    T.internalAngle I = rayValue (marked p d (P.level F b) (P.level F b/√(P.a a+P.level F b))) ∧
    0 < T.internalAngle I := by
  let C := P.augmentedCenter I F b hb hI hp
  have ha : a ∈ I := he ▸ (e p).property
  have h₀ : 0 < P.a a+P.level F b := C.ray_pos ha
  let u := √(P.a a+P.level F b)
  let r (i : ι) := if i = a then u⁻¹ else 1
  have hr (i : ι) (_ : i ∈ I) : 0 < r i := by unfold r u; split <;> positivity
  have hh (i : κ) : r (e i).val = if i = p then u⁻¹ else 1 := by
    unfold r
    simp only [← he,Subtype.val_inj,e.injective.eq_iff]
  have hm : (C.rayMatrix r).submatrix e e = marked p d (P.level F b) (P.level F b/u) := by
    ext i j
    simp only [submatrix_apply,Center.rayMatrix,marked,of_apply,hh,e.injective.eq_iff,
      show C.lam = P.level F b from rfl]
    by_cases hi : i = p
    · subst i
      by_cases hj : j = p
      · subst j
        simp only [ite_true,he,← sq]
        unfold u
        rw [inv_pow,sq_sqrt h₀.le,inv_mul_cancel₀ h₀.ne']
      · simp [hj,Ne.symm hj,div_eq_mul_inv,mul_comm]
    · by_cases hj : j = p
      · subst j; simp [hi,div_eq_mul_inv,mul_comm]
      · simp [hi,hj,hd i hi]
  refine ⟨h₀,?_,?_⟩
  · rw [C.angle_eq hc r hr,← ray_reindex e,hm]
  · rw [C.angle_eq hc r hr]
    exact C.value_pos hc r hr

lemma equal_pivots (hp : ∀ i ∈ F, 0 < P.a i) (ha : a ∉ F) (hb : b ∉ F)
    (hu : 0 < P.a b+P.level F a) (hv : 0 < P.a a+P.level F b) :
    P.level F b - (P.level F b/√(P.a a+P.level F b))^2 =
      P.level F a - (P.level F a/√(P.a b+P.level F a))^2 := by
  have h₁ := P.denominator_pos hp ha
  have h₂ := P.denominator_pos hp hb
  rw [div_pow,div_pow,sq_sqrt hv.le,sq_sqrt hu.le]
  have pivot (x y z D : ℝ) (hx : 0 < x+z) (hz : z*D = y) :
      (z-z^2/(x+z))*((x+z)*D) = x*y := by
    rw [← mul_assoc,sub_mul,div_mul_cancel₀ _ hx.ne',← hz]
    ring
  have same : (P.a a+P.level F b)*(1+P.a b*P.recip F) =
      (P.a b+P.level F a)*(1+P.a a*P.recip F) := by
    rw [P.exchange_identity hp hb,P.exchange_identity hp ha]
    ring
  apply mul_right_cancel₀ (mul_pos hv h₂).ne'
  rw [pivot _ (P.a b) _ _ hv (div_mul_cancel₀ _ h₂.ne'),same,
    pivot _ (P.a a) _ _ hu (div_mul_cancel₀ _ h₁.ne'),mul_comm]

/-- Exchange a smaller face vertex `b` for a larger omitted vertex `a`.
Equality of parameters preserves the angle, including the exact ties. -/
theorem exchange_angles {J : Finset ι} (ha : a ∈ I) (hb : b ∉ I) (hc : I.card < n+2)
    (hq : 2 ≤ I.card) (hI : Iᶜ = insert b F) (hJ : Jᶜ = insert a F)
    (hfa : a ∉ F) (hfb : b ∉ F) (hp : ∀ i ∈ F, 0 < P.a i)
    (ha' : 0 < P.a a) (hab : P.a b ≤ P.a a) :
    T.internalAngle J ≤ T.internalAngle I ∧ (P.a b < P.a a → T.internalAngle J < T.internalAngle I) := by
  have hne : a ≠ b := fun e => hb (e ▸ ha)
  have hm (i : ι) : i ∈ I ↔ Equiv.swap a b i ∈ J := by
    suffices h : i ∈ Iᶜ ↔ Equiv.swap a b i ∈ Jᶜ by simpa using not_congr h
    rw [hI,hJ]
    by_cases hi : i = a
    · subst i; simp [hne,hfa,hfb,Ne.symm hne]
    by_cases hj : i = b
    · subst i; simp
    simp [Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]
  let e : ↥I ≃ ↥J := (Equiv.swap a b).subtypeEquiv hm
  let p : ↥I := ⟨a,ha⟩
  let d (i : ↥I) := P.a i.val
  have h₁ : (e p).val = b := Equiv.swap_apply_left a b
  have h₂ (i : ↥I) (hi : i ≠ p) : P.a (e i).val = d i := by
    have ha₁ : i.val ≠ a := fun h => hi (Subtype.ext h)
    have hb₁ : i.val ≠ b := fun h => hb (h ▸ i.property)
    exact congrArg P.a (Equiv.swap_apply_of_ne_of_ne ha₁ hb₁)
  have hcard : J.card = I.card := by simpa using Fintype.card_congr e.symm
  obtain ⟨hv,hv',hv₀⟩ := P.marked_angle (a := a) p d (Equiv.refl ↥I) hc rfl (fun _ _ => rfl) hp hfb hI
  obtain ⟨hu,hu',hu₀⟩ := P.marked_angle p d e (by omega) h₁ h₂ hp hfa hJ
  rw [hu'] at hu₀ ⊢
  rw [hv'] at hv₀ ⊢
  rcases hab.eq_or_lt with he|hlt
  · have hl : P.level F b = P.level F a := by unfold level; rw [he]
    rw [hl,he]
    exact ⟨le_rfl,fun h => (lt_irrefl _ h).elim⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (I.erase a).card by rw [card_erase_of_mem ha]; omega)
  have hex : ∃ k : ↥I, k ≠ p := ⟨⟨i,(mem_erase.mp hi).2⟩,fun h => ne_of_mem_erase hi (congrArg Subtype.val h)⟩
  have h := marked_strict p d (P.equal_pivots hp hfa hfb hu hv) (P.level_increases hp hfa hfb hlt)
    (P.cross_increases hp hfa hfb ha' hlt hu hv) hex hv₀ hu₀
  exact ⟨h.le,fun _ => h⟩

end PachSelection.FacetSimplex.Parameters
