module

public import PachTransverse

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex.Parameters
open Finset
variable {n : ℕ} {T : FacetSimplex n} (P : T.Parameters)
local notation "ι" => Fin (n+2)
variable {F : Finset (Fin (n+2))} {a b : Fin (n+2)}

lemma reciprocal_nonneg (hp : ∀ i ∈ F, 0 < P.a i) : 0 ≤ P.recip F :=
  sum_nonneg fun i hi => (inv_pos.mpr (hp i hi)).le

/-- Even for a negative parameter the denominator is positive: its ray
from the reciprocal-weighted center of the other vertices is nonzero. -/
lemma denominator_pos (hp : ∀ i ∈ F, 0 < P.a i) (hb : b ∉ F) : 0 < 1+P.a b*P.recip F := by
  rcases F.eq_empty_or_nonempty with he|hne
  · subst F; simp [recip]
  have hW := P.recip_pos hne hp
  let C := P.positiveCenter Fᶜ (by simpa using hne) (by simpa using hp)
  have h : 0 < P.a b+C.lam := C.ray_pos (mem_compl.mpr hb)
  have hlam : C.lam = (P.recip F)⁻¹ := by simp [C,positiveCenter]
  rw [hlam] at h
  have hh := mul_pos h hW
  rwa [add_mul,inv_mul_cancel₀ hW.ne',add_comm] at hh

def level (F : Finset ι) (b : ι) := P.a b/(1+P.a b*P.recip F)

/-- This single formula includes the zero-parameter vertex case. -/
def augmentedCenter (I F : Finset ι) (b : ι) (hb : b ∉ F) (hI : Iᶜ = insert b F)
    (hp : ∀ i ∈ F, 0 < P.a i) : P.Center I where
  w i := if i = b then (1+P.a b*P.recip F)⁻¹ else if i ∈ F then P.level F b/P.a i else 0
  lam := P.level F b
  mass := by
    have hd := P.denominator_pos hp hb
    have he (i : ι) : (if i = b then (1+P.a b*P.recip F)⁻¹ else
        if i ∈ F then P.level F b/P.a i else 0) =
        (if i = b then (1+P.a b*P.recip F)⁻¹ else 0) +
        (if i ∈ F then P.level F b/P.a i else 0) := by
      by_cases h : i = b
      · subst i; simp [hb]
      · simp [h]
    rw [sum_congr rfl (fun i _ => he i),sum_add_distrib]
    simp [div_eq_mul_inv,← mul_sum]
    change (1+P.a b*P.recip F)⁻¹+P.level F b*P.recip F = 1
    unfold level
    field_simp
  zero i hi := by
    have h : i ∉ insert b F := by rw [← hI]; simpa using hi
    simp only [mem_insert,not_or] at h
    rw [ite_eq_right h.1,ite_eq_right h.2]
  level i hi := by
    have h : i ∈ insert b F := by rw [← hI]; exact mem_compl.mpr hi
    rcases mem_insert.mp h with h|h
    · subst i; rw [ite_eq_left rfl,level,div_eq_mul_inv,mul_comm]
    · have hne : i ≠ b := fun e => hb (e ▸ h)
      rw [ite_eq_right hne,ite_eq_left h,div_mul_cancel₀ _ (hp i h).ne']

lemma level_increases (hp : ∀ i ∈ F, 0 < P.a i) (ha : a ∉ F) (hb : b ∉ F)
    (h : P.a b < P.a a) : P.level F b < P.level F a := by
  rw [level,level,div_lt_div_iff₀ (P.denominator_pos hp hb) (P.denominator_pos hp ha)]
  linarith only [h]

lemma exchange_identity (hp : ∀ i ∈ F, 0 < P.a i) (ha : a ∉ F) :
    (P.a b+P.level F a)*(1+P.a a*P.recip F) = P.a a+P.a b+P.a a*P.a b*P.recip F := by
  rw [add_mul,level,div_mul_cancel₀ _ (P.denominator_pos hp ha).ne']
  ring

/-- The normalized cross coefficient is strictly ordered, even when the
lesser of the two augmented parameters is zero or negative. -/
lemma cross_increases (hp : ∀ i ∈ F, 0 < P.a i) (ha : a ∉ F) (hb : b ∉ F) (ha' : 0 < P.a a)
    (h : P.a b < P.a a) (hu : 0 < P.a b+P.level F a) (hv : 0 < P.a a+P.level F b) :
    P.level F b/√(P.a a+P.level F b) < P.level F a/√(P.a b+P.level F a) := by
  have h₁ := P.denominator_pos hp ha
  have h₂ := P.denominator_pos hp hb
  have h₃ := P.reciprocal_nonneg hp
  have hA : 0 < P.level F a := div_pos ha' h₁
  rcases le_or_gt (P.a b) 0 with h₀|h₀
  · exact (div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h₀ h₂.le)
      (Real.sqrt_nonneg _)).trans_lt (div_pos hA (Real.sqrt_pos_of_pos hu))
  have h₄ : (P.a b+P.level F a)*(1+P.a a*P.recip F) =
      (P.a a+P.level F b)*(1+P.a b*P.recip F) := by
    rw [P.exchange_identity hp ha,P.exchange_identity hp hb]; ring
  have h₅ : P.a b^2*(1+P.a a*P.recip F) < P.a a^2*(1+P.a b*P.recip F) := by
    linarith only [mul_pos (sub_pos.mpr h) (show 0 < P.a a+P.a b+P.a a*P.a b*P.recip F by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (div_pos hA (Real.sqrt_pos_of_pos hu)).le
  rw [div_pow,div_pow,Real.sq_sqrt hv.le,Real.sq_sqrt hu.le,div_lt_div_iff₀ hv hu]
  generalize hx : P.a b+P.level F a = x at h₄ hu ⊢
  generalize hy : P.a a+P.level F b = y at h₄ hv ⊢
  rw [level,level]
  field_simp
  linarith only [congrArg (fun z => P.a b^2*(1+P.a a*P.recip F)*z) h₄,
    mul_lt_mul_of_pos_right h₅ (mul_pos hv h₂)]

end PachSelection.FacetSimplex.Parameters
