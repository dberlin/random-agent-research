module

public import FaceSignSelection

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

def envelope (q : ℕ) (b C P : ℝ) := ∀ I : Finset ι, I.card ≤ q →
  F.score (C-b*((I.card:ℝ)-1)) I ≤ P

def surplus (q : ℕ) (P : ℝ) (I : Finset ι) := P + q * max 0 (-F.Y I)

lemma envelope_exists (q : ℕ) (b C : ℝ) : ∃ P : ℝ, F.envelope q b C P ∧
    ∃ I : Finset ι, I.card ≤ q ∧ F.score (C-b*((I.card:ℝ)-1)) I = P := by
  let J := (univ : Finset (Finset ι)).filter (fun I => I.card ≤ q)
  have hne : J.Nonempty := ⟨∅,by simp [J]⟩
  obtain ⟨I,hI,h⟩ := exists_max_image J (fun I => F.score (C-b*((I.card:ℝ)-1)) I) hne
  exact ⟨_,fun K hK => h K (mem_filter.mpr ⟨mem_univ _,hK⟩),I,(mem_filter.mp hI).2,rfl⟩

variable {b C P : ℝ}
lemma envelope_lower (hq : 2 ≤ q) (hp : F.envelope q b C P) : C*F.U ≤ P := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty F.y
  have hh := hp {i} (by simp; omega)
  rw [F.centered_score] at hh
  rw [show F.U = F.y i from hi]
  simpa [signValue,centeredEdge,Y] using hh

lemma envelope_pos (hq : 2 ≤ q) (hp : F.envelope q b C P) (hc : 0 < C)
    (hn : ∃ i j : ι, i ≠ j ∧ F.x i j ≠ s n) : 0 < P := by
  rcases F.U_nonneg.eq_or_lt with h | h
  · obtain ⟨i,j,hij,he⟩ := F.positive_edge h.symm hn
    have hh := hp {i,j} (by simp [hij]; omega)
    have hz (k : ι) : F.y k = 0 := by simp [y,F.uniform_of_U_zero h.symm]
    have hd (k : ι) : F.H k k = 0 := by simp [H]
    simp only [score,S,Y,sum_insert (show i ∉ ({j} : Finset ι) by simp [hij]),sum_singleton,
      hz,hd,F.H_symm j i] at hh
    linarith only [hh,he]
  · exact (mul_pos hc h).trans_le (F.envelope_lower hq hp)

lemma envelope_sign (hp : F.envelope q b C P) {I : Finset ι} (hi : I.card ≤ q)
    {v : ι → ℝ} (hv : ∀ i ∈ I, v i = 1 ∨ v i = -1) :
    F.signValue b I v + F.score (C-b*((I.card:ℝ)-1)) I + C*F.Y I ≤ 4*P := by
  let J := I.filter (fun i => v i = 1)
  let L := I.filter (fun i => v i ≠ 1)
  have h₁ := hp J ((card_filter_le _ _).trans hi)
  have h₂ := hp L ((card_filter_le _ _).trans hi)
  rw [F.centered_score] at h₁ h₂ ⊢
  have he : F.Y J + F.Y L = F.Y I := sum_filter_add_sum_filter_not I (fun i => v i = 1) F.y
  have hu : F.signValue b I v + F.signValue b I (fun _ => 1) =
      2*(F.signValue b J (fun _ => 1) + F.signValue b L (fun _ => 1)) := F.sign_partition b I hv
  linarith only [h₁,h₂,hu,congrArg (fun z => C*z) he]

lemma envelope_Y (hp : F.envelope q b C P) (hP : 0 ≤ P) (hc : 0.875*q ≤ C)
    {I : Finset ι} (hi : I.card ≤ q) (hf : 0 ≤ F.score (C-b*((I.card:ℝ)-1)) I) :
    q * max 0 (F.Y I) ≤ 5 * P := by
  obtain ⟨v,hv,hs⟩ := F.some_sign b I
  have he := F.envelope_sign hp hi hv
  rcases le_total 0 (F.Y I) with h | h
  · rw [max_eq_right h]
    linarith only [he,hs,hf,hP,mul_le_mul_of_nonneg_right hc h]
  · rw [max_eq_left h,mul_zero]; positivity

lemma envelope_abs_y (hq : 2 ≤ q) (hp : F.envelope q b C P) (hc : 0.875*q ≤ C)
    {I : Finset ι} (hi : I.card ≤ q) :
    (∑ i ∈ I, |F.y i|) ≤ 3 * F.surplus q P I := by
  have h : (∑ i ∈ I, |F.y i|) ≤ ∑ i ∈ I, (2*F.U-F.y i) := by
    refine sum_le_sum fun i _ => abs_le.mpr ?_
    constructor <;> linarith only [F.U_nonneg,F.y_le i]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  have he : (I.card:ℝ)*F.U ≤ (q:ℝ)*F.U := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) F.U_nonneg
  have hu := F.envelope_lower hq hp
  have hy := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega))
    (le_max_left 0 (-F.Y I))
  change _ ≤ (I.card:ℝ)*(2*F.U) - F.Y I at h
  unfold surplus
  linarith only [h,he,hu,hy,le_max_right 0 (-F.Y I),le_max_left 0 (-F.Y I),
    mul_le_mul_of_nonneg_right hc F.U_nonneg,mul_nonneg (Nat.cast_nonneg q) F.U_nonneg]

/-- At the terminal maximum the same surplus pays both the signed
quadratic and the centered area corrections. -/
theorem terminal_sign (hp : F.envelope q b C P) (hP : 0 < P)
    (hc : 0.875*q ≤ C) (hc' : C ≤ 1.13*q) (he : C-b*((q:ℝ)-1) = q/8)
    {I : Finset ι} (hi : I.card = q) (hf : 0.972*P ≤ F.score (q/8) I) :
    F.surplus q P I / 8 ≤ F.S I ∧
    ∀ v : ι → ℝ, (∀ i ∈ I, v i = 1 ∨ v i = -1) → F.signValue b I v ≤ 4*F.surplus q P I := by
  have h₀ : 0 ≤ F.score (C-b*((I.card:ℝ)-1)) I := by rw [hi,he]; linarith
  have h₁ := F.envelope_Y hp hP.le hc hi.le h₀
  constructor
  · unfold score at hf
    unfold surplus
    rcases le_total 0 (F.Y I) with h | h
    · rw [max_eq_right h] at h₁
      rw [max_eq_left (neg_nonpos.mpr h)]; linarith
    · rw [max_eq_right (neg_nonneg.mpr h)]; linarith
  · intro v hv
    have hh := F.envelope_sign hp hi.le hv
    unfold surplus
    have hc₀ : 0 ≤ C := (by positivity : (0:ℝ) ≤ 0.875*q).trans hc
    linarith only [hh,h₀,mul_le_mul_of_nonneg_left (le_max_right 0 (-F.Y I)) hc₀,
      mul_le_mul_of_nonneg_right hc' (le_max_left 0 (-F.Y I)),
      mul_nonneg (Nat.cast_nonneg q) (le_max_left 0 (-F.Y I))]

end PachSelection.FacetWeights
