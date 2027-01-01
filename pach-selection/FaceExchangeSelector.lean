module

public import FaceExchangeStep

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- Start at any global maximum, then always replace an extension by an
actual maximum at its new size. The cumulative loss does not exceed 2.8%. -/
theorem exchange_selector {m : ℝ} (hw : ∀ i, F.w i ≤ m) (hq : 4 ≤ q)
    (he : (q:ℝ)*m ≤ 0.001) (hn : ∃ i j : ι, i ≠ j ∧ F.x i j ≠ s n)
    (hA : ∀ b C P : ℝ, b = 1+5*(q*m) → C = b*((q:ℝ)-1)+q/8 →
      F.envelope q b C P → 0 < P → F.EdgeBudget q b C P) :
    ∃ (I : Finset ι) (Z : ℝ), I.card = q ∧ 0 < Z ∧ Z/8 ≤ F.S I ∧
      (∑ i ∈ I, |F.y i|) ≤ 3*Z ∧
      ∀ v : ι → ℝ, (∀ i ∈ I, v i = 1 ∨ v i = -1) →
        F.signValue (1+5*(q*m)) I v ≤ 4*Z := by
  let b : ℝ := 1+5*(q*m)
  let C := b*((q:ℝ)-1)+q/8
  let a (j : ℕ) := C-b*((j:ℝ)-1)
  have hm := (F.pos 0).le.trans (hw 0)
  have hq' : 4 ≤ (q:ℝ) := by exact_mod_cast hq
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb' : b ≤ 1.005 := by unfold b; linarith
  have hc : 0.875*q ≤ C := by
    unfold C; linarith only [hq',mul_le_mul_of_nonneg_right hb (show 0 ≤ (q:ℝ)-1 by linarith)]
  have hc' : C ≤ 1.13*q := by
    unfold C; linarith only [mul_le_mul_of_nonneg_right hb' (show 0 ≤ (q:ℝ)-1 by linarith)]
  have hc₀ : C-b*((q:ℝ)-1) = q/8 := by unfold C; ring
  obtain ⟨P,hp,I,hI,hstart⟩ := F.envelope_exists q b C
  have hP := F.envelope_pos (by omega) hp (by linarith) hn
  have hstep (r : ℕ) (hr : I.card ≤ r) (hrq : r ≤ q) :
      ∃ J : Finset ι, J.card = r ∧ (1-28*(r:ℝ)*m)*P ≤ F.score (a r) J := by
    induction r,hr using Nat.le_induction with
    | base =>
      refine ⟨I,rfl,?_⟩
      change F.score (a I.card) I = P at hstart
      rw [hstart]
      linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg I.card) hm) hP.le]
    | succ r _ ih =>
      obtain ⟨J,hJ,hJ'⟩ := ih (by omega)
      obtain ⟨K,hK,hmax⟩ := exists_max_image (univ.powersetCard r) (F.score (a r))
        (show (univ.powersetCard r : Finset (Finset ι)).Nonempty from
          ⟨J,mem_powersetCard.mpr ⟨subset_univ _,hJ⟩⟩)
      have hk := (mem_powersetCard.mp hK).2
      have h₁ := hJ'.trans (hmax J (mem_powersetCard.mpr ⟨subset_univ _,hJ⟩))
      have h₂ : 0 ≤ F.score (a K.card) K := by
        rw [hk]
        refine le_trans (mul_nonneg ?_ hP.le) h₁
        linarith only [he,mul_le_mul_of_nonneg_right
          (show (r:ℝ) ≤ q by exact_mod_cast (show r ≤ q by omega)) hm]
      have h₃ (L : Finset ι) (hL : L.card = K.card) :
          F.score (a K.card) L ≤ F.score (a K.card) K := by
        rw [hk]; exact hmax L (mem_powersetCard.mpr ⟨subset_univ _,hL.trans hk⟩)
      obtain ⟨L,hL,hl⟩ := F.bounded_extension hw hq he (b := b) rfl hc hc' hc₀ hp hP
        (hA b C P rfl rfl hp hP) (I := K) (by omega) h₂ h₃
      rw [hk] at hL
      change F.score (a K.card) K - 28*m*P ≤ F.score (a L.card) L at hl
      rw [hk,hL] at hl
      refine ⟨L,hL,?_⟩
      rw [Nat.cast_succ]
      linarith only [h₁,hl]
  obtain ⟨J,hJ,hJ'⟩ := hstep q hI le_rfl
  have hf : 0.972*P ≤ F.score (q/8) J := by
    rw [show a q = q/8 from hc₀] at hJ'
    linarith only [hJ',mul_le_mul_of_nonneg_right he hP.le]
  have h := F.terminal_sign hp hP hc hc' hc₀ hJ hf
  refine ⟨J,F.surplus q P J,hJ,?_,h.1,F.envelope_abs_y (by omega) hp hc hJ.le,h.2⟩
  exact add_pos_of_pos_of_nonneg hP (mul_nonneg (Nat.cast_nonneg q) (le_max_left _ _))

end PachSelection.FacetWeights
