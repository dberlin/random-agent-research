module

public import FaceEdgeBudget

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- In the row regime, it matters that the final set, too, maximizes at
its own cardinality. Take a largest cardinality passing the score bound,
then maximize at that cardinality before applying the extension lemma. -/
lemma terminal_maximum {m : ℝ} (hw : ∀ i, F.w i ≤ m) (hq : 4 ≤ q)
    (he : (q:ℝ)*m ≤ 0.001) (hn : ∃ i j : ι, i ≠ j ∧ F.x i j ≠ s n) :
    ∃ (I : Finset ι) (Z : ℝ), I.card = q ∧ 0 < Z ∧ Z/8 ≤ F.S I ∧
      (∑ i ∈ I, |F.y i|) ≤ 3*Z ∧
      (∀ v : ι → ℝ, (∀ i ∈ I, v i = 1 ∨ v i = -1) → F.signValue (1+5*(q*m)) I v ≤ 4*Z) ∧
      ∀ J : Finset ι, J.card = q → F.score (q/8) J ≤ F.score (q/8) I := by
  let b : ℝ := 1+5*(q*m)
  let C := b*((q:ℝ)-1)+q/8
  let a (I : Finset ι) := C-b*((I.card:ℝ)-1)
  have hm := (F.pos 0).le.trans (hw 0)
  have hq' : 4 ≤ (q:ℝ) := by exact_mod_cast hq
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb' : b ≤ 1.005 := by unfold b; linarith only [he]
  have hc : 0.875*q ≤ C := by
    unfold C; linarith only [hq',mul_le_mul_of_nonneg_right hb (show 0 ≤ (q:ℝ)-1 by linarith)]
  have hc' : C ≤ 1.13*q := by
    unfold C; linarith only [mul_le_mul_of_nonneg_right hb' (show 0 ≤ (q:ℝ)-1 by linarith)]
  have hc₀ : C-b*((q:ℝ)-1) = q/8 := by unfold C; ring
  obtain ⟨P,hp,I,hI,hstart⟩ := F.envelope_exists q b C
  have hP := F.envelope_pos (by omega) hp (by linarith only [hq',hc]) hn
  let Good (J : Finset ι) := J.card ≤ q ∧ (1-28*(J.card:ℝ)*m)*P ≤ F.score (a J) J
  have hgood : Good I := by
    refine ⟨hI,?_⟩
    change F.score (a I) I = P at hstart
    rw [hstart]; linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg I.card) hm) hP.le]
  classical
  obtain ⟨J,hJ,hmax⟩ := exists_max_image (univ.filter Good) Finset.card ⟨I,mem_filter.mpr ⟨mem_univ _,hgood⟩⟩
  obtain ⟨hj,hj'⟩ := (mem_filter.mp hJ).2
  obtain ⟨K,hK,hopt⟩ := exists_max_image (univ.powersetCard J.card) (F.score (a J))
    ⟨J,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have hk := (mem_powersetCard.mp hK).2
  have hscore : (1-28*(K.card:ℝ)*m)*P ≤ F.score (a K) K := by
    rw [show a K = a J by unfold a; rw [hk],hk]
    exact hj'.trans (hopt J (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩))
  have hh : 0.972*P ≤ F.score (a K) K := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hP.le) hscore
    have h' : (K.card:ℝ) ≤ q := by exact_mod_cast hk.le.trans hj
    linarith only [he,mul_le_mul_of_nonneg_right h' hm]
  have hcK : K.card = q := by
    by_contra! hne
    have hmk (W : Finset ι) (hW : W.card = K.card) : F.score (a K) W ≤ F.score (a K) K := by
      rw [show a K = a J by unfold a; rw [hk]]
      exact hopt W (mem_powersetCard.mpr ⟨subset_univ _,hW.trans hk⟩)
    obtain ⟨L,hL,hgain⟩ := F.bounded_extension hw hq he (b := b) rfl hc hc' hc₀ hp hP
      (F.edge_budget hm hq he rfl rfl hp hP) (I := K) (by omega) (by linarith only [hh,hP]) hmk
    have hg : Good L := by
      refine ⟨by omega,?_⟩
      change F.score (a K) K - 28*m*P ≤ F.score (a L) L at hgain
      rw [hL,Nat.cast_succ]
      linarith only [hgain,hscore]
    have hbad := hmax L (mem_filter.mpr ⟨mem_univ _,hg⟩)
    omega
  have ha : a J = q/8 := by unfold a; rw [← hk,hcK,hc₀]
  rw [show a K = a J by unfold a; rw [hk],ha] at hh
  rw [ha] at hopt
  have ht := F.terminal_sign hp hP hc hc' hc₀ hcK hh
  exact ⟨K,F.surplus q P K,hcK,add_pos_of_pos_of_nonneg hP
    (mul_nonneg (Nat.cast_nonneg q) (le_max_left _ _)),ht.1,F.envelope_abs_y (by omega) hp hc hcK.le,
    ht.2,fun W hW => hopt W (mem_powersetCard.mpr ⟨subset_univ _,by omega⟩)⟩

end PachSelection.FacetWeights
