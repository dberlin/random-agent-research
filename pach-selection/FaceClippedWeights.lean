module

public import FaceSignedBlocks

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n q : ℕ} {F : FacetWeights n}
local notation "ι" => Fin (n+2)

structure Clipped (F : FacetWeights n) (q : ℕ) where
  scale : ℝ
  pos : 0 < scale
  mass : (∑ i, min 1 (scale*F.w i)) = (q:ℝ)

theorem exists_clipped (F : FacetWeights n) (hq : 0 < q) (hqn : q ≤ n) : Nonempty (Clipped F q) := by
  let c := ∑ i, (F.w i)⁻¹
  have hc : 0 < c := sum_pos (fun i _ => inv_pos.mpr (F.pos i)) univ_nonempty
  let f := fun x : ℝ => ∑ i, min 1 (x*F.w i)
  have h₀ : f 0 = 0 := by simp [f]
  have h₁ : f c = (n:ℝ)+2 := by
    have he (i : ι) : 1 ≤ c*F.w i := by
      rw [← div_le_iff₀ (F.pos i),one_div]
      exact single_le_sum (f := fun j => (F.w j)⁻¹) (fun j _ => (inv_pos.mpr (F.pos j)).le) (mem_univ i)
    have hh (i : ι) : min 1 (c*F.w i) = 1 := min_eq_left (he i)
    simp [f,hh]
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hc.le hf.continuousOn
    (show (q:ℝ) ∈ Set.Icc (f 0) (f c) from ⟨h₀.trans_le (Nat.cast_nonneg _),by
      rw [h₁]; exact_mod_cast (by omega : q ≤ n+2)⟩)
  refine ⟨⟨x,hx.1.lt_of_ne ?_,he⟩⟩
  intro e
  exact (Nat.cast_pos.mpr hq : (0:ℝ) < q).ne (h₀.symm.trans ((congrArg f e).trans he))

namespace Clipped
variable (C : Clipped F q)

def a (i : ι) := C.scale*F.w i
def u (i : ι) := min 1 (C.a i)
def heavy : Finset ι := Finset.univ.filter fun i => 1 ≤ C.a i
def light : Finset ι := C.heavyᶜ

lemma a_pos (i : ι) : 0 < C.a i := mul_pos C.pos (F.pos i)
lemma u_pos (i : ι) : 0 < C.u i := lt_min one_pos (C.a_pos i)
lemma u_sum : (∑ i, C.u i) = q := C.mass
lemma mem_heavy (i : ι) : i ∈ C.heavy ↔ 1 ≤ C.a i := by simp [heavy]
lemma mem_light (i : ι) : i ∈ C.light ↔ C.a i < 1 := by simp [light,C.mem_heavy]
lemma u_heavy {i : ι} (hi : i ∈ C.heavy) : C.u i = 1 := min_eq_left ((C.mem_heavy i).mp hi)
lemma u_light {i : ι} (hi : i ∈ C.light) : C.u i = C.a i := min_eq_right ((C.mem_light i).mp hi).le

lemma split_sum (g : ι → ℝ) : (∑ i ∈ C.heavy, g i)+(∑ i ∈ C.light, g i) = ∑ i, g i :=
  sum_add_sum_compl C.heavy g

lemma mass_split : (C.heavy.card:ℝ)+(∑ i ∈ C.light, C.a i) = q := by
  have hh := (C.split_sum C.u).trans C.u_sum
  rw [sum_congr rfl (fun i hi => C.u_heavy hi),sum_congr rfl (fun i hi => C.u_light hi),
    sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh

lemma heavy_lt (hqn : q ≤ n) : C.heavy.card < q := by
  have hp : (C.heavy.card:ℝ) ≤ q := le_trans (le_add_of_nonneg_right
    (sum_nonneg fun i (_ : i ∈ C.light) => (C.a_pos i).le)) C.mass_split.le
  have hn : C.heavy.card ≤ q := by exact_mod_cast hp
  have hl : C.light.Nonempty := by
    rw [← card_pos,light,card_compl,Fintype.card_fin]; omega
  have ht := (lt_add_of_pos_right (C.heavy.card:ℝ) (sum_pos (fun i _ => C.a_pos i) hl)).trans_eq C.mass_split
  exact_mod_cast ht

lemma light_mass (hqn : q ≤ n) : (∑ i ∈ C.light, C.a i) = ((q-C.heavy.card:ℕ):ℝ) := by
  rw [Nat.cast_sub (C.heavy_lt hqn).le]
  linarith only [C.mass_split]

lemma eigen (i : ι) : (∑ j, F.signedEntry i j*C.a j) = C.a i := by
  rw [← sum_erase_add _ _ (mem_univ i),show F.signedEntry i i = 0 by simp [signedEntry],zero_mul,add_zero]
  change _ = C.scale*F.w i
  rw [← F.dependence i,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [signedEntry,ite_eq_right (ne_of_mem_erase hj).symm,a]; ring

end Clipped
end PachSelection.FacetWeights
