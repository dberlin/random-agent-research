module

public import FaceClippedWeights

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights.Clipped
open Finset
variable {n q : ℕ} {F : FacetWeights n} (C : Clipped F q)
local notation "ι" => Fin (n+2)

def fraction (n q : ℕ) : ℝ := (q:ℝ)/((n:ℝ)+2)
def spread := ∑ i ∈ C.light, (C.a i-fraction n q)^2
def cost := (C.heavy.card:ℝ)+C.spread
def base := (C.heavy.card:ℝ)+∑ i ∈ C.light, C.a i^2

lemma spread_nonneg : 0 ≤ C.spread := sum_nonneg fun _ _ => sq_nonneg _

lemma fraction_gap (hqn : q ≤ n) : (q:ℝ)*(q-1)*s n ≤ (q:ℝ)*fraction n q := by
  have hh : (q:ℝ) ≤ n := by exact_mod_cast hqn
  rw [s,fraction,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  field_simp
  linarith only [hh]

theorem base_eq : C.base = (q:ℝ)*fraction n q+(1-fraction n q)^2*C.heavy.card+C.spread := by
  let d := fraction n q
  have he : C.spread = (∑ i ∈ C.light, C.a i^2) - 2*d*(∑ i ∈ C.light, C.a i) + C.light.card*d^2 := by
    have he' (i : ι) : (C.a i-d)^2 = C.a i^2-2*d*C.a i+d^2 := by ring
    change (∑ i ∈ C.light, (C.a i-d)^2) = _
    simp only [he',sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have hc : (C.heavy.card:ℝ)+C.light.card = (n:ℝ)+2 := by
    have h₀ : C.heavy.card+C.light.card = n+2 := by
      rw [light,card_compl,Fintype.card_fin]
      have h := card_le_univ C.heavy
      rw [Fintype.card_fin] at h
      omega
    exact_mod_cast h₀
  have hδ : ((n:ℝ)+2)*d = q := mul_div_cancel₀ _ (by positivity)
  rw [he,base]
  change _ = (q:ℝ)*d+(1-d)^2*C.heavy.card+_
  linarith only [congrArg (fun x => x*d^2) hc,congrArg (fun x => x*d) C.mass_split,
    congrArg (fun x => x*d) hδ]

theorem base_gain (hqn : q ≤ n) (hd : fraction n q ≤ 0.0005) :
    (q:ℝ)*(q-1)*s n + 0.999*C.cost ≤ C.base := by
  rw [C.base_eq,cost]
  have hh : 0.999 ≤ (1-fraction n q)^2 := by linarith only [hd,sq_nonneg (fraction n q)]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg C.heavy.card),C.spread_nonneg,fraction_gap hqn]

lemma scale_eq (he : C.heavy = ∅) : C.scale = q := by
  have hh := C.mass_split
  rw [light,he,card_empty,Nat.cast_zero,zero_add,compl_empty] at hh
  simp only [a,← mul_sum,F.mass,mul_one] at hh
  exact hh

theorem cost_floor (hd : fraction n q ≤ 0.0004) (hw : ∃ i, 0.001 < (q:ℝ)*F.w i) :
    0.00000036 ≤ C.cost := by
  rcases eq_empty_or_nonempty C.heavy with he|he
  · obtain ⟨i,hi⟩ := hw
    have ha : 0.0006 ≤ C.a i-fraction n q := by rw [a,C.scale_eq he]; linarith only [hi,hd]
    have hm : i ∈ C.light := by simp [light,he]
    have hs : (C.a i-fraction n q)^2 ≤ C.spread := single_le_sum
      (f := fun j => (C.a j-fraction n q)^2) (fun _ _ => sq_nonneg _) hm
    rw [cost,he,card_empty,Nat.cast_zero,zero_add]
    linarith only [hs,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.0006) ha 2]
  have hp : (1:ℝ) ≤ C.heavy.card := by exact_mod_cast card_pos.mpr he
  rw [cost]; linarith only [hp,C.spread_nonneg]

end PachSelection.FacetWeights.Clipped
