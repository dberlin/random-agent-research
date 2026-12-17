module
public import FrequencyCount
public import TwoWindows
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit cost of the partition, prescribed prime, and density factors. -/
@[expose] public section
noncomputable section
namespace GrowingBudget.FreqModel
open Real Finset

private theorem overhead {m d J l : ℕ} (hd : 21 ≤ d) (hdm : d ≤ m) (hlm : l ≤ m)
    (hdens : 2^(d-1) ≤ 3*d*J) :
    ((l:ℝ)^l * (2^d:ℝ)^l) * (m^3:ℝ)^l ≤ exp (6*l*log m) * (J:ℝ)^l := by
  have hm : (21:ℝ) ≤ m := by exact_mod_cast (hd.trans hdm)
  have hd' : (d:ℝ) ≤ m := by exact_mod_cast hdm
  have hl' : (l:ℝ) ≤ m := by exact_mod_cast hlm
  have bound : (2:ℝ)^d ≤ 6*d*J := by
    have e : (2:ℝ)^(d-1) ≤ 3*d*J := by exact_mod_cast hdens
    calc
      _ = (2:ℝ)^(d-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ _ := by linarith
  have e : exp (6*l*log m) = ((m:ℝ)^3 * (m:ℝ)^3)^l := by
    rw [show (6:ℝ)*l*log m = l * ((3:ℕ)*log (m:ℝ)+(3:ℕ)*log (m:ℝ)) by push_cast; ring,
      exp_nat_mul, exp_add, exp_nat_mul, exp_log (by linarith)]
  rw [e, ← mul_pow, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (m:ℝ)*(m*m*J)*m^3 := by gcongr; exact bound.trans (by gcongr; linarith)
    _ = _ := by ring

theorem numerical {m d J t h b : ℕ} (hd : 21 ≤ d) (hdm : d ≤ m) (hlm : 4*t*h ≤ m)
    (ht : 0 < t) (hh : 0 < h) (hdens : 2^(d-1) ≤ 3*d*J) :
    let l := 4*t*h
    ((l:ℝ)^l * (2^d:ℝ)^l * exp ((2*(t:ℝ)*h-(h:ℝ)*b/8)*log 2) +
       (16*2^b + 2*2^b*(m:ℝ)) * ((l:ℝ)^l*l*(2^d:ℝ)^(l-1))) / (J:ℝ)^l ≤
      exp (24*t*h*log m) * (exp (-(h*(b:ℝ)/8*log 2)) + exp (((b:ℝ)-d)*log 2)) := by
  intro l
  have hl : 0 < l := by unfold l; positivity
  have hm : (21:ℝ) ≤ m := by exact_mod_cast (hd.trans hdm)
  have hl' : (l:ℝ) ≤ m := by exact_mod_cast hlm
  have hj : 0 < J := Nat.pos_of_ne_zero fun e => by simp [e] at hdens
  have H := overhead hd hdm hlm hdens
  rw [show (6:ℝ)*l*log m = 24*t*h*log m by unfold l; push_cast; ring] at H
  have hm3 : (m:ℝ) ≤ m^3 := le_self_pow₀ (by linarith) (by decide)
  have hpow : (m:ℝ)^3 ≤ (m^3:ℝ)^l := le_self_pow₀ (by linarith) hl.ne'
  have hmul : (16 + 2*(m:ℝ))*l ≤ (m^3:ℝ)^l := by
    refine le_trans ?_ hpow
    calc
      _ ≤ (m:ℝ)^2 * m := by gcongr; nlinarith
      _ = _ := by ring
  have he : exp (2*t*h*log 2) ≤ (m^3:ℝ)^l := by
    rw [show (2:ℝ)*t*h*log 2 = ((2*t*h:ℕ):ℝ)*log 2 by push_cast; ring,
      exp_nat_mul, exp_log (by norm_num)]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2*t*h ≤ l by unfold l; nlinarith)).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  rw [div_le_iff₀ (by positivity), mul_add, add_mul _ _ ((J:ℝ)^l)]
  apply add_le_add
  · rw [sub_mul, sub_eq_add_neg, exp_add, ← mul_assoc, mul_right_comm _ (exp (-_))]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left he (by positivity)).trans H) (exp_pos _).le
  · rw [sub_mul, exp_sub, exp_nat_mul, exp_nat_mul, exp_log (by norm_num)]
    calc
      _ = ((l:ℝ)^l * (2^d:ℝ)^l * ((16+2*(m:ℝ))*l)) * (2^b/2^d) := by
        field_simp
        rw [show ((2:ℝ)^d)^l = (2^d)^(l-1)*2^d by rw [← pow_succ, Nat.sub_add_cancel hl]]
        ring
      _ ≤ (exp (24*t*h*log m) * (J:ℝ)^l) * (2^b/2^d) :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hmul (by positivity)).trans H) (by positivity)
      _ = _ := by ring

section Frequencies
open scoped Classical
variable {t h d m : ℕ} {A B : Finset (Fin m)} {Q : Finset ℕ}

private theorem weight_bounds (A B : Finset (Fin m)) (x : Loc t h → Freq Q) :
    0 ≤ weight A B x ∧ weight A B x ≤ 1 := by
  unfold weight
  have H {I : Type} [Fintype I] (E : Finset (Fin m)) (v : I → ℚ) :
      0 ≤ ∏ i, digitCos E (v i) ∧ (∏ i, digitCos E (v i)) ≤ 1 :=
    ⟨prod_nonneg (fun _ _ => digitCos_nonneg _ _),
      prod_le_one₀ (fun _ _ => digitCos_nonneg _ _) (fun _ _ => digitCos_le_one _ _)⟩
  obtain ⟨ha,ha'⟩ := H A (rowSum x)
  obtain ⟨hb,hb'⟩ := H B (colSum x)
  exact ⟨mul_nonneg ha hb, (mul_le_of_le_one_left hb ha').trans hb'⟩

private theorem nonzero_weight (hp : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ 2^d)
    (ho : ∀ q ∈ Q, Odd q) (hab : A.card ≤ B.card) (hw : 4*(d*(4*t*h)) ≤ m) :
    let l := 4*t*h
    (∑ x ∈ univ.filter (fun x : Loc t h → Freq Q => delta x ≠ 0),
      digitCos (A ∪ B)ᶜ (delta x) * weight A B x) ≤
    16 * 2^B.card * ((l:ℝ)^l*l*(2^d:ℝ)^(l-1)) := by
  intro l
  let Z := (A ∪ B)ᶜ
  let U := univ.filter (fun x : Loc t h → Freq Q => delta x ≠ 0)
  let S := U.image delta
  have hz : m ≤ Z.card + 2*B.card := by
    have := card_compl_add_card (A ∪ B)
    rw [Fintype.card_fin] at this
    have := card_union_le A B
    unfold Z
    omega
  have hs : ∀ v ∈ S, 0 ≤ v ∧ v < 1 ∧ Odd v.den ∧ v.den ≤ 2^(d*l) := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    rw [pow_mul]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _, delta_den hp ho x⟩
  have win : (∑ v ∈ S, digitCos Z v) ≤ 16*2^B.card := two_windows S Z hs hw hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_right win (by positivity))
  rw [← sum_fiberwise_of_maps_to (s := U) (t := S) (g := delta) (fun i hi => mem_image_of_mem _ hi), sum_mul]
  refine sum_le_sum fun v hv => ?_
  have hv' : v ≠ 0 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hx).2
  have hc : ((U.filter fun x => delta x = v).card:ℝ) ≤ (l:ℝ)^l*l*(2^d:ℝ)^(l-1) := by
    have sub : (U.filter fun x => delta x = v) ⊆ univ.filter (fun x => delta x = v) :=
      filter_subset_filter _ (subset_univ _)
    exact_mod_cast (card_le_card sub).trans (delta_count hp hv')
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (digitCos_nonneg _ _))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [(mem_filter.mp hx).2]
  exact mul_le_of_le_one_right (digitCos_nonneg _ _) (weight_bounds A B x).2

theorem split_weight (hp : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ 2^d)
    (ho : ∀ q ∈ Q, Odd q) (hab : A.card ≤ B.card) (hw : 4*(d*(4*t*h)) ≤ m)
    (bad : Finset ℕ) (hb : bad.card ≤ 2*2^B.card*m) :
    let l := 4*t*h
    (∑ x : Loc t h → Freq Q, digitCos (A ∪ B)ᶜ (delta x) * weight A B x) ≤
      (∑ x ∈ univ.filter (fun x : Loc t h → Freq Q =>
          delta x = 0 ∧ ∀ i, (x i).1.val ∉ bad), weight A B x) +
      (16*2^B.card + 2*2^B.card*(m:ℝ)) * ((l:ℝ)^l*l*(2^d:ℝ)^(l-1)) := by
  intro l
  let U := univ.filter (fun x : Loc t h → Freq Q => delta x = 0)
  let V := U.filter (fun x => ¬ ∀ i, (x i).1.val ∉ bad)
  let K := (l:ℝ)^l*l*(2^d:ℝ)^(l-1)
  have hc : (V.card:ℝ) ≤ 2*2^B.card*(m:ℝ) * K := by
    have e : V = univ.filter (fun x : Loc t h → Freq Q => delta x = 0 ∧ ∃ i, (x i).1.val ∈ bad) := by
      ext x
      simp only [V, U, mem_filter, mem_univ, true_and, not_forall, not_not]
    rw [e]
    unfold K
    exact_mod_cast (bad_count hp bad).trans (Nat.mul_le_mul_right _ hb)
  rw [← sum_filter_add_sum_filter_not univ (fun x : Loc t h → Freq Q => delta x = 0),
    add_mul (16*_), add_comm (16*_ * _), ← add_assoc]
  apply add_le_add _ (nonzero_weight hp ho hab hw)
  rw [← sum_filter_add_sum_filter_not U (fun x => ∀ i, (x i).1.val ∉ bad)]
  apply add_le_add
  · unfold U
    rw [filter_filter]
    exact sum_le_sum fun x _ => mul_le_of_le_one_left (weight_bounds A B x).1 (digitCos_le_one _ _)
  · refine le_trans ?_ hc
    calc
      _ ≤ ∑ _x ∈ V, (1:ℝ) := sum_le_sum fun x _ =>
        (mul_le_of_le_one_left (weight_bounds A B x).1 (digitCos_le_one _ _)).trans (weight_bounds A B x).2
      _ = _ := by simp

end Frequencies
end GrowingBudget.FreqModel
