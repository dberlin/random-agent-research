module

public import PachRefineMomentFloor
public import PachRefineMomentCeiling

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]
  {Q : ∀ i, κ i → Mat d} {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ}
  {x f l τ : ℝ} {H T M : Fin d → Mat d} {P : Fin d → Map d}

lemma Lists.ceiling (h : Lists Q y L (exp (-x))) (hd : 0 < d) (w : Window y x f l)
    (metric : ∀ i, BodyMetric (body y i) (exp (-x)) τ (H i) (T i) (M i) (P i))
    {I : Finset (Fin d)} {Y : Fin d → Space d} (pick : chosen y I Y) (pos : 0 < (gramOn Y I).det)
    (tiny : 10*exp (-x)^2 < 1) : potential P Y I ≤ 36*(d:ℝ)^2 := by
  have one (i) : log (jac (P i) Y I) ≤ 4*d-2*d*log (radius y (exp (-x)) i) :=
    jac_ceiling hd Y I (P i) pos (h.chosen_upper pick) (metric i).dual.large (body_compact y i)
      ⟨0,h.body_zero tiny i⟩ (h.body_unit i) w.xp.le (metric i).image
  refine (sum_le_sum (s := univ) fun i _ => one i).trans ?_
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left w.lower_log (Nat.cast_nonneg (α := ℝ) d)]

lemma growth_bound {p j : ℕ} {cost b h s : ℝ} (hd : 0 < d) (small : p ≤ d)
    (hx : 16 ≤ x) (gap : 1/8 ≤ b-h-s/2)
    (lower : (d:ℝ)*(-3*p) + j*(d*log (exp (-s*x)/2)-(-2*d*(b-h)*x)) ≤ cost)
    (upper : cost ≤ 36*(d:ℝ)^2) : x*j ≤ 312*d := by
  rw [log_div (exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),log_exp] at lower
  have jp : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have price : x/8 ≤ -s*x-log 2+2*(b-h)*x := by
    linarith only [hx,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      mul_le_mul_of_nonneg_right gap (show 0 ≤ x by linarith only [hx])]
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have p' : (p:ℝ) ≤ d := Nat.cast_le.mpr small
  apply le_of_mul_le_mul_left _ dp
  linarith only [lower,upper,mul_le_mul_of_nonneg_left price (mul_nonneg dp.le jp),
    mul_le_mul_of_nonneg_left p' dp.le]

lemma Lists.extended (h : Lists Q y L (exp (-x))) (hd : 0 < d) (w : Window y x f l)
    (metric : ∀ i, BodyMetric (body y i) (exp (-x)) τ (H i) (T i) (M i) (P i))
    {b a s : ℝ} (hx : 16 ≤ x) (gap : 1/8 ≤ b-a-s/2)
    (tiny : 20*exp (-x) ≤ 1) (cheap : 10*exp (-x)^2 ≤ exp (-s*x)/2)
    (S : Finset (Fin d)) (small : 2*S.card ≤ d) :
    ∃ J I : Finset (Fin d), ∃ Y : Fin d → Space d,
      S ⊆ J ∧ I ⊆ J ∧ chosen y I Y ∧ 0 < (gramOn Y I).det ∧
      x*(J.card-I.card:ℕ) ≤ 3*S.card ∧ x*(J.card-S.card:ℕ) ≤ 312*d ∧
      (d:ℝ)*(-3*S.card) + (J.card-S.card:ℕ)*(d*log (exp (-s*x)/2)-(-2*d*(b-a)*x)) ≤ potential P Y I ∧
      stopped (average Q L) T (-2*d*(b-a)*x) (d*exp (-s*x)+J.card) J := by
  obtain ⟨I,sub,Y,pick,miss,pos,price⟩ := h.seed_potential w.xp.le rfl tiny hd S small P
    (fun i => (metric i).dual.large)
  obtain ⟨J,I',Y',sj,_,ij,loss,sel,det,paid,stop⟩ := h.extend (fun i => (metric i).dual)
    (exp_pos _) cheap (-2*d*(b-a)*x) S I sub Y pick pos
  have low := (add_le_add price le_rfl).trans paid
  have t : 10*exp (-x)^2 < 1 := by nlinarith only [tiny,exp_pos (-x)]
  refine ⟨J,I',Y',sj,ij,sel,det,?_,?_,low,stop⟩
  · rwa [loss]
  exact growth_bound hd (by omega) hx gap low (h.ceiling hd w metric sel det t)

end PachSelection.Refine
