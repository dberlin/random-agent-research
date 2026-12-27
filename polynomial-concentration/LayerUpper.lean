module

public import LayerStep

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin RadiusCascade
open scoped BigOperators

variable {I E G : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {P : Cube I → E} {W : Cube I → G}
  {h : ℝ} {d k j s : ℕ}

def translate (P : Cube I → E) (θ : E) (x : Cube I) := P x - θ

omit [DecidableEq I] in
theorem shifted (hp : Poly univ d P) (θ : E) : Poly univ d (translate P θ) := by
  unfold translate
  simp only [sub_eq_add_neg]
  exact hp.add (.const _ _ _)

theorem coeff_pos_level (P : Cube I → E) (θ : E) {S : Finset I} (hs : S.Nonempty) :
    coeff (translate P θ) S = coeff P S := by
  have he : translate P θ = fun x => P x + walsh ∅ x • (-θ) := by funext; simp [translate,walsh,sub_eq_add_neg]
  rw [he,coeff_add,coeff_term,ite_eq_right hs.ne_empty,add_zero]

theorem scale_translated (hp : Poly univ d P) : tail P 0 d ^ 2 = rmsSq P := by
  rw [tail,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have he : rmsSq P = ∑ S, w P S := (RationalWalsh.parseval P).symm
  simp only [L_sq,level,sum_filter,he]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_ite_eq]
  by_cases hs : S.card ≤ d
  · simp [hs]
  simp [w, coeff_degree hp S (lt_of_not_ge hs)]

theorem scale_centered (hp : Poly univ d P) (θ : E) :
    tail (translate P θ) 1 d ^ 2 = rmsSq (translate P (coeff P ∅)) := by
  have he : coeff (translate P (coeff P ∅)) ∅ = 0 := by
    have h : translate P (coeff P ∅) = fun x => P x + walsh ∅ x • (-coeff P ∅) := by
      funext; simp [translate,walsh,sub_eq_add_neg]
    rw [h,coeff_add,coeff_term,ite_eq_left rfl,add_neg_cancel]
  rw [← scale_translated (shifted hp _)]
  unfold tail
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [L_sq,level,sum_filter]
  rw [sum_comm,sum_comm (s := Icc 0 d)]
  apply sum_congr rfl
  intro S _
  rw [sum_ite_eq,sum_ite_eq]
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h,w,he]
  simp [w,coeff_pos_level P θ h, coeff_pos_level P (coeff P ∅) h,show 1 ≤ S.card from card_pos.mpr h]

/-- Retaining the individual layers and their least quarter-mass covers. -/
theorem retained (hp : Poly univ d P) (hd : 0 < d) (θ : E) (hw : Poly univ (k+s) W)
    (hh : 0 ≤ h) (hs : s ≤ d) (hL : 0 < L (translate P θ) s) :
    let F := translate P θ
    prob F h W ≤ 10 ^ 5 * (d : ℝ) ^ 3 * 45 ^ d * Real.sqrt ((k : ℝ) + d) *
      ∑ l ∈ Icc s d, transition d k (L F) s l * direct (L F) (coverSize F) h l := by
  intro F
  exact layers_closed (E := env G F) (fun _ _ => Real.sqrt_nonneg _) hh hs hL
    (fun _ _ _ _ => env_nn ..) (fun _ ht => recurrence G (shifted hp θ) hd (hh.trans_lt ht) k)
    (fun _ ht => (prob_mono F W ht.le).trans (le_env _ _ hw))

variable [Nonempty I]

theorem b_shift (P : Cube I → E) (θ : E) (j : ℕ) : b (translate P θ) j = b P j := by
  have he : site (translate P θ) j = site P j := by
    funext i
    refine sum_congr rfl fun S hS => ?_
    rw [w,coeff_pos_level P θ ⟨i,(mem_filter.mp hS).2.1⟩]; rfl
  rw [b,b,he]

theorem b_zero (P : Cube I → E) : b P 0 = b P 1 := by
  have he : site P 0 = site P 1 := by
    funext i
    unfold site
    congr 1
    ext S
    simp only [mem_filter,mem_univ,true_and,Nat.zero_le,and_true]
    exact ⟨fun hi => ⟨hi,card_pos.mpr ⟨i,hi⟩⟩,And.left⟩
  rw [b,b,he]

/-- Arbitrary target, tail, Hilbert-valued witness and closed radius. `prob`
    uses total division, so the stronger formulation also allows zero weights. -/
theorem upper_layers (hp : Poly univ d P) (hd : 0 < d) (θ : E) (hw : Poly univ k W)
    (hh : 0 ≤ h) (hj : j ≤ d) (hr : 0 < tail (translate P θ) j d) :
    let R := tail (translate P θ) j d
    prob (translate P θ) h W ≤ C d * (((k : ℝ) + 1) ^ (((d : ℝ) - j + 1) / 2) * (b P j / R) +
      ((k : ℝ) + 1) ^ (1 - (j : ℝ) / (2 * d)) * (h / R) ^ (1 / (d : ℝ))) := by
  intro R
  let F := translate P θ
  have he : R^2 = ∑ l ∈ Icc j d, L F l ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hl := actual_load (translate P θ) j d
  rw [b_shift] at hl
  exact upper_closed (E := env G F) hd hj (fun _ _ => Real.sqrt_nonneg _) hr he
    (Real.sqrt_nonneg _) hl hh (prob_nn ..) (fun _ ht => recurrence G (shifted hp θ) hd (hh.trans_lt ht) k)
    (fun _ ht l _ => (prob_mono F W ht.le).trans (le_env _ _ (hw.mono (Nat.le_add_right k l))))

theorem centered_normalization (hp : Poly univ d P) (hd : 0 < d) (θ : E) (hw : Poly univ k W)
    (hh : 0 ≤ h) (hn : rmsSq (translate P (coeff P ∅)) = 1) :
    prob (translate P θ) h W ≤ C d * (((k : ℝ) + 1) ^ ((d : ℝ) / 2) * b P 1 +
      ((k : ℝ) + 1) ^ (1 - 1 / (2 * (d : ℝ))) * h ^ (1 / (d : ℝ))) := by
  have hr : tail (translate P θ) 1 d = 1 := by
    nlinarith [(scale_centered hp θ).trans hn,show 0 ≤ tail (translate P θ) 1 d from Real.sqrt_nonneg _]
  simpa only [hr,Nat.cast_one,sub_add_cancel,div_one] using
    upper_layers hp hd θ hw hh hd (by rw [hr]; exact zero_lt_one)

theorem translated_normalization (hp : Poly univ d P) (hd : 0 < d) (θ : E) (hw : Poly univ k W)
    (hh : 0 ≤ h) (hn : rmsSq (translate P θ) = 1) :
    prob (translate P θ) h W ≤ C d * (((k : ℝ) + 1) ^ (((d : ℝ) + 1) / 2) * b P 1 +
      ((k : ℝ) + 1) * h ^ (1 / (d : ℝ))) := by
  have hr : tail (translate P θ) 0 d = 1 := by
    nlinarith [(scale_translated (shifted hp θ)).trans hn,
      show 0 ≤ tail (translate P θ) 0 d from Real.sqrt_nonneg _]
  simpa only [hr,b_zero,Nat.cast_zero,sub_zero,zero_div,Real.rpow_one,div_one] using
    upper_layers hp hd θ hw hh (Nat.zero_le d) (by rw [hr]; exact zero_lt_one)

omit [Nonempty I] [InnerProductSpace ℝ G] [InnerProductSpace ℝ E] in
theorem constant (a θ : E) (h : ℝ) (hw : W ≠ 0) :
    prob (translate (fun _ => a) θ) h W = if ‖a-θ‖ ≤ h then 1 else 0 := by
  have hn : rmsSq W ≠ 0 := by
    intro he
    rw [rmsSq,Fintype.expect_eq_sum_div_card,div_eq_zero_iff] at he
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun x _ => sq_nonneg ‖W x‖)).mp
      (he.resolve_right (by positivity))
    exact hw (funext fun x => norm_eq_zero.mp (sq_eq_zero_iff.mp (hz x (mem_univ x))))
  apply (div_eq_iff hn).mpr
  rw [rmsSq,mul_expect]
  exact expect_congr rfl fun x _ => mul_comm _ _

end Layer
#check Layer.upper_layers
#check Layer.centered_normalization
#check Layer.translated_normalization
#print axioms Layer.retained
#print axioms Layer.upper_layers
#print axioms Layer.centered_normalization
#print axioms Layer.translated_normalization
#print axioms Layer.constant
#print axioms RadiusCascade.C_bound
