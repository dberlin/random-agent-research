module

public import PachRefineMomentFloor

@[expose] public section
noncomputable section
namespace PachSelection.Refine.Window
open Finset Real
variable {d : ℕ} {κ : Fin d → Type*} {y : ∀ i, κ i → Vec d} {x f l a : ℝ}
  (w : Window y x f l)
include w

lemma nest (af : a ≤ f) : narrow y (exp (-x)) f ⊆ narrow y (exp (-x)) a := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le ?_⟩
  rw [← Real.exp_mul,← Real.exp_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left af (neg_nonpos.mpr w.xp.le))

lemma paid_upper (i) : log (floorRadius y (exp (-x)) f i) ≤ 1 := by
  rw [w.floor_log]
  exact max_le ((w.rad_log i).2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr w.xp.le)))
    (by linarith only [mul_nonneg (by linarith only [w.fp] : 0 ≤ f) w.xp.le])

lemma paid_narrow (af : a ≤ f) {i} (hi : i ∈ narrow y (exp (-x)) a) :
    log (floorRadius y (exp (-x)) f i) ≤ -(a*x) := by
  have r := log_le_log (w.pos i) (mem_filter.mp hi).2.le
  rw [log_rpow (exp_pos _),log_exp] at r
  rw [w.floor_log]
  exact max_le (by linarith only [r]) (by linarith only [mul_le_mul_of_nonneg_right af w.xp.le])

lemma omitted (af : a ≤ f) {I J : Finset (Fin d)}
    (sub : narrow y (exp (-x)) a ⊆ J) (ij : I ⊆ J) :
    paidLog y (exp (-x)) f + a*x*(narrow y (exp (-x)) a).card - J.card - x*(J.card-I.card:ℕ) ≤
      ∑ i ∈ univ \ I, log (radius y (exp (-x)) i) := by
  let E := narrow y (exp (-x)) a
  let p := fun i => log (floorRadius y (exp (-x)) f i)
  let r := fun i => log (radius y (exp (-x)) i)
  have out : (∑ i ∈ univ \ J, p i) = ∑ i ∈ univ \ J, r i := by
    refine sum_congr rfl fun i hi => ?_
    have ge : (exp (-x))^f ≤ radius y (exp (-x)) i := le_of_not_gt fun h =>
      (mem_sdiff.mp hi).2 (sub (w.nest af (mem_filter.mpr ⟨mem_univ _,h⟩)))
    simp only [p,r,floorRadius,max_eq_left ge]
  have old : (∑ i ∈ J, p i) ≤ J.card - a*x*E.card := by
    rw [← sum_sdiff sub]
    have upper := sum_le_sum (s := J \ E) fun i _ => w.paid_upper i
    have lower := sum_le_sum (s := E) fun _ hi => w.paid_narrow af hi
    rw [sum_const,nsmul_eq_mul,mul_one] at upper
    rw [sum_const,nsmul_eq_mul] at lower
    have card : ((J \ E).card:ℝ) ≤ J.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
    exact (add_le_add (upper.trans card) lower).trans_eq (by ring)
  have lost := sum_le_sum (s := J \ I) fun i _ => (w.rad_log i).1
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset ij] at lost
  have total : paidLog y (exp (-x)) f = (∑ i ∈ univ \ J, r i) + ∑ i ∈ J, p i := by
    rw [← out,sum_sdiff (subset_univ J)]; rfl
  have sum : (∑ i ∈ univ \ I, r i) = (∑ i ∈ univ \ J, r i) + ∑ i ∈ J \ I, r i := by
    have all := sum_sdiff (subset_univ I) (f := r)
    have rest := sum_sdiff (subset_univ J) (f := r)
    have diff := sum_sdiff ij (f := r)
    linarith only [all,rest,diff]
  change paidLog y (exp (-x)) f + a*x*E.card - J.card - x*(J.card-I.card:ℕ) ≤ ∑ i ∈ univ \ I, r i
  rw [total,sum]
  change (↑(J.card-I.card):ℝ)* -x ≤ ∑ i ∈ J \ I, r i at lost
  linarith only [old,lost]

end PachSelection.Refine.Window
