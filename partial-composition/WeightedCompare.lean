module

public import WeightedGroups
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

variable {N m r : ℕ} {v : Fin N → ℝ}

private def pre (N m : ℕ) := univ.filter (fun i : Fin N => i.val < m)
private def post (N m : ℕ) := univ.filter (fun i : Fin N => m ≤ i.val)

private theorem partition_sum (f : Fin N → ℝ) (r : ℕ) :
    ∑ i ∈ pre N r, f i + ∑ i ∈ post N r, f i = ∑ i, f i := by
  simpa only [pre, post, not_lt] using
    sum_filter_add_sum_filter_not univ (fun i : Fin N => i.val < r) f

private theorem pre_card : (pre N m).card ≤ m := by
  refine le_trans ?_ (card_range m).le
  exact card_le_card_of_injOn Fin.val (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun _ _ _ _ h => Fin.ext h)

private theorem cs (s : Finset (Fin N)) (v : Fin N → ℝ) (h : s.card ≤ m) :
    ∑ i ∈ s, v i ≤ √((m : ℝ) * ∑ i ∈ s, v i ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (sum_nonneg fun _ _ => sq_nonneg _))
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) v

/-- Moving the cutoff left charges the intervening squares to the old prefix. -/
theorem gauge_le_two_mul (pos : ∀ i, 0 ≤ v i) (order : Antitone v) (h : m ≤ r) :
    gauge v m ≤ 2 * gauge v r := by
  let S := (post N m).filter fun i => i.val < r
  let A := ∑ i ∈ pre N r, v i
  let T := ∑ i ∈ post N r, v i ^ 2
  have ha : 0 ≤ A := sum_nonneg fun i _ => pos i
  have ht : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hm : (m : ℝ) ≤ r := Nat.cast_le.mpr h
  have sub : pre N m ⊆ pre N r := fun i hi =>
    mem_filter.mpr ⟨mem_univ i, lt_of_lt_of_le (mem_filter.mp hi).2 h⟩
  have hpre : ∑ i ∈ pre N m, v i ≤ A := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)
  have mid : ∑ i ∈ S, v i ≤ A := sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2⟩) (fun i _ _ => pos i)
  have point (i : Fin N) (hi : i ∈ S) : (m : ℝ) * v i ≤ A := by
    have lo : m ≤ i.val := (mem_filter.mp (mem_filter.mp hi).1).2
    have card : m ≤ (pre N m).card := by
      let f : Fin m → Fin N := fun j => ⟨j.val, by omega⟩
      simpa using (card_le_card_of_injOn (s := univ) (t := pre N m) f
        (fun j _ => mem_filter.mpr ⟨mem_univ _, j.isLt⟩)
        (fun _ _ _ _ eq => Fin.ext (congrArg (fun k : Fin N => k.val) eq)))
    refine le_trans ?_ hpre
    calc
      _ ≤ ((pre N m).card : ℝ) * v i := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (pos i)
      _ = ∑ _j ∈ pre N m, v i := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun j hj => order (show j ≤ i from
        Nat.le_trans (Nat.le_of_lt (mem_filter.mp hj).2) lo)
  have sq : (m : ℝ) * ∑ i ∈ S, v i ^ 2 ≤ A ^ 2 := by
    refine le_trans ?_ (show A * ∑ i ∈ S, v i ≤ A ^ 2 by rw [sq]; exact mul_le_mul_of_nonneg_left mid ha)
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun i hi => by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (point i hi) (pos i)
  have split : ∑ i ∈ post N m, v i ^ 2 = (∑ i ∈ S, v i ^ 2) + T := by
    have eq : ((post N m).filter fun i => ¬ i.val < r) = post N r := by
      ext i; simp only [post, mem_filter, mem_univ, true_and, not_lt]; omega
    rw [← sum_filter_add_sum_filter_not (post N m) (fun i => i.val < r), eq]
  have tail : √((m : ℝ) * ∑ i ∈ post N m, v i ^ 2) ≤ A + √((r : ℝ) * T) := by
    rw [split, mul_add]
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg ha (Real.sqrt_nonneg _), ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ (r : ℝ) * T by positivity),
      mul_le_mul_of_nonneg_right hm ht, mul_nonneg ha (Real.sqrt_nonneg ((r : ℝ) * T))]
  change (∑ i ∈ pre N m, v i) + √((m : ℝ) * ∑ i ∈ post N m, v i ^ 2) ≤ 2 * (A + √((r : ℝ) * T))
  linarith [Real.sqrt_nonneg ((r : ℝ) * T)]

theorem gauge_le_l2 (v : Fin N → ℝ) (m : ℕ) :
    gauge v m ≤ 2 * √(m : ℝ) * √(∑ i, v i ^ 2) := by
  have bound (s : Finset (Fin N)) : √((m : ℝ) * ∑ i ∈ s, v i ^ 2) ≤ √(m : ℝ) * √(∑ i, v i ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  rw [mul_assoc, two_mul]
  exact add_le_add ((cs _ v pre_card).trans (bound _)) (bound (post N m))

theorem sum_le_two_mul_gauge (pos : ∀ i, 0 ≤ v i) (h : N ≤ 2*r) :
    ∑ i, v i ≤ 2 * gauge v r := by
  have card : (post N r).card ≤ r := by
    refine le_trans ?_ (card_range r).le
    refine card_le_card_of_injOn (fun i => i.val - r) ?_ ?_
    · intro i _; exact mem_range.mpr (by change i.val - r < r; omega)
    · intro i hi j hj eq
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      apply Fin.ext; dsimp at eq; omega
  rw [← partition_sum v r]
  have a : 0 ≤ ∑ i ∈ pre N r, v i := sum_nonneg fun i _ => pos i
  exact (add_le_add le_rfl (cs _ v card)).trans
    (le_mul_of_one_le_left (add_nonneg a (Real.sqrt_nonneg _)) (by norm_num : (1 : ℝ) ≤ 2))

/-- A bound at the first nonempty far scale gives square-root decay thereafter. -/
theorem gauge_far_le {B : ℝ} (pos : ∀ i, 0 ≤ v i) (cap : ∀ i, v i ≤ B)
    (hb : 0 ≤ B) (hr : 0 < r) (hm : 0 < m) (base : gauge v r ≤ B * r) :
    gauge v m / m ≤ 4 * B * √((r : ℝ) / m) := by
  have rp : 0 < (r : ℝ) := by positivity
  have mp : 0 < (m : ℝ) := by positivity
  have head : ∑ i ∈ pre N r, v i ^ 2 ≤ (r : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ pre N r, B ^ 2 := sum_le_sum fun i _ => pow_le_pow_left₀ (pos i) (cap i) _
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr pre_card) (sq_nonneg _)
  have tail : ∑ i ∈ post N r, v i ^ 2 ≤ (r : ℝ) * B ^ 2 := by
    have z : 0 ≤ ∑ i ∈ pre N r, v i := sum_nonneg fun i _ => pos i
    have w : √((r : ℝ) * ∑ i ∈ post N r, v i ^ 2) ≤ B * r := (le_add_of_nonneg_left z).trans base
    apply le_of_mul_le_mul_left _ rp
    exact (Real.sqrt_le_iff.mp w).2.trans_eq (by ring)
  have norm : √(∑ i, v i ^ 2) ≤ 2 * B * √(r : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [← partition_sum (fun i => v i ^ 2) r, mul_pow, Real.sq_sqrt rp.le]
    nlinarith [show 0 ≤ (r : ℝ) * B ^ 2 by positivity]
  apply (div_le_iff₀ mp).mpr
  refine (gauge_le_l2 v m).trans ((mul_le_mul_of_nonneg_left norm (by positivity : 0 ≤ 2 * √(m : ℝ))).trans ?_)
  rw [Real.sqrt_div rp.le]
  have sm := Real.sqrt_pos.mpr mp
  apply le_of_eq
  field_simp
  ring_nf
  simp [Real.sq_sqrt mp.le, mul_comm]

#check gauge_le_two_mul
#print axioms gauge_le_two_mul
#check gauge_le_l2
#print axioms gauge_le_l2
#check sum_le_two_mul_gauge
#print axioms sum_le_two_mul_gauge
#check gauge_far_le
#print axioms gauge_far_le
end PartialComposition.Weighted
