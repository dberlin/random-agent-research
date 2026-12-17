module
public import AdaptiveRectangles
@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset GrowingBudget Real
open scoped Classical
variable {m r w k l : ℕ}

lemma log_q (hk : 8 ≤ k) : -log (q k) ≤ 11*k := by
  have hp : 0 < k := by omega
  have h : (8:ℝ) ≤ k := by exact_mod_cast hk
  unfold q
  rw [log_div (by norm_num) (by positivity),log_one,log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith [log_two_le,log_le_sub_one_of_pos (show (0:ℝ) < k by positivity)]

def penalty (k : ℕ) := 4*(k:ℝ)^2 * (-log (q k))
lemma penalty_exp (hk : 8 ≤ k) : exp (-penalty k) = unitRate k ^ 2 := by
  unfold penalty unitRate
  rw [← exp_log (show 0 < (q k)^(2*k^2) by exact pow_pos (q_pos hk) _), ← exp_nat_mul,log_pow]
  congr 1; push_cast; ring

lemma charge (hk : 8 ≤ k) {a e : ℕ} (ha : s0 m k ≤ (a:ℝ))
    (he : (e:ℝ) ≤ 2048*k*q k*a) :
    exp (s0 m k / 1024) ≤ (2:ℝ)^a * (exp (-penalty k) ^ e / side a) := by
  have hq := q_pos hk
  have hn : 0 ≤ penalty k := mul_nonneg (by positivity) (neg_nonneg.mpr (log_nonpos hq.le (q_le hk)))
  have hu : penalty k * (e:ℝ) ≤ (a:ℝ)/4096 := by
    apply (mul_le_mul_of_nonneg_left he hn).trans
    unfold penalty
    have hh := mul_le_mul_of_nonneg_left (log_q hk)
      (show 0 ≤ 4*(k:ℝ)^2*(2048*k*q k*a) by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right (q_small hk).le (Nat.cast_nonneg (α:=ℝ) a),Nat.cast_nonneg (α:=ℝ) a]
  have eq : (2:ℝ)^a = exp (a*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  unfold side
  rw [eq,← exp_nat_mul,← exp_sub,← exp_add,exp_le_exp]
  linarith only [hu,ha,mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) a),Nat.cast_nonneg (α:=ℝ) a]

namespace Forest
variable (F : Forest m r w) {c : Paint r} {b : Bool}

def Thin (c : Paint r) (b : Bool) (x : Input m) :=
  ((F.leg c b x).card:ℝ) < side (F.core c b x).card

lemma fiber_bound (X : Finset (Input m)) (hX : ∀ x ∈ X, F.Pass x ∧ F.Thin c b x)
    (z : Input m) (E : Finset (Fin m)) :
    let Y := X.filter fun x => stem (F.core c b x) x z ∧ F.errors c (!b) x l = E
    (Y.card:ℝ) ≤ side (F.core c b z).card := by
  intro Y
  rcases Y.eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,card_empty,Nat.cast_zero]; exact (exp_pos _).le
  have hs (y) (hy : y ∈ Y) := (mem_filter.mp hy).2.1
  have cz (y) (hy : y ∈ Y) := F.core_eq (hs y hy)
  have agree (y) (hy : y ∈ Y) : stem (F.core c b x) x y := by
    intro i hi
    have hi' : i ∉ F.core c b y := by rw [← cz y hy,cz x hx]; exact hi
    exact ((hs y hy) i hi').symm.trans (hs x hx i hi)
  have eq (y) (hy : y ∈ Y) : ∀ d, F.core c d y = F.core c d x := by
    intro d
    by_cases e : d = b
    · rw [e]; exact (cz y hy).symm.trans (cz x hx)
    rw [show d = !b by cases d <;> cases b <;> simp_all]
    exact F.decode (agree y hy) ((mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm)
  have sub : F.core c b x ⊆ F.pair c x := by cases b <;> simp [pair]
  have hcard : Y.card ≤ (F.leg c b x).card := by
    apply card_le_card_of_injOn (restrictBits (F.core c b x))
    · intro y hy
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,(hX y (mem_filter.mp hy).1).1,eq y hy,
        fun i hi => agree y hy i (fun h => hi (sub h))⟩)
    · intro y hy t ht he
      funext i
      by_cases hi : i ∈ F.core c b x
      · exact congrFun he ⟨i,hi⟩
      exact (agree y hy i hi).trans (agree t ht i hi).symm
  rw [cz x hx]
  exact (Nat.cast_le.mpr hcard).trans (hX x (mem_filter.mp hx).1).2.le

theorem thin_bound (X : Finset (Input m)) (hk : 8 ≤ k)
    (hX : ∀ x ∈ X, F.Pass x ∧ F.Thin c b x ∧ Peak (F.deg x) k l ∧ F.Regular k l c x) :
    (X.card:ℝ) ≤ (2:ℝ)^m * exp (-(s0 m k / 2048)) := by
  let A := fun x => F.core c b x
  let E := fun x => F.errors c (!b) x l
  let d := exp (-penalty k)
  let cost := fun x => d^(E x).card / side (A x).card
  have dp : 0 < d := exp_pos _
  have lo (x) (hx : x ∈ X) : exp (s0 m k / 1024) ≤
      ∑ z : Input m, if stem (A x) x z then cost x else 0 := by
    obtain ⟨_,_,h,hc⟩ := hX x hx
    obtain ⟨ha,_,he⟩ := F.sizes hk h hc b
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply (charge hk (show s0 m k ≤ ((A x).card:ℝ) by unfold s0; linarith only [ha,h.large]) he).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast stem_count (A x) x)
      (div_nonneg (pow_nonneg dp.le _) (exp_pos _).le)
  have hi (z : Input m) : (∑ x ∈ X, if stem (A x) x z then cost x else 0) ≤ (1+d)^m := by
    rw [← sum_filter,← sum_fiberwise _ E]
    have power : ∑ u : Finset (Fin m), d^u.card = (1+d)^m := by
      simpa using (prod_one_add (f:=fun _ : Fin m => d) univ).symm
    rw [← power]
    apply sum_le_sum; intro u _
    rw [filter_filter]
    let Y := X.filter fun x => stem (A x) x z ∧ E x = u
    have eq (x) (hx : x ∈ Y) : cost x = d^u.card / side (A z).card := by
      unfold cost; rw [(mem_filter.mp hx).2.2]
      have h : A z = A x := F.core_eq (mem_filter.mp hx).2.1
      rw [h]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,← mul_div_assoc,
      div_le_iff₀ (show 0 < side (A z).card from exp_pos _)]
    rw [mul_comm (d^u.card)]
    exact mul_le_mul_of_nonneg_right (F.fiber_bound (c:=c) (b:=b) (l:=l) X
      (fun x hx => ⟨(hX x hx).1,(hX x hx).2.1⟩) z u) (pow_nonneg dp.le _)
  have main := sum_le_sum lo
  rw [sum_const,nsmul_eq_mul,sum_comm] at main
  have up := main.trans (sum_le_sum (fun z _ => hi z))
  rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card (Input m) = 2^m by simp [Input],Nat.cast_pow,Nat.cast_ofNat] at up
  apply le_of_mul_le_mul_right _ (exp_pos (s0 m k / 1024))
  apply up.trans
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_left₀ (by positivity) (show 1+d ≤ exp d by linarith [add_one_le_exp d]) m).trans
  rw [← exp_nat_mul,exp_le_exp]
  unfold d s0
  rw [penalty_exp hk]
  have le := (rate_le hk).trans (q_tiny hk)
  linarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ (m:ℝ)*unitRate k from mul_nonneg (by positivity) (rate_pos hk).le),
    show 0 ≤ (m:ℝ)*unitRate k from mul_nonneg (by positivity) (rate_pos hk).le]
end Forest
end AdaptiveDivisorBounds
