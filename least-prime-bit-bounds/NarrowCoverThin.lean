module
public import NarrowCoverPaint

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow.Cover
open Real Finset GrowingBudget AdaptiveDivisorBounds
open scoped Classical
variable {A k m r w i l : ℕ}

/-- Since t ≤ 3s and s₀ ≤ s, this stronger threshold depends only on the stem.
One eighth of the exponent pays for the error set on the opposite foot. -/
def threshold (A m k t : ℕ) :=
  (2:ℝ)^t * exp (-(7*size A m k/8 + (t:ℝ)/24)*log 2/1024)
lemma threshold_pos (A m k t : ℕ) : 0 < threshold A m k t := by unfold threshold; positivity
lemma threshold_le {t s : ℕ} (hs : size A m k ≤ (s:ℝ)) (ht : t ≤ 3*s) :
    (2:ℝ)^t * (2:ℝ)^(-(s:ℝ)/1024) ≤ threshold A m k t := by
  unfold threshold; apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),exp_le_exp]
  have ht' : (t:ℝ) ≤ 3*s := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_right (show 7*size A m k/8 + (t:ℝ)/24 ≤ s by linarith)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

def costRate (A k : ℕ) := 4*(k:ℝ)^2 * (-log (rate A k))
lemma cost_exp (hk : 8 ≤ k) : exp (-costRate A k) = unit A k ^ 2 := by
  unfold costRate unit
  rw [← exp_log (show 0 < (rate A k)^(2*k^2) by exact pow_pos (rate_positive hk) _), ← exp_nat_mul,log_pow]
  congr 1; push_cast; ring

lemma payment (hA : 100 ≤ A) (hk : 8 ≤ k) {a e : ℕ}
    (he : (e:ℝ) ≤ 2048*k*step A k*a) :
    exp (7*size A m k*log 2/8192) ≤ (2:ℝ)^a * (exp (-costRate A k) ^ e / threshold A m k a) := by
  have hq := rate_positive (A:=A) hk
  have hn : 0 ≤ costRate A k := mul_nonneg (by positivity)
    (neg_nonneg.mpr (log_nonpos hq.le (by linarith [rate_tiny hA hk])))
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have ha : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  have hl : -log (rate A k) ≤ 6*A*k := by
    unfold rate
    rw [log_div (by norm_num) (by positivity),log_one,log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (show (0:ℝ) < k by linarith),
      le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) k) ha,
      mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_le])
        (Nat.cast_nonneg (α:=ℝ) A),le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) A) hk']
  have hu : costRate A k * (e:ℝ) ≤ (a:ℝ)/65536 := by
    apply (mul_le_mul_of_nonneg_left he hn).trans
    unfold costRate
    have hp := step_pos (A:=A) hk
    have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*(k:ℝ)^2*(2048*k*step A k*a) by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right (step_budget hA hk) (Nat.cast_nonneg (α:=ℝ) a),Nat.cast_nonneg (α:=ℝ) a]
  unfold threshold
  rw [← mul_div_assoc,mul_div_mul_left _ _ (by positivity : (2:ℝ)^a ≠ 0),← exp_nat_mul,← exp_sub,exp_le_exp]
  linarith only [hu,mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) a),Nat.cast_nonneg (α:=ℝ) a]

variable (F : Forest m r w) {c : Paint r} {b : Bool}
def Thin (A k : ℕ) (c : Paint r) (b : Bool) (x : Input m) :=
  ((F.leg c b x).card:ℝ) < threshold A m k (F.core c b x).card

lemma fiber_bound (X : Finset (Input m)) (hX : ∀ x ∈ X, F.Pass x ∧ Thin F A k c b x)
    (z : Input m) (E : Finset (Fin m)) :
    let Y := X.filter fun x => stem (F.core c b x) x z ∧ F.errors c (!b) x l = E
    (Y.card:ℝ) ≤ threshold A m k (F.core c b z).card := by
  intro Y
  rcases Y.eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,card_empty,Nat.cast_zero]; exact (threshold_pos _ _ _ _).le
  have hs (y) (hy : y ∈ Y) := (mem_filter.mp hy).2.1
  have cz (y) (hy : y ∈ Y) := F.core_eq (hs y hy)
  have agree (y) (hy : y ∈ Y) : stem (F.core c b x) x y := by
    intro j hj
    have hj' : j ∉ F.core c b y := by rw [← cz y hy,cz x hx]; exact hj
    exact ((hs y hy) j hj').symm.trans (hs x hx j hj)
  have eq (y) (hy : y ∈ Y) : ∀ d, F.core c d y = F.core c d x := by
    intro d
    by_cases e : d = b
    · rw [e]; exact (cz y hy).symm.trans (cz x hx)
    rw [show d = !b by cases d <;> cases b <;> simp_all]
    exact F.decode (agree y hy) ((mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm)
  have sub : F.core c b x ⊆ F.pair c x := by cases b <;> simp [Forest.pair]
  have hcard : Y.card ≤ (F.leg c b x).card := by
    apply card_le_card_of_injOn (restrictBits (F.core c b x))
    · intro y hy
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,(hX y (mem_filter.mp hy).1).1,eq y hy,
        fun j hj => agree y hy j (fun h => hj (sub h))⟩)
    · intro y hy t ht he
      funext j
      by_cases hj : j ∈ F.core c b x
      · exact congrFun he ⟨j,hj⟩
      exact (agree y hy j hj).trans (agree t ht j hj).symm
  rw [cz x hx]
  exact (Nat.cast_le.mpr hcard).trans (hX x (mem_filter.mp hx).1).2.le

def loss (A m k : ℕ) := (2:ℝ)^m * (2:ℝ)^(-3*size A m k/4096)

theorem thin_one (X : Finset (Input m)) (hA : 100 ≤ A) (hk : 8 ≤ k)
    (hX : ∀ x ∈ X, F.Pass x ∧ Thin F A k c b x ∧ Dominant (F.deg x) A k i l ∧
      ∀ d, Good F A k i l c x d) : (X.card:ℝ) ≤ loss A m k := by
  let C := fun x => F.core c b x
  let E := fun x => F.errors c (!b) x l
  let d := exp (-costRate A k)
  let cost := fun x => d^(E x).card / threshold A m k (C x).card
  have dp : 0 < d := exp_pos _
  have lo (x) (hx : x ∈ X) : exp (7*size A m k*log 2/8192) ≤
      ∑ z : Input m, if stem (C x) x z then cost x else 0 := by
    obtain ⟨_,_,h,hc⟩ := hX x hx
    obtain ⟨_,_,he⟩ := sizes F hA hk h hc b
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply (payment hA hk he).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast stem_count (C x) x)
      (div_nonneg (pow_nonneg dp.le _) (threshold_pos _ _ _ _).le)
  have hi (z : Input m) : (∑ x ∈ X, if stem (C x) x z then cost x else 0) ≤ (1+d)^m := by
    rw [← sum_filter,← sum_fiberwise _ E]
    have power : ∑ u : Finset (Fin m), d^u.card = (1+d)^m := by
      simpa using (prod_one_add (f:=fun _ : Fin m => d) univ).symm
    rw [← power]
    apply sum_le_sum; intro u _
    rw [filter_filter]
    let Y := X.filter fun x => stem (C x) x z ∧ E x = u
    have eq (x) (hx : x ∈ Y) : cost x = d^u.card / threshold A m k (C z).card := by
      unfold cost; rw [(mem_filter.mp hx).2.2]
      have h : C z = C x := F.core_eq (mem_filter.mp hx).2.1
      rw [h]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (threshold_pos _ _ _ _)]
    rw [mul_comm (d^u.card)]
    exact mul_le_mul_of_nonneg_right (fiber_bound F (c:=c) (b:=b) (l:=l) (A:=A) (k:=k) X
      (fun x hx => ⟨(hX x hx).1,(hX x hx).2.1⟩) z u) (pow_nonneg dp.le _)
  have main := sum_le_sum lo
  rw [sum_const,nsmul_eq_mul,sum_comm] at main
  have up := main.trans (sum_le_sum (fun z _ => hi z))
  rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card (Input m) = 2^m by simp [Input],Nat.cast_pow,Nat.cast_ofNat] at up
  apply le_of_mul_le_mul_right _ (exp_pos (7*size A m k*log 2/8192))
  apply up.trans
  unfold loss
  rw [mul_assoc,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_left₀ (by positivity) (show 1+d ≤ exp d by linarith [add_one_le_exp d]) m).trans
  rw [← exp_nat_mul,exp_le_exp]
  unfold d
  rw [cost_exp hk]
  change (m:ℝ)*unit A k^2 ≤ log 2 * (-3*(m*unit A k/2)/4096) + 7*(m*unit A k/2)*log 2/8192
  have hn : 0 ≤ (m:ℝ)*unit A k := mul_nonneg (by positivity) (unit_pos hk).le
  linarith only [mul_le_mul_of_nonneg_left (unit_tiny hA hk) hn,
    mul_le_mul_of_nonneg_left half_le_log_two hn,hn]

theorem thin_bound (X : Finset (Input m)) (hA : 100 ≤ A) (hk : 8 ≤ k)
    (hX : ∀ x ∈ X, F.Pass x ∧ Thin F A k c b x ∧ Retained F A k i c x) :
    (X.card:ℝ) ≤ k*loss A m k := by
  let S := fun l => X.filter fun x => Dominant (F.deg x) A k i l ∧ ∀ d, Good F A k i l c x d
  have sub : X ⊆ (range k).biUnion S := by
    intro x hx
    obtain ⟨l,h,hg⟩ := (hX x hx).2.2
    exact mem_biUnion.mpr ⟨l,mem_range.mpr h.small,mem_filter.mpr ⟨hx,h,hg⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply le_trans (b:=∑ _ ∈ range k, loss A m k) _ (by simp)
  apply sum_le_sum; intro l _
  apply thin_one F (c:=c) (b:=b) (i:=i) (l:=l) _ hA hk
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  exact ⟨(hX x hx).1,(hX x hx).2.1,h⟩

end LeastPrimeBitBounds.Narrow.Cover
