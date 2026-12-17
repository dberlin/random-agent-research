module
public import NarrowScales

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset GrowingBudget GrowingBudget.FreqModel AdaptiveDivisorBounds
open SieveModel hiding depth
open scoped Classical

variable {A m k : ℕ} {I J : Finset (Fin m)}

def Admissible (A k : ℕ) (I J : Finset (Fin m)) := Disjoint I J ∧
  size A m k ≤ (I.card:ℝ) ∧ I.card ≤ J.card ∧ J.card ≤ 3*I.card ∧
  (J.card:ℝ) ≤ 3*m*(rate A k)^2/2

private lemma small_weight (A : ℕ) (hk : 8 ≤ k) :
    2*exp (-((moments A k:ℝ)*log 2)/512) ≤ (rate A k)^(2*k^2) := by
  have hp := (rate_bounds A hk).1
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_exp]
  have h := moment_log A k
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp] at h
  linarith

/-- Summing the exact weighted powerset generating function avoids rounding the
foot sizes and includes all positions, not just contiguous intervals. -/
theorem simultaneous (hA : 64 ≤ A) (hk : 8 ≤ k)
    (bad : Finset (Fin m) → Finset (Fin m) → Finset (Input m))
    (fixed : ∀ I J, Admissible A k I J → ((bad I J).card:ℝ) ≤
      2^m * exp (-(moments A k:ℝ)*I.card*log 2/16)) :
    ∃ E : Finset (Input m), (E.card:ℝ) ≤ 2^m*(2:ℝ)^(-(moments A k:ℝ)*size A m k/32) ∧
      ∀ I J, Admissible A k I J → bad I J ⊆ E := by
  let P := (univ : Finset (Finset (Fin m) × Finset (Fin m))).filter fun p => Admissible A k p.1 p.2
  let E := P.biUnion fun p => bad p.1 p.2
  let h := moments A k
  let u := exp (-((h:ℝ)*log 2)/512)
  let C := (2:ℝ)^m * exp (-(h:ℝ)*size A m k*log 2/24)
  have hc : 0 ≤ C := by unfold C; positivity
  have hu : 0 < u := exp_pos _
  have hh : (512:ℝ) ≤ h := by exact_mod_cast moments_large hA hk
  refine ⟨E,?_,fun I J f _ hx => mem_biUnion.mpr ⟨(I,J),mem_filter.mpr ⟨mem_univ _,f⟩,hx⟩⟩
  have hb (p) (hp : p ∈ P) : ((bad p.1 p.2).card:ℝ) ≤ C * u^(p.1.card+p.2.card) := by
    obtain ⟨I,J⟩ := p
    have f : Admissible A k I J := (mem_filter.mp hp).2
    apply (fixed I J f).trans
    unfold C u
    rw [mul_assoc ((2:ℝ)^m),← exp_nat_mul,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp,Nat.cast_add]
    have hj : (J.card:ℝ) ≤ 3*I.card := by exact_mod_cast f.2.2.2.1
    change -(h:ℝ)*I.card*log 2/16 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ (h:ℝ)*log 2 by positivity),
      mul_le_mul_of_nonneg_right f.2.1 (show 0 ≤ (h:ℝ)*log 2 by positivity),
      show 0 ≤ (h:ℝ)*I.card*log 2 by positivity]
  calc
    _ ≤ ∑ p ∈ P, ((bad p.1 p.2).card:ℝ) := by unfold E; exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ P, C*u^(p.1.card+p.2.card) := sum_le_sum hb
    _ ≤ ∑ p : Finset (Fin m) × Finset (Fin m), C*u^(p.1.card+p.2.card) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = C*((1+u)^m)^2 := by rw [← mul_sum,Scale.powerset_weight]
    _ ≤ C*((exp u)^m)^2 := by
      have : 1+u ≤ exp u := by linarith [add_one_le_exp u]
      gcongr
    _ ≤ _ := by
      unfold C
      rw [← exp_nat_mul,← exp_nat_mul,mul_assoc,← exp_add,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp]
      have hs : 0 ≤ size A m k := by unfold size rate; positivity
      have h1 : 2*(m:ℝ)*u ≤ 2*size A m k := by
        unfold u size h
        linarith only [mul_le_mul_of_nonneg_left (small_weight A hk) (Nat.cast_nonneg (α:=ℝ) m)]
      push_cast
      change _ ≤ log 2 * (-(h:ℝ)*size A m k/32)
      nlinarith only [h1,hs,mul_le_mul_of_nonneg_right
        (mul_le_mul hh half_le_log_two (by norm_num) (by positivity)) hs]

private lemma foot_scale (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k) (hl : 10^20 ≤ log m)
    (f : Admissible A k I J) :
    10^6 * (log m)^5 ≤ size A m k ∧ 8*(moments A k:ℝ)*I.card ≤ low A m k := by
  obtain ⟨hu,hs,_⟩ := scale_bounds hA hk hm hl
  have h1 : (J.card:ℝ) ≤ 3*m*(rate A k)^2/2 := f.2.2.2.2
  have h2 : (I.card:ℝ) ≤ J.card := by exact_mod_cast f.2.2.1
  constructor
  · apply le_trans _ hs
    rw [show 10 = 5+5 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 5))
      (by positivity)
  · nlinarith only [hu,hl,narrow_low (show 64 ≤ A by omega) hk hm,
      mul_le_mul_of_nonneg_left (h2.trans h1) (Nat.cast_nonneg (α:=ℝ) (moments A k)),
      show 0 ≤ (moments A k:ℝ)*m*(rate A k)^2 by positivity]

private lemma moment_small (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k) (hl : 10^20 ≤ log m)
    (f : Admissible A k I J) :
    (4*moments A k:ℝ)*(m+5)/2^(low A m k) ≤ (1:ℝ)/2^(moments A k*I.card) := by
  have hp : 0 < m := Nat.pos_of_ne_zero fun e => by norm_num [e] at hl
  have hd := (scale_bounds hA hk hm hl).1
  have he := (foot_scale hA hk hm hl f).2
  have hh : 4*(moments A k:ℝ) ≤ m := by
    have ha := (bits_bounds (show 64 ≤ A by omega) hk hm).1
    have hb := (bits_bounds (show 64 ≤ A by omega) hk hm).2
    have hb' : 1 ≤ bits A m k := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at hb; omega
    have hq := Nat.mul_le_mul_right (moments A k) (show 4 ≤ 256*A*bits A m k by nlinarith)
    exact_mod_cast (show 4*moments A k ≤ m by nlinarith only [ha,hq])
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h3 : (4*moments A k:ℝ)*(m+5) ≤ exp (3*log m) := by
    rw [show 3*log m = (3:ℕ)*log m by norm_num,exp_nat_mul,exp_log (by positivity)]
    have hf : (10:ℝ) ≤ m := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<m by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (m:ℝ)+5 by positivity),
      mul_le_mul_of_nonneg_left hf (sq_nonneg (m:ℝ)),mul_le_mul_of_nonneg_left hf
        (Nat.cast_nonneg (α:=ℝ) m),Nat.cast_nonneg (α:=ℝ) m]
  apply (mul_le_mul_of_nonneg_right h3 (by positivity)).trans
  rw [exp_two,exp_two,← exp_add,exp_le_exp,Nat.cast_mul]
  nlinarith only [hd,he,hl,mul_le_mul_of_nonneg_left half_le_log_two
    (Nat.cast_nonneg (α:=ℝ) (low A m k)),mul_le_mul_of_nonneg_left log_two_le
    (show 0 ≤ (moments A k:ℝ)*I.card by positivity)]

private lemma cost_bound (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k) (hl : 10^20 ≤ log m)
    (f : Admissible A k I J) : cost A m k ≤ exp (I.card/2048) := by
  unfold cost
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← exp_add,exp_le_exp]
  have hs := (foot_scale hA hk hm hl f).1
  nlinarith only [hs,f.2.1,show 0 ≤ (log m)^5 by positivity,
    mul_le_mul_of_nonneg_right log_two_le (show 0 ≤ size A m k by unfold size rate;positivity)]

private lemma remainder (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k) (hl : 10^20 ≤ log m)
    (f : Admissible A k I J) :
    2*(cost A m k*((2:ℝ)^(depth A m k))^16)^(4*moments A k) ≤
      (2:ℝ)^m * exp (-(moments A k:ℝ)*I.card*log 2) := by
  have ha : 64 ≤ A := by omega
  have hd : (256:ℝ)*moments A k*depth A m k ≤ m := by
    unfold depth
    exact_mod_cast (show 256*moments A k*(A*bits A m k) ≤ m by
      linarith only [(bits_bounds ha hk hm).1])
  have hi : 8*(moments A k:ℝ)*I.card ≤ depth A m k := by
    refine (foot_scale hA hk hm hl f).2.trans (Nat.cast_le.mpr ?_)
    exact (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hh : (512:ℝ) ≤ moments A k := by exact_mod_cast moments_large ha hk
  have hp : 0 < m := Nat.pos_of_ne_zero fun e => by norm_num [e] at hl
  have hm' : (10:ℝ) ≤ m := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<m by positivity)]
  have hp' : 0 ≤ cost A m k := by unfold cost;positivity
  calc
    _ ≤ (2:ℝ)^1 * (exp (I.card/2048)*((2:ℝ)^(depth A m k))^16)^(4*moments A k) := by
      rw [pow_one]; gcongr; exact cost_bound hA hk hm hl f
    _ ≤ _ := by
      simp only [exp_two,← exp_nat_mul,← exp_add,exp_le_exp]
      push_cast
      nlinarith only [hd,hi,hm',log_two_le,mul_le_mul_of_nonneg_left half_le_log_two
        (Nat.cast_nonneg (α:=ℝ) m),mul_le_mul_of_nonneg_left log_two_le
        (show 0 ≤ (moments A k:ℝ)*depth A m k by positivity),mul_le_mul_of_nonneg_left log_two_le
        (show 0 ≤ (moments A k:ℝ)*I.card by positivity),mul_le_mul_of_nonneg_right hh
        (Nat.cast_nonneg (α:=ℝ) (depth A m k)),Nat.cast_nonneg (α:=ℝ) (depth A m k)]

def RawBound (A k : ℕ) (F : ℕ → ℝ) (I J : Finset (Fin m)) :=
  let h := moments A k
  let C := cost A m k
  (∑ x ∈ range (2*2^m), raw F I J x ^ h) ≤
    (2:ℝ)^(2*(I.card+J.card)*h)*(2*(C*(2^(depth A m k))^16)^(4*h)+
      (8*2^m)*C^(16*h)*((4*h:ℝ)*(m+5)/2^(low A m k)+1/2^(h*I.card)))

private def cutoff (a b : ℕ) := exp ((2*((a:ℝ)+b)-a/16)*log 2)

set_option maxHeartbeats 600000 in
private lemma fixed_trace (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k) (hl : 10^20 ≤ log m)
    (F : ℕ → ℝ) (f : Admissible A k I J) (ht : RawBound A k F I J) :
    ((univ.filter (fun z => cutoff I.card J.card < atSpine F I J z)).card:ℝ) ≤
      2^m * exp (-(moments A k:ℝ)*I.card*log 2/16) := by
  let h := moments A k
  let W := exp (-(h:ℝ)*I.card*log 2)
  let T := exp ((I.card:ℝ)/2048)
  have hh : (512:ℝ) ≤ h := by exact_mod_cast moments_large (show 64 ≤ A by omega) hk
  have hi : (1:ℝ) ≤ I.card := by
    have hs := (scale_bounds hA hk hm hl).2.1
    exact (one_le_pow₀ (show 1 ≤ log m by linarith)).trans (hs.trans f.2.1)
  have hj : (J.card:ℝ) ≤ 3*I.card := by exact_mod_cast f.2.2.2.1
  have he : (1:ℝ)/2^(h*I.card) = W := by
    unfold W; rw [exp_two,one_div,← exp_neg,Nat.cast_mul]; congr 1; ring
  have hu : (4*h:ℝ)*(m+5)/2^(low A m k) ≤ W := (moment_small hA hk hm hl f).trans_eq he
  have hc : cost A m k ≤ T := cost_bound hA hk hm hl f
  have hr : 2*(cost A m k*(2^(depth A m k))^16)^(4*h) ≤ (2:ℝ)^m*W :=
    remainder hA hk hm hl f
  have hp : 0 ≤ cost A m k := by unfold cost;positivity
  have hw : 0 < W := exp_pos _
  have ht' : 1 ≤ T := one_le_exp_iff.mpr (by positivity)
  have ht0 : 0 ≤ T := zero_le_one.trans ht'
  have ht1 : 1 ≤ T^(16*h) := one_le_pow₀ ht'
  have hd : 0 < cutoff I.card J.card := exp_pos _
  let B := univ.filter (fun z => cutoff I.card J.card < atSpine F I J z)
  apply le_of_mul_le_mul_right _ (pow_pos hd h)
  calc
    _ = ∑ _z ∈ B, cutoff I.card J.card ^ h := by simp [B]
    _ ≤ ∑ z ∈ B, atSpine F I J z ^ h := sum_le_sum fun _ hz =>
      pow_le_pow_left₀ hd.le (mem_filter.mp hz).2.le _
    _ ≤ ∑ z, atSpine F I J z ^ h := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => pow_nonneg (trace4_nonneg _) _
    _ ≤ _ := full_to_spine F f.1 h
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ (2:ℝ)^(I.card+J.card)*((2:ℝ)^(2*(I.card+J.card)*h)*
        (2^m*W+(8*2^m)*T^(16*h)*(W+W))) := by
      dsimp only [h] at *
      gcongr
      exact he.le
    _ ≤ (2:ℝ)^(I.card+J.card)*((2:ℝ)^(2*(I.card+J.card)*h)*
        (2^5*2^m*T^(16*h)*W)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left ht1 (show 0 ≤ (2:ℝ)^m*W by positivity),
        show 0 ≤ (2:ℝ)^m*W by positivity]
    _ ≤ _ := by
      change _ ≤ 2^m * exp (-(h:ℝ)*I.card*log 2/16)*cutoff I.card J.card^h
      unfold cutoff W T
      simp only [exp_two,← exp_nat_mul,← exp_add,exp_le_exp]
      push_cast
      nlinarith only [hi,hj,log_two_le,mul_le_mul_of_nonneg_left log_two_le
        (Nat.cast_nonneg (α:=ℝ) I.card),mul_le_mul_of_nonneg_left log_two_le
        (Nat.cast_nonneg (α:=ℝ) J.card),mul_le_mul_of_nonneg_left half_le_log_two
        (show 0 ≤ (h:ℝ)*I.card by positivity),mul_le_mul_of_nonneg_right hh
        (Nat.cast_nonneg (α:=ℝ) I.card)]

theorem simultaneous_trace (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k)
    (hl : 10^20 ≤ log m) (F : ℕ → ℝ)
    (ht : ∀ I J : Finset (Fin m), Admissible A k I J → RawBound A k F I J) :
    ∃ E : Finset (Input m), (E.card:ℝ) ≤ 2^m*(2:ℝ)^(-(moments A k:ℝ)*size A m k/32) ∧
      ∀ I J, Admissible A k I J → ∀ z ∉ E,
        atSpine F I J z ≤ exp ((2*((I.card:ℝ)+J.card)-I.card/16)*log 2) := by
  obtain ⟨E,hE,sub⟩ := simultaneous (show 64 ≤ A by omega) hk
    (fun I J : Finset (Fin m) => univ.filter fun z => cutoff I.card J.card < atSpine F I J z)
    (fun I J f => fixed_trace hA hk hm hl F f (ht I J f))
  exact ⟨E,hE,fun I J f z hz => le_of_not_gt fun h => hz
    (sub I J f (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

theorem narrow_exception (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k) (hl : 10^20 ≤ log m)
    (F : ℕ → ℝ)
    (ht : ∀ I J : Finset (Fin m), Disjoint I J → size A m k ≤ (I.card:ℝ) → I.card ≤ J.card →
      J.card ≤ 3*I.card → (J.card:ℝ) ≤ 3*m*(rate A k)^2/2 → RawBound A k F I J) :
    ∃ E : Finset (Input m), (E.card:ℝ) ≤ 2^m*(2:ℝ)^(-size A m k/128) ∧
      ∀ S, NarrowRectangle A k S → (∃ x ∈ S, x ∉ E) →
        (∑ x ∈ S,F (value x)) ≤ S.card*(2:ℝ)^(-size A m k/128) := by
  obtain ⟨E,hE,he⟩ := simultaneous_trace hA hk hm hl F
    (fun I J f => ht I J f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2)
  refine ⟨E,hE.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by norm_num) ?_) (by positivity)),?_⟩
  · have hh : (512:ℝ) ≤ moments A k := by exact_mod_cast moments_large (show 64 ≤ A by omega) hk
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ size A m k by unfold size rate;positivity),
      show 0 ≤ size A m k by unfold size rate;positivity]
  intro S hS good
  obtain ⟨I,J,z,U,V,dj,hi,hij,hj,hu,pu,pv,rfl⟩ := hS
  obtain ⟨x,hx,hgood⟩ := good
  obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hx
  have hb := he I J ⟨dj,hi,hij,hj,hu⟩ _ hgood
  have e (i : Bits I) (j : Bits J) : box I J (box I J z u v) i j = box I J z i j := by
    funext r; by_cases ha : r ∈ I <;> by_cases hb : r ∈ J <;> simp [box,ha,hb]
  simp only [atSpine,e] at hb
  have hin : Function.Injective (fun p : Bits I × Bits J => box I J z p.1 p.2) := by
    intro p r h
    apply Prod.ext
    · funext i; simpa [box] using congrFun h i.val
    · funext i
      have ha : i.val ∉ I := disjoint_left.mp dj.symm i.property
      simpa [box,ha] using congrFun h i.val
  rw [sum_image hin.injOn,sum_product,card_image_of_injective _ hin,card_product,Nat.cast_mul]
  have hs : exp ((2*((I.card:ℝ)+J.card)-I.card/16)*log 2) ≤
      ((U.card:ℝ)*V.card)^2 * ((2:ℝ)^(-size A m k/128))^4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul pu pv (by positivity) (by positivity)) 2)
      (by positivity))
    simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_two,← exp_add,← exp_nat_mul,
      exp_le_exp]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ log 2 by positivity),
      show 0 ≤ (I.card:ℝ)*log 2 by positivity]
  have h4 := signed_fourth (fun i j => F (value (box I J z i j))) U V
  have h5 := h4.trans (mul_le_mul_of_nonneg_left (hb.trans hs) (sq_nonneg _))
  by_contra! contra
  exact (pow_lt_pow_left₀ contra (by positivity) (by decide : 4 ≠ 0)).not_ge
    (h5.trans_eq (by ring))

/-- Equation (8) for the normalized statistic, averaging over the full input
(the free digits may be ignored by L). The overhead may be any exponent at
most s₀; in particular this absorbs each fixed O(log⁴ m) for large m. -/
def MomentEight (A k : ℕ) (L : Finset (Fin m) → Finset (Fin m) → Input m → ℝ) :=
  ∀ I J, Admissible A k I J →
    let h := moments A k
    let s := (I.card:ℝ)
    let s₀ := size A m k
    (∑ x, L I J x ^ (4*h)) ≤ 2^m * (2:ℝ)^(s₀+h*s₀/1024+2*s) *
      ((2:ℝ)^(-(h:ℝ)*(s-1)/8)+(2:ℝ)^s/(2:ℝ)^((bits A m k:ℝ)/(2*k)))

set_option maxHeartbeats 600000 in
theorem moment_eight_exception (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k)
    (hl : 10^20 ≤ log m) (L : Finset (Fin m) → Finset (Fin m) → Input m → ℝ)
    (ht : MomentEight A k L) :
    ∃ E : Finset (Input m), (E.card:ℝ) ≤ 2^m*(2:ℝ)^(-(moments A k:ℝ)*size A m k/32) ∧
      ∀ I J, Admissible A k I J → ∀ z ∉ E, L I J z ≤ (2:ℝ)^(-(I.card:ℝ)/256) := by
  let bad := fun I J : Finset (Fin m) => univ.filter fun z => (2:ℝ)^(-(I.card:ℝ)/256) < L I J z
  suffices ∀ I J, Admissible A k I J → ((bad I J).card:ℝ) ≤
      2^m * exp (-(moments A k:ℝ)*I.card*log 2/16) by
    obtain ⟨E,hE,sub⟩ := simultaneous (show 64 ≤ A by omega) hk bad this
    exact ⟨E,hE,fun I J f z hz => le_of_not_gt fun h => hz
      (sub I J f (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  intro I J f
  let h := moments A k
  let s := (I.card:ℝ)
  let s₀ := size A m k
  let R := (2:ℝ)^(-(h:ℝ)*(s-1)/8)
  have hs : s₀ ≤ s := f.2.1
  have hi : 512 ≤ s := by
    have he : (512:ℝ) ≤ log m := by linarith
    exact he.trans ((le_self_pow₀ (by linarith) (by decide : 10 ≠ 0)).trans
      ((scale_bounds hA hk hm hl).2.1.trans hs))
  have hh : (512:ℝ) ≤ h := by exact_mod_cast moments_large (show 64 ≤ A by omega) hk
  have hb : (h:ℝ)*s ≤ (bits A m k:ℝ)/(2*k) := by
    have kp : 0 < k := by omega
    have hl' : 2*k*low A m k ≤ bits A m k := by
      have ha : 2*k ≤ A*k^2 := by nlinarith [Nat.mul_le_mul_left (k^2) hA]
      exact (Nat.mul_le_mul_right _ ha).trans (Nat.mul_div_le _ _)
    have hu : (2:ℝ)*k*low A m k ≤ bits A m k := by exact_mod_cast hl'
    apply (le_div_iff₀ (by positivity)).mpr
    have ht' : 8*(h:ℝ)*s ≤ low A m k := (foot_scale hA hk hm hl f).2
    nlinarith only [hu,mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α:=ℝ) k),
      show 0 ≤ (k:ℝ)*h*s by unfold s; positivity]
  have hR : (2:ℝ)^s/(2:ℝ)^((bits A m k:ℝ)/(2*k)) ≤ R := by
    rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have hp : 0 < (2:ℝ)^(-s/256) := by positivity
  apply le_of_mul_le_mul_right _ (pow_pos hp (4*h))
  calc
    _ = ∑ _x ∈ bad I J, ((2:ℝ)^(-s/256))^(4*h) := by simp
    _ ≤ ∑ x ∈ bad I J, L I J x ^ (4*h) := sum_le_sum fun _ hx =>
      pow_le_pow_left₀ hp.le (mem_filter.mp hx).2.le _
    _ ≤ ∑ x, L I J x ^ (4*h) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun x _ _ => (show Even (4*h) from (by decide : Even 4).mul_right h).pow_nonneg _
    _ ≤ _ := ht I J f
    _ ≤ 2^m*(2:ℝ)^(s₀+h*s₀/1024+2*s)*(R+R) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hR) (by positivity)
    _ ≤ _ := by
      rw [← two_mul,show 2*R = (2:ℝ)^1*R by rw [pow_one]]
      change _ ≤ 2^m * exp (-(h:ℝ)*s*log 2/16) * ((2:ℝ)^(-s/256))^(4*h)
      unfold R
      simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_two,← exp_add,← exp_nat_mul,
        exp_le_exp]
      push_cast
      have he : s₀+h*s₀/1024+2*s+1+(-(h:ℝ)*(s-1)/8) ≤ -(h:ℝ)*s/16+4*h*(-s/256) := by
        nlinarith only [hs,hi,hh,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) h),
          mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) h),
          mul_le_mul_of_nonneg_right hh (show 0 ≤ s by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ log 2 by positivity)]

#print axioms moment_eight_exception
#print axioms simultaneous_trace
#print axioms narrow_exception
#print axioms simultaneous
#print axioms fixed_trace
end LeastPrimeBitBounds.Narrow
