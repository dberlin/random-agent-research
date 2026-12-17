module
public import NarrowBase
public import RandomAsymptotic

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Filter Finset GrowingBudget
open AdaptiveDivisorBounds (BP)
open RandomizedDivisorBounds (RandomBP answer flag repetitions order repetition_bounds order_bounds)
open scoped Classical Topology

variable {m k A w T : ℕ} {S L : ℝ} {Seed : Type} [Fintype Seed]

private lemma mean_hits (P : RandomBP m w Seed) (T : ℕ) (U : Finset (Input m)) :
    ∑ x ∈ U, P.prob T x = ∑ s, P.law s * ((U ∩ (P.code s).accepted T).card:ℝ) := by
  unfold RandomBP.prob
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum]
  congr 1
  have h : U ∩ (P.code s).accepted T = U.filter (fun x => answer (P.code s) T x) := by
    ext x
    rw [mem_inter,mem_filter,BP.mem_accepted]; rfl
  rw [h, ← sum_boole]
  rfl

/-- Averaging the dichotomy over seeds. The same acceptance threshold is
used for every seed. No condition is imposed outside the two finite sets. -/
theorem transfer_error (P : RandomBP m w Seed) {y z : Finset (Input m)} {a e : ℝ}
    (ha : 0 ≤ a) (hy : y.Nonempty) (hz : z.Nonempty)
    (sep : P.Separates T y z e)
    (transfer : ∀ s, y.card ≤ 2*(y ∩ (P.code s).accepted T).card →
        a*z.card ≤ ((z ∩ (P.code s).accepted T).card:ℝ)) :
    (1-2*e)*a ≤ e := by
  have yes := sum_le_sum (s:=y) (fun x hx => sep.1 x hx)
  have no := sum_le_sum (s:=z) (fun x hx => sep.2 x hx)
  rw [mean_hits, sum_const, nsmul_eq_mul] at yes no
  let u := 2*a*z.card
  let v := a*z.card*y.card
  have step (s : Seed) : u*((y ∩ (P.code s).accepted T).card:ℝ) ≤
      v + (y.card:ℝ)*(z ∩ (P.code s).accepted T).card := by
    unfold u v
    by_cases h : y.card ≤ 2*(y ∩ (P.code s).accepted T).card
    · have h₁ : ((y ∩ (P.code s).accepted T).card:ℝ) ≤ y.card :=
        by exact_mod_cast card_le_card inter_subset_left
      linarith only [mul_le_mul_of_nonneg_left (transfer s h) (Nat.cast_nonneg (α:=ℝ) y.card),
        mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a*z.card by positivity)]
    · have h₁ : 2*((y ∩ (P.code s).accepted T).card:ℝ) ≤ y.card := by
        exact_mod_cast le_of_not_ge h
      linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a*z.card by positivity),
        show 0 ≤ (y.card:ℝ)*(z ∩ (P.code s).accepted T).card by positivity]
  have mean := sum_le_sum (s:=univ) fun s _ => mul_le_mul_of_nonneg_left (step s) (P.nonneg s)
  simp only [mul_add, mul_left_comm (P.law _) u _, mul_left_comm (P.law _) (y.card:ℝ) _,
    sum_add_distrib, ← mul_sum, ← sum_mul, P.total, one_mul] at mean
  have hY : 0 < (y.card:ℝ) := by exact_mod_cast hy.card_pos
  have hZ : 0 < (z.card:ℝ) := by exact_mod_cast hz.card_pos
  apply le_of_mul_le_mul_right _ (mul_pos hY hZ)
  have yes' := mul_le_mul_of_nonneg_left yes (show 0 ≤ u by unfold u; positivity)
  unfold u v at mean
  unfold u at yes'
  linarith only [mean, yes', mul_le_mul_of_nonneg_left no hY.le]

/-- Pick the promise before the program. The floor is taken with a fixed
absolute constant, even though the threshold for using it may depend on A. -/
def envelopeIndex (L : ℝ) := ⌊√(L / logb 2 L) / 10^6⌋₊

structure Choice (k : ℕ) (L : ℝ) : Prop where
  hk : 8 ≤ k
  hl : 4 ≤ L
  hlog : 1 ≤ logb 2 L
  upper : 1000*(order k:ℝ) ≤ L/4
  lower : L ≤ 10^14*(k:ℝ)^2*log k
  cost : √(L / logb 2 L) ≤ 2*10^6*k
  logs : log k ≤ logb 2 L

theorem envelope_choice (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, B ≤ envelopeIndex L ∧ Choice (envelopeIndex L) L := by
  let M := 10^6*(10^14 + |B| + 1)
  have hm : 0 < M := by unfold M; positivity
  have hlo := Real.isLittleO_log_id_atTop.bound (show 0 < log 2 / M^2 by positivity)
  filter_upwards [hlo,eventually_ge_atTop 4] with L h hl
  have hp : 0 < L := by linarith
  have ht : 1 ≤ logb 2 L := by
    rw [logb,le_div_iff₀ (by positivity),one_mul]
    exact log_le_log (by norm_num) (by linarith)
  have hz : 0 < logb 2 L := by linarith
  let r := √(L / logb 2 L)
  have hr : M ≤ r := by
    apply (le_sqrt (by positivity) (by positivity)).mpr
    change ‖log L‖ ≤ log 2 / M^2 * ‖L‖ at h
    rw [norm_of_nonneg hp.le] at h
    rw [le_div_iff₀ hz,logb,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have he := (le_abs_self _).trans h
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
    linarith
  let k := envelopeIndex L
  have hk : (k:ℝ) ≤ r/10^6 := Nat.floor_le (by positivity)
  have hf : r/10^6 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  unfold M at hr
  have hbig : 10^14 ≤ (k:ℝ) := by linarith [abs_nonneg B]
  have h8 : 8 ≤ k := by exact_mod_cast (show (8:ℝ) ≤ k by linarith)
  have kp : 0 < (k:ℝ) := by linarith
  have hrk : r ≤ 2*10^6*k := by linarith
  have he : r^2 * logb 2 L = L := by
    unfold r; rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hz.ne']
  have hu : (10^6*(k:ℝ))^2 * logb 2 L ≤ L := by
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 10^6*(k:ℝ) ≤ r by linarith) 2) hz.le).trans_eq he
  have hkl : (k:ℝ) ≤ L := by
    nlinarith only [hu,mul_le_mul_of_nonneg_left ht (sq_nonneg (10^6*(k:ℝ))),
      mul_le_mul_of_nonneg_right hbig kp.le,kp]
  have lg : log k ≤ logb 2 L := by
    rw [logb,le_div_iff₀ (by positivity)]
    exact (mul_le_of_le_one_right (log_nonneg (by linarith)) log_two_le).trans (log_le_log kp hkl)
  refine ⟨by change B ≤ (k:ℝ); linarith [le_abs_self B],h8,hl,ht,?_,?_,hrk,lg⟩
  · linarith only [hu,hl,(order_bounds h8).2.2.2,mul_le_mul_of_nonneg_left lg (sq_nonneg (k:ℝ))]
  have hl' : L ≤ (2*10^6*(k:ℝ))^2 * logb 2 L :=
    he.symm.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sqrt_nonneg _) hrk 2) hz.le)
  have hlogs : logb 2 L ≤ 4*√L := by
    rw [logb,div_le_iff₀ (by positivity)]
    have h' := log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
    rw [log_sqrt hp.le] at h'
    linarith only [h',mul_le_mul_of_nonneg_left half_le_log_two (sqrt_nonneg L)]
  have hsq : √L ≤ (k:ℝ)^3 := by
    apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos hp)
    rw [← sq,sq_sqrt hp.le]
    apply hl'.trans
    linarith only [mul_le_mul_of_nonneg_left hlogs (sq_nonneg (2*10^6*(k:ℝ))),
      mul_le_mul_of_nonneg_right hbig (show 0 ≤ (k:ℝ)^2 * √L by positivity),
      show 0 ≤ (k:ℝ)^2 * √L by positivity]
  have h' := log_le_log (sqrt_pos_of_pos hp) hsq
  rw [log_sqrt hp.le,log_pow] at h'
  push_cast at h'
  have hll : logb 2 L ≤ 12*log k := by
    rw [logb,div_le_iff₀ (by positivity)]
    linarith only [h', mul_le_mul_of_nonneg_left half_le_log_two (log_nonneg (show (1:ℝ) ≤ k by linarith))]
  linarith only [hl',mul_le_mul_of_nonneg_left hll (sq_nonneg (2*10^6*(k:ℝ))),
    mul_nonneg (sq_nonneg (k:ℝ)) (log_nonneg (show (1:ℝ) ≤ k by linarith))]

private lemma rate_room (hk : 8 ≤ k) (hA : (A:ℝ) ≤ log k) (hs : 1 ≤ S) (hm : 0 < m)
    (hl : 1000*(order k:ℝ) ≤ log ((m:ℝ)/S)) :
    2^36 * S * (order k:ℝ)^3 ≤ m*(rate A k)^(4*k^2) := by
  have sp : 0 < S := by linarith
  have kp : 0 < k := by omega
  let u : ℝ := order k
  have hu : 256 ≤ u := by unfold u; exact_mod_cast (order_bounds hk).1
  have hr : 0 < rate A k := by unfold rate; positivity
  have hm' : S * exp (1000*u) ≤ m := by
    rw [mul_comm,← le_div_iff₀ sp,← log_le_log_iff (exp_pos _) (by positivity),log_exp]
    exact hl
  have hlog : -(6*log k) ≤ log (rate A k) := by
    unfold rate
    rw [log_div (by norm_num) (by positivity),log_one,log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    push_cast
    linarith only [hA,mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α:=ℝ) A)]
  have hrate : exp (-u) ≤ rate A k ^ (4*k^2) := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
    unfold u order
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (repetition_bounds hk).2.1 (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_left hlog (sq_nonneg (k:ℝ)),
      mul_nonneg (sq_nonneg (k:ℝ)) (log_natCast_nonneg k)]
  have he : 2^36*u^3 ≤ exp (1000*u) * exp (-u) := by
    rw [← exp_add]
    have h : (100*u)^6 ≤ exp (600*u) := by
      rw [show 600*u = (6:ℕ)*(100*u) by push_cast; ring,exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (100*u)]) _
    have hh : u^3 ≤ u^6 := pow_le_pow_right₀ (by linarith) (by decide)
    refine le_trans ?_ (exp_le_exp.mpr (show 600*u ≤ _ by linarith))
    nlinarith only [hh,h,show 0 ≤ u^3 by positivity]
  calc
    _ = S * (2^36*u^3) := by unfold u; ring
    _ ≤ S * (exp (1000*u) * exp (-u)) := mul_le_mul_of_nonneg_left he sp.le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul hm' hrate (exp_pos _).le (by positivity)

/-- Even storing every repetition bit, rather than storing only a tally,
fits the width budget of the narrow transfer. -/
theorem amplified_room (hk : 8 ≤ k) (hA : (A:ℝ) ≤ log k) (hs : 1 ≤ S) (hm : 0 < m)
    (hl : 1000*(order k:ℝ) ≤ log ((m:ℝ)/S)) :
    Large A m k ∧ ∀ {w : ℕ}, (w:ℝ) ≤ (2:ℝ)^S →
      ((2^(2*repetitions k)*w:ℕ):ℝ)^rounds A k ≤ (2:ℝ)^(size A m k/4096) := by
  have hroom := rate_room hk hA hs hm hl
  obtain ⟨ho,hk',hr,_⟩ := order_bounds hk
  have h1 : (256:ℝ) ≤ order k := by exact_mod_cast ho
  have h2 : (k:ℝ) ≤ order k := by exact_mod_cast hk'
  have h3 : (repetitions k:ℝ) ≤ order k := by exact_mod_cast hr
  have sp : 0 < S := by linarith
  have kp : (8:ℝ) ≤ k := by exact_mod_cast hk
  have h5 : (k:ℝ)^2 ≤ (order k:ℝ)^2 := pow_le_pow_left₀ (by positivity) h2 _
  constructor
  · unfold Large
    exact le_trans (by linarith only [h5,mul_le_mul_of_nonneg_right h1 (sq_nonneg (order k:ℝ)),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ (order k:ℝ)^3 by positivity),sq_nonneg (order k:ℝ)]) hroom
  intro w hw
  let t := rate A k ^ (2*k^2)
  have tp : 0 < t := by unfold t rate; positivity
  have ht : t ≤ 1 := by
    refine pow_le_one₀ (by unfold rate; positivity) ?_
    unfold rate
    exact div_le_self (by norm_num) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith)))
  have hr' : (rounds A k:ℝ)*t ≤ 101*(k:ℝ)^2 := by
    have he : (rounds A k:ℝ) < 100*(k:ℝ)^2/t+1 := Nat.ceil_lt_add_one (by positivity)
    have h := mul_lt_mul_of_pos_right he tp
    rw [add_mul,div_mul_cancel₀ _ tp.ne',one_mul] at h
    nlinarith
  have hS : 2*repetitions k + S ≤ 3*S*order k := by
    linarith only [h3, mul_le_mul_of_nonneg_left h1 sp.le,
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) (order k)), sp]
  have hw' : ((2^(2*repetitions k)*w:ℕ):ℝ) ≤ (2:ℝ)^(2*(repetitions k:ℝ)+S) := by
    rw [Real.rpow_add (by norm_num),show 2*(repetitions k:ℝ) = ((2*repetitions k:ℕ):ℝ) by push_cast; rfl,
      Real.rpow_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hw' (rounds A k)).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply le_of_mul_le_mul_right _ tp
  rw [mul_assoc]
  have ee : (size A m k/4096)*t = m*(rate A k)^(4*k^2)/8192 := by
    unfold size t
    rw [show 4*k^2 = 2*k^2+2*k^2 by omega,pow_add]; ring
  rw [ee]
  have hr'' := hr'.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))
  linarith only [mul_le_mul hS hr'' (by positivity) (by positivity), hroom,
    show 0 ≤ S*(order k:ℝ)^3 by positivity]

#print axioms transfer_error
#print axioms envelope_choice
#print axioms amplified_room
end LeastPrimeBitBounds.Narrow
