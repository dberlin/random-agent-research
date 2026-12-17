module
public import Decoder
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace BinaryBound
open Finset Real
noncomputable section

private theorem compare_prod {f g : ℕ → ℝ} {s : Finset ℕ} (h : ∀ i ∈ s, 0≤f i)
    (e : ∀ i ∈ s,f i ≤ g i) : (∏ i ∈ s,f i) ≤ ∏ i ∈ s,g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    simp only [forall_mem_insert] at h e
    exact mul_le_mul e.1 (ih h.2 e.2) (prod_nonneg h.2) (h.1.trans e.1)

def rising (n k : ℕ) : ℝ := ∏ j ∈ range k, ((n:ℝ)+j)

theorem rising_pos (n k : ℕ) : 0 ≤ rising n k := Finset.prod_nonneg fun _ _ => by positivity

theorem rising_add (n i j : ℕ) : rising n (i+j) = rising n i * rising (n+i) j := by
  unfold rising; rw [prod_range_add]; simp [add_assoc]

theorem rising_le (n k : ℕ) : rising n (k+1) ≤ (n+k).factorial := by
  induction k with
  | zero =>
    simp [rising]; exact_mod_cast Nat.self_le_factorial n
  | succ k ih =>
    rw [rising_add,show n+k.succ=n+k+1 by omega,Nat.factorial_succ,Nat.cast_mul,mul_comm (↑(n+k+1):ℝ)]
    apply mul_le_mul ih _ (rising_pos ..) (by positivity)
    simp [rising,add_assoc]

theorem volume_est (n k : ℕ) : (volume (cut n k) n (top k+1):ℝ) ≤
    (19:ℝ)^(22*k) * rising n (22*k) * (22^(38*k+1) * rising (n+19*k) (38*k+1)) := by
  have e : top k+1 = 22*k+(38*k+1) := by unfold top; omega
  unfold volume; rw [e,prod_range_add,Nat.cast_mul]
  apply mul_le_mul _ _ (by positivity) (mul_nonneg (by positivity) (rising_pos ..))
  · unfold rising; rw [Nat.cast_prod,← card_range (22*k)]
    simp only [card_range]; rw [← show (∏ _ ∈ range (22*k), (19:ℝ))=19^(22*k) by simp,← prod_mul_distrib]
    apply le_of_eq; apply prod_congr rfl; intro i hi; have := mem_range.mp hi
    rw [alphabet,cut,Nat.sub_eq_zero_of_le (by omega)]; push_cast; ring
  · unfold rising; rw [Nat.cast_prod,← show (∏ _ ∈ range (38*k+1), (22:ℝ))=22^(38*k+1) by simp,← prod_mul_distrib]
    apply compare_prod (fun _ _ => by positivity)
    intro i _; rw [← Nat.cast_add,← Nat.cast_ofNat (R:=ℝ) (n:=22),← Nat.cast_mul]
    apply Nat.cast_le.mpr
    change alphabet (cut n k) (n+(22*k+i)) ≤ 22*(n+19*k+i)
    unfold alphabet cut; omega

variable {n k q : ℕ}

theorem block_ratio {a b : ℕ} {r : ℝ} (_hr : 0≤r)
    (h : ∀ i : ℕ,i < k → (a:ℝ)+i ≤ r*(b+i)) : rising a k ≤ r^k*rising b k := by
  unfold rising; rw [← show (∏ _ ∈ range k,r)=r^k by simp,← prod_mul_distrib]
  exact compare_prod (by intro i _; positivity) fun i h' => h i (mem_range.mp h')

theorem saving (hn : 100*n ≤ k) : rising (n+19*k) (3*k) ≤ (0.046:ℝ)^k * rising (n+57*k) (3*k) := by
  have e : (100:ℝ)*n ≤ k := by exact_mod_cast hn
  have a : rising (n+19*k) k ≤ (0.346:ℝ)^k*rising (n+57*k) k := by
    apply block_ratio (by norm_num); intro i hi; have t : (i:ℝ)<k := by exact_mod_cast hi
    push_cast; linarith
  have b : rising (n+20*k) k ≤ (0.357:ℝ)^k*rising (n+58*k) k := by
    apply block_ratio (by norm_num); intro i hi; have t : (i:ℝ)<k := by exact_mod_cast hi
    push_cast; linarith
  have c : rising (n+21*k) k ≤ (0.368:ℝ)^k*rising (n+59*k) k := by
    apply block_ratio (by norm_num); intro i hi; have t : (i:ℝ)<k := by exact_mod_cast hi
    push_cast; linarith
  have split (d : ℕ) : rising (n+d*k) (3*k) = rising (n+d*k) k * rising (n+(d+1)*k) k * rising (n+(d+2)*k) k := by
    rw [show 3*k = k+k+k by omega,rising_add,rising_add _ k k,Nat.add_mul d 1,Nat.add_mul d 2]; ring_nf
  rw [split,split 57]
  have ha := rising_pos (n+19*k) k
  have hb := rising_pos (n+20*k) k
  have hc := rising_pos (n+21*k) k
  have t := mul_le_mul (mul_le_mul a b hb (ha.trans a)) c hc ((mul_nonneg ha hb).trans (mul_le_mul a b hb (ha.trans a)))
  refine le_trans t ?_
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num : (0.346:ℝ)*0.357*0.368 ≤ 0.046) k)
    (mul_nonneg (mul_nonneg (rising_pos (n+57*k) k) (rising_pos (n+58*k) k)) (rising_pos (n+59*k) k))
  rw [mul_pow,mul_pow] at z
  convert z using 1; ring

theorem shifted (hn : 100*n ≤ k) :
    rising n (22*k) * rising (n+19*k) (38*k+1) ≤ (0.046:ℝ)^k * (n+top k).factorial := by
  rw [show 22*k=19*k+3*k by omega,rising_add, mul_right_comm]
  have h := mul_le_mul_of_nonneg_left (saving hn) (mul_nonneg (rising_pos n (19*k)) (rising_pos (n+19*k) (38*k+1)))
  refine h.trans ?_
  rw [← rising_add, mul_left_comm,show 19*k+(38*k+1)=57*k+1 by omega]
  have m : rising (n+57*k) (3*k) ≤ rising (n+(57*k+1)) (3*k) := by
    apply compare_prod (by intro i _; positivity); intro i _; gcongr; omega
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left m (rising_pos ..))
  rw [← rising_add,show 57*k+1+3*k=top k+1 by unfold top; omega]
  exact rising_le ..

def baseFactor : ℝ := 10^60*0.046

theorem base_one : 1≤baseFactor := by norm_num [baseFactor]

theorem scaled_est (hn : 100*n ≤ k) : (scaled n k (top k):ℝ) ≤
    110 * ((top k:ℝ)+1) * baseFactor^k * (n+top k).factorial := by
  let t := top k
  have a := Nat.div_mul_le_self (4*(t+1)*4^t*volume (cut n k) n (t+1)*num k t) (den k t)
  have b : (scaled n k t:ℝ)*den k t ≤ 4*((t:ℝ)+1)*4^t*volume (cut n k) n (t+1)*num k t := by
    unfold scaled; exact_mod_cast a
  have p : (0:ℝ)<den k t := by unfold den; positivity
  apply le_of_mul_le_mul_right _ p
  apply b.trans
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (volume_est n k) (by positivity)) (by positivity))
  have g := shifted hn
  unfold num den; push_cast
  have h : (22:ℝ)^(38*k+1) * 22^(22*k+1)=22^t * 22^2 := by rw [← pow_add,← pow_add]; congr 1; unfold t top; omega
  have eq : baseFactor^k=10^t*(0.046:ℝ)^k := by unfold baseFactor t top; rw [mul_pow,pow_mul]
  rw [eq,show (44:ℝ)^t=2^t*22^t by rw [← mul_pow]; norm_num,show (10:ℝ)^t=2^t*5^t by rw [← mul_pow]; norm_num,
      show (4:ℝ)^t=2^t*2^t by rw [← mul_pow]; norm_num,pow_succ (19:ℝ) (22*k)]
  let z : ℝ := ((t:ℝ)+1)*2^t*2^t*5^t*19^(22*k)
  have hz : 0≤z := by unfold z; positivity
  have w := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 4*z*22^t*22^2)
  calc
    _ = 4*z*(22^(38*k+1)*22^(22*k+1))*(rising n (22*k)*rising (n+19*k) (38*k+1)) := by unfold z; ring
    _ ≤ _ := by
      rw [h,← mul_assoc (4*z)]; apply w.trans
      have j := mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ)*22^2 ≤ 110*19)
        (by positivity : 0≤ z*22^t*0.046^k*(n+top k).factorial)
      unfold z at j ⊢; convert j using 1 <;> ring

theorem budget_est (hn : 100*n ≤ k) (hq : top k<q) : (budget n q k:ℝ) ≤
    1000*q^3*baseFactor^k*(n+top k).factorial := by
  let a : ℝ := baseFactor^k * (n+top k).factorial
  have ha : 1≤a := one_le_mul_of_one_le_of_one_le (one_le_pow₀ base_one) (by exact_mod_cast Nat.factorial_pos _)
  have g : (top k:ℝ)+1 ≤ q := by exact_mod_cast hq
  have j : 1≤(q:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) (top k)]
  have t : (limit n k:ℝ) ≤ 111*q*a := by
    have b := scaled_est hn
    rw [limit,Nat.cast_add,Nat.cast_one]
    have z := mul_le_mul_of_nonneg_right g (show 0 ≤ a by linarith)
    have u := one_le_mul_of_one_le_of_one_le j ha
    unfold a at *; linarith
  unfold budget; push_cast
  have b := mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ)≤2*q*q)
  have w := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=3) j) ha
  unfold a at *; linarith

theorem base_log : log baseFactor ≤ 135.081 := by
  have a : exp 1 > 2.71828 := by linarith [exp_one_gt_d9]
  have b : baseFactor ≤ 1.081 * exp 135 := by
    rw [show (135:ℝ)=(135:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num [baseFactor] : baseFactor ≤ 1.081 * 2.71828^135) (by gcongr)
  have p : 0<baseFactor := lt_of_lt_of_le zero_lt_one base_one
  have h := Real.log_le_log p b
  rw [Real.log_mul (by norm_num) (by positivity),log_exp] at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.081)]

theorem fact_log (m : ℕ) : log (m.factorial:ℝ) ≤ (m+1:ℝ)*log (m+1:ℝ)-m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_succ]
    have a := log_le_sub_one_of_pos (by positivity : 0 < ((m:ℝ)+1)/(m+1+1))
    rw [log_div (by positivity) (by positivity)] at a
    have b := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (m:ℝ)+1+1)
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at b; linarith

theorem budget_log (hn : 100*n ≤ k) (hq : top k<q) : log (budget n q k : ℝ) ≤
    log 1000 + 3*log q + (top k:ℝ)*(1.8055*log 2) + ((n:ℝ)+top k+1)*log ((n:ℝ)+top k+1) := by
  have p : 0<baseFactor := lt_of_lt_of_le zero_lt_one base_one
  have j : 0 < q := by omega
  have g := log_le_log (by unfold budget; positivity) (budget_est hn hq)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow, log_pow] at g
  have t := fact_log (n+top k)
  have u := mul_le_mul_of_nonneg_left base_log (Nat.cast_nonneg (α:=ℝ) k)
  have v := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)
  unfold top at *; push_cast at *; linarith [Nat.cast_nonneg (α:=ℝ) n]
#print axioms budget_log
end
end BinaryBound
