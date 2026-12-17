module
public import NarrowBase
@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Finset Real GrowingBudget GrowingBudget.FreqModel AdaptiveDivisorBounds SieveModel
open scoped Classical

variable {Q V U R : Finset ℕ} {I : Type} [Fintype I] [Nonempty I] {m a b q : ℕ} {D C : ℝ}
omit [Nonempty I] in
private theorem diff_product (S : Finset I) (f g F : I → ℝ) (bad : I → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ F i) (hg : ∀ i ∈ S, |g i| ≤ F i)
    (hb : ∀ i ∈ S, 0 ≤ bad i)
    (he : ∀ i ∈ S, f i ≠ g i → 1 ≤ bad i) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ (∑ i ∈ S, bad i) * (2 * ∏ i ∈ S, F i) := by
  have hF := prod_nonneg (s := S) fun i hi => (abs_nonneg _).trans (hf i hi)
  by_cases h : ∀ i ∈ S, f i = g i
  · rw [prod_congr rfl h, sub_self,abs_zero]
    exact mul_nonneg (sum_nonneg hb) (by positivity)
  push Not at h
  obtain ⟨i,hi,hne⟩ := h
  apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ 2 * ∏ i ∈ S, F i)
    ((he i hi hne).trans (single_le_sum hb hi)))
  apply (abs_sub ..).trans
  rw [abs_prod,abs_prod,two_mul]
  exact add_le_add (prod_le_prod₀ (fun _ _ => abs_nonneg _) hf) (prod_le_prod₀ (fun _ _ => abs_nonneg _) hg)


private theorem clash_card (pq : ∀ p ∈ Q, Nat.Prime p) (ha : a < b) (hb : b < 2^m) :
    (Q.filter fun p => a%p=b%p).card ≤ m := by
  let S := Q.filter fun p => a%p=b%p
  have sub : S ⊆ (b-a).primeFactors := by
    intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pq p h,(Nat.modEq_iff_dvd' ha.le).mp he,by omega⟩
  have ht : 2^S.card ≤ b-a := calc
    _ = ∏ _p ∈ S, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ S, p := prod_le_prod fun p hp => (pq p (mem_filter.mp hp).1).two_le
    _ ≤ b-a := Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset _ _ _ sub).trans
      (Nat.prod_primeFactors_dvd _))
  exact ((pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp (ht.trans_lt ((Nat.sub_le _ _).trans_lt hb))).le

theorem collide_sum (pq : ∀ p ∈ Q, Nat.Prime p) (hs : Q ⊆ V) (hd : 0 < D)
    (hD : ∀ p ∈ Q, D ≤ p) (ha : a < 2^m) (hb : b < 2^m) (he : a ≠ b) (hm : 0 < m) :
    (∑ q ∈ Q, collision a b q) ≤ (1+harmonic V)*(m:ℝ)/D := by
  have hcl : (Q.filter fun p => a%p=b%p).card ≤ m := by
    rcases lt_or_gt_of_ne he with h|h
    · exact clash_card pq h hb
    · simpa only [eq_comm (a := b%_)] using clash_card pq h ha
  have hh : harmonic Q ≤ harmonic V := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  have hn : 0 ≤ harmonic V := by unfold harmonic; positivity
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ ∑ q ∈ Q, (1/(q:ℝ) + if a%q=b%q then 1 else 0) * (1/D) := by
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hd (hD q hq)) (by split <;> positivity)
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, sum_boole, ← div_eq_mul_one_div,div_le_div_iff_of_pos_right hd]
      change harmonic Q + _ ≤ _
      have hcr : ((Q.filter fun p => a%p=b%p).card:ℝ) ≤ m := by exact_mod_cast hcl
      nlinarith



def env (N : ℕ) (S : Finset ℕ) := exp (S.card/(2*(N:ℝ)))
def fog (N : ℕ) (C : ℝ) (U : Finset ℕ) := C^N * N * exp (16*harmonic U)

theorem active_sub {x : ℕ} : active Q x ⊆ Q := filter_subset ..
lemma active_mono (h : Q ⊆ V) (x : ℕ) : active Q x ⊆ active V x := filter_subset_filter _ h
lemma active_insert (q : ℕ) (U : Finset ℕ) (x : ℕ) :
    active (insert q U) x = if q ∣ x then insert q (active U x) else active U x := by
  simp [active,filter_insert]
lemma active_period {x y : ℕ} (h : x ≡ y [MOD periodOf Q]) : active Q x = active Q y := by
  ext p
  simp only [active,mem_filter]
  exact and_congr_right fun hp => h.dvd_iff (dvd_prod_of_mem id hp)
lemma env_pos (N : ℕ) (S : Finset ℕ) : 0 < env N S := exp_pos _
lemma env_mono {S T : Finset ℕ} (h : S ⊆ T) (N : ℕ) : env N S ≤ env N T := by
  unfold env;gcongr
lemma env_insert (S : Finset ℕ) (p N : ℕ) (hn : 0<N) : env N (insert p S) ≤ 2*env N S := by
  have he : (1:ℝ) ≤ N := by exact_mod_cast hn
  rw [env,env,← exp_log (show (0:ℝ)<2 by norm_num),exp_log (by norm_num)]
  apply le_trans (b:=exp (log 2)*exp (S.card/(2*(N:ℝ))))
  · rw [← exp_add,exp_le_exp,← sub_le_iff_le_add,← sub_div,div_le_iff₀ (by positivity)]
    have h : ((insert p S).card:ℝ) ≤ S.card+1 := by exact_mod_cast card_insert_le p S
    nlinarith [half_le_log_two]
  rw [exp_log (by norm_num)]
lemma env_shell (pq : ∀ p ∈ Q, Nat.Prime p) (x N : ℕ) (hn : 0 < N) :
    (env N (active Q x))^N ≤ shell Q x := by
  let S := active Q x
  have eq : shell S x = (2:ℝ)^S.card := by
    unfold shell
    rw [← prod_const]
    apply prod_congr rfl
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    have hp' : (1:ℝ) < p := by exact_mod_cast (pq p h).one_lt
    have hb : basis p x = -1 := by
      rw [basis,hit,ite_eq_left h']; field_simp;ring
    norm_num [hb]
  apply le_trans _ (shell_mono (show S ⊆ Q from active_sub) x)
  rw [eq,env,← exp_nat_mul,exp_two,exp_le_exp]
  rw [show (N:ℝ)*(S.card/(2*(N:ℝ))) = S.card/2 by field_simp]
  nlinarith only [mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) S.card)]

lemma env_product (s : I → ℕ) (pq : ∀ p ∈ Q, Nat.Prime p) (hs : Q ⊆ U) (hc : 0 ≤ C) :
    avg (periodOf Q) (fun x => ∏ i, C * env (Fintype.card I) (active Q (x+s i))) ≤ fog (Fintype.card I) C U := by
  let N := Fintype.card I
  have hn : 0 < N := Fintype.card_pos
  have h (x : ℕ) : (∏ i, env N (active Q (x+s i))) ≤ ∑ i, shell Q (x+s i) := by
    obtain ⟨i,hi,he⟩ := exists_max_image univ (fun i => env N (active Q (x+s i))) univ_nonempty
    apply le_trans _ (single_le_sum (f:=fun i => shell Q (x+s i)) (fun _ _ => zero_le_one.trans (shell_ge ..)) hi)
    apply (prod_le_prod₀ (fun _ _ => (env_pos ..).le) he).trans
    rw [prod_const,card_univ]; exact env_shell pq _ _ hn
  simp only [prod_mul_distrib,prod_const,card_univ]
  rw [avg_smul,fog,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (avg_mono _ h).trans
  rw [avg_sum _ _ (fun i x => shell Q (x+s i)),← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum;intro i _
  rw [avg_shift (period_pos pq) (period_shell Q)]
  have ht := shell_moment pq 1
  have hm : harmonic Q ≤ harmonic U := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  simp only [pow_one] at ht
  exact ht.trans (exp_le_exp.mpr (by norm_num;linarith))

lemma term_bound (s : I → ℕ) (i : I) (pq : ∀ p ∈ Q, Nat.Prime p) (hq : q ∈ Q) (hs : Q ⊆ U)
    (hc : 0 < C) (F : Finset ℕ → ℝ) (hf : ∀ S ⊆ Q, |F S| ≤ C * env (Fintype.card I) S)
    (B : ℕ → ℝ) (pb : Period (periodOf (Q.erase q)) B)
    (hb : ∀ x, |B x| ≤ (4*C)*env (Fintype.card I) (active (Q.erase q) x)) :
    |avg (periodOf Q) (fun x => (1/(q:ℝ)-hit q (x+s i))*B (x+s i) *
        ∏ j ∈ univ.erase i, F (active Q (x+s j)))| ≤
      2 * (∑ j ∈ univ.erase i, collision (s i) (s j) q) * fog (Fintype.card I) (4*C) U := by
  let V := Q.erase q
  let N := Fintype.card I
  let S := univ.erase i
  let T (x : ℕ) := 1/(q:ℝ)-hit q (x+s i)
  let K (x : ℕ) := F (active V x)
  let E (x : ℕ) := 4*C*env N (active V x)
  let R (x : ℕ) := ∏ j, E (x+s j)
  let G (x : ℕ) := ∏ j ∈ S, K (x+s j)
  let A (x : ℕ) := ∏ j ∈ S, F (active Q (x+s j))
  let H (x : ℕ) := ∑ j ∈ S, hit q (x+s j)
  have hp := (pq q hq).pos
  have pt : Period q T := by intro x y e; simp only [T,period_hit q (e.add_right (s i))]
  have pg : Period (periodOf V) G := by
    intro x y e; exact prod_congr rfl fun j _ => by simp only [K,active_period (e.add_right (s j))]
  have pr : Period (periodOf V) R := by
    intro x y e; exact prod_congr rfl fun j _ => by simp only [E,active_period (e.add_right (s j))]
  have ph : Period q H := by
    intro x y e; exact sum_congr rfl fun j _ => period_hit q (e.add_right (s j))
  have et : avg q T = 0 := by
    have h := (avg_shift hp (period_hit q) (s i)).trans (avg_hit hp)
    unfold avg at h
    unfold T avg
    rw [sum_sub_distrib,sub_div,show (∑ _ ∈ range q, 1/(q:ℝ)) / q = _ from avg_const hp (1/(q:ℝ)),h]
    exact sub_self _
  have ez : avg (periodOf Q) (fun x => T x*B (x+s i)*G x) = 0 := by
    simp only [mul_assoc]
    rw [period_split pq hq pt (show Period (periodOf V) (fun x => B (x+s i)*G x) from
      fun _ _ e => congrArg₂ (· * ·) (pb (e.add_right _)) (pg e)),et,zero_mul]
  have eq (x : ℕ) : active Q x = if q ∣ x then insert q (active V x) else active V x := by
    rw [← active_insert,show insert q V = Q from insert_erase hq]
  have hn : 0 < N := Fintype.card_pos
  have epos (x) : 0 ≤ E x := mul_nonneg (by positivity) (env_pos ..).le
  have ed (x) : |A x - G x| ≤ H x * (2*∏ j ∈ S,E (x+s j)) := by
    apply diff_product S _ _ (fun j => E (x+s j)) (fun j => hit q (x+s j)) _ _ (fun j _ => (hit_bounds ..).1)
    · intro j _ h
      by_cases he : q ∣ x+s j
      · simp [hit,he]
      exact False.elim (h (by rw [eq,ite_eq_right he]))
    · intro j _;apply (hf _ active_sub).trans
      unfold E;rw [eq];split
      · exact (mul_le_mul_of_nonneg_left (env_insert _ _ _ hn) hc.le).trans
          (by nlinarith [mul_pos hc (env_pos N (active V (x+s j)))])
      · nlinarith [mul_pos hc (env_pos N (active V (x+s j)))]
    · intro j _; apply (hf _ (active_sub.trans (erase_subset ..))).trans
      unfold E;nlinarith [mul_pos hc (env_pos N (active V (x+s j)))]
  have hn' (x) : 0 ≤ H x := sum_nonneg fun _ _ => (hit_bounds ..).1
  have hr (x) : 0 ≤ R x := prod_nonneg fun _ _ => epos _
  have hpnt (x) : |T x*B (x+s i)*A x - T x*B (x+s i)*G x| ≤ 2 * (|T x| * H x * R x) := by
    rw [← mul_sub,abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)) (ed x)
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) (epos _))).trans_eq ?_
    rw [show R x = E (x+s i) * ∏ j ∈ S,E (x+s j) from (mul_prod_erase _ _ (mem_univ i)).symm]
    unfold E;ring
  have e : avg (periodOf Q) (fun x => T x*B (x+s i)*A x) =
      avg (periodOf Q) (fun x => T x*B (x+s i)*A x - T x*B (x+s i)*G x) := by
    rw [avg,avg,sum_sub_distrib,sub_div,show (∑ x ∈ range (periodOf Q), T x*B (x+s i)*G x) / _ = 0 from ez,sub_zero]
  change |avg (periodOf Q) (fun x => T x*B (x+s i)*A x)| ≤ _
  rw [e]
  apply (abs_avg_le ..).trans
  apply (avg_mono _ hpnt).trans
  rw [avg_smul,period_split pq hq (f := fun x => |T x| * H x)
    (by intro x y e; simp only [pt e,ph e]) pr,← mul_assoc]
  have hfirst : avg q (fun x => |T x| * H x) ≤ ∑ j ∈ S, collision (s i) (s j) q := by
    simp only [H,mul_sum]
    rw [avg_sum q S (fun j x => |T x| * hit q (x+s j))]
    exact sum_le_sum fun j _ => one_coordinate (pq q hq) _ _
  have pv (p) (h : p ∈ V) := pq p (mem_erase.mp h).2
  exact mul_le_mul (mul_le_mul_of_nonneg_left hfirst (by positivity)) (env_product s pv
    ((erase_subset q Q).trans hs) (by positivity)) (div_nonneg (sum_nonneg fun x _ => hr x) (by positivity))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => collision_nonneg ..))
end LeastPrimeBitBounds.Narrow
