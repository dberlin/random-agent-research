module
public import PrimeTransfer
public import Mathlib.Data.Nat.Factorization.Basic

/-! Independence after completion of the interval. A shifted centered hit
cancels against everything prime to its modulus. A shared modulus at two
distinct shifts costs a divisor of the shift difference, or a second 1/p. -/
@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds
open Finset Real
open scoped Classical

variable {I : Type} [Fintype I] {U Q : Finset ℕ} {q : ℕ} {C D : ℝ} {c : ℕ → ℝ}

theorem period_test (Q : Finset ℕ) (c : ℕ → ℝ) : Period (periodOf Q) (test Q c) := by
  intro x y e
  unfold test
  exact sum_congr rfl fun p hp => by rw [(period_hit p).mono (dvd_prod_of_mem id hp) e]

theorem shell_product [Nonempty I] (s : I → ℕ) (hu : ∀ q ∈ U, Nat.Prime q)
    (S : Finset I) (r : ℕ) :
    avg (periodOf U) (fun x => ∏ i ∈ S, shell U (x+s i)^r) ≤
      Fintype.card I * exp (4^(r*Fintype.card I+1)*harmonic U) := by
  let k := Fintype.card I
  let f (i : I) (x : ℕ) := shell U (x+s i)^(r*k)
  have h (x) : (∏ i ∈ S, shell U (x+s i)^r) ≤ ∑ i, f i x := by
    obtain ⟨i,hi,hm⟩ := exists_max_image univ (fun i => shell U (x+s i)) univ_nonempty
    have hp : ∀ j, 0 ≤ shell U (x+s j) := fun _ => zero_le_one.trans (shell_ge ..)
    refine le_trans ?_ (single_le_sum (f := fun j => f j x) (fun j _ => pow_nonneg (hp _) _) hi)
    refine (prod_le_prod₀ (fun j _ => pow_nonneg (hp j) _) (fun j _ =>
      pow_le_pow_left₀ (hp j) (hm j (mem_univ _)) r)).trans ?_
    rw [prod_const,← pow_mul]
    exact pow_le_pow_right₀ (shell_ge ..) (Nat.mul_le_mul_left r (card_le_univ _))
  apply (avg_mono _ h).trans
  rw [avg_sum _ _ f,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  have per : Period (periodOf U) (fun x => shell U x ^ (r*k)) :=
    fun _ _ e => congrArg (· ^ (r*k)) (period_shell U e)
  exact (avg_shift (period_pos hu) per (s i)).le.trans (shell_moment hu _)

def densityFee (U : Finset ℕ) (k : ℕ) (C : ℝ) :=
  (2*C)^k * (k:ℝ) * exp (4^(2*k+1)*harmonic U)

theorem fee_nonneg (hc : 0 ≤ C) (U : Finset ℕ) (k : ℕ) : 0 ≤ densityFee U k C := by
  unfold densityFee; positivity

theorem envelope [Nonempty I] (s : I → ℕ) (hu : ∀ q ∈ Q, Nat.Prime q)
    (hs : Q ⊆ U) (S : Finset I) (hc : 1 ≤ C) :
    avg (periodOf Q) (fun x => ∏ i ∈ S, (2*C * shell Q (x+s i)^2)) ≤
      densityFee U (Fintype.card I) C := by
  simp only [prod_mul_distrib,prod_const]
  rw [avg_smul]
  refine (mul_le_mul_of_nonneg_left (shell_product s hu S 2) (by positivity)).trans ?_
  rw [densityFee,mul_assoc ((2*C)^Fintype.card I)]
  have hm : harmonic Q ≤ harmonic U := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  have h1 : 1 ≤ 2*C := by linarith
  have hq : 0 ≤ harmonic Q := by unfold harmonic; positivity
  have hcard := card_le_univ S
  gcongr
  rw [← mul_pow]; exact pow_le_pow_right₀ h1 hcard

theorem centered_abs (q x : ℕ) : |1/(q:ℝ) - hit q x| ≤ 1 := by
  have hn : (1:ℝ)/q ≤ 1 := by
    rcases q.eq_zero_or_pos with h | h
    · simp [h]
    exact (div_le_iff₀ (by positivity)).mpr (by rw [one_mul];exact_mod_cast h)
  obtain ⟨hp,hh⟩ := hit_bounds q x
  rw [abs_le]; constructor <;> linarith [show (0:ℝ) ≤ 1/q by positivity]

theorem one_coordinate (hq : Nat.Prime q) (a b : ℕ) :
    avg q (fun x => |1/(q:ℝ) - hit q (x+a)| * hit q (x+b)) ≤
      (1/(q:ℝ) + if a % q = b % q then 1 else 0) * (1/q) := by
  have eq := (avg_shift hq.pos (period_hit q) b).trans (avg_hit hq.pos)
  conv_rhs => rhs; rw [← eq]
  rw [← avg_smul]
  apply avg_mono
  intro x
  by_cases hb : q ∣ x+b
  case neg => simp [hit,hb]
  apply mul_le_mul_of_nonneg_right _ (hit_bounds q _).1
  by_cases h : a%q = b%q
  · rw [ite_eq_left h]
    exact (centered_abs q _).trans (le_add_of_nonneg_left (by positivity))
  · rw [ite_eq_right h,add_zero]
    have ha : ¬q ∣ x+a := fun ha => h (Nat.ModEq.add_left_cancel' x
      (show x+a ≡ x+b [MOD q] from Eq.trans (Nat.mod_eq_zero_of_dvd ha)
        (Nat.mod_eq_zero_of_dvd hb).symm))
    simp [hit,ha]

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

def collision (a b q : ℕ) : ℝ :=
  (1/(q:ℝ) + if a%q = b%q then 1 else 0) * (1/q)

theorem collision_nonneg (a b q : ℕ) : 0 ≤ collision a b q := by
  unfold collision; split <;> positivity

theorem deleted_bound (pq : ∀ p ∈ Q, Nat.Prime p) (hq : q ∈ Q)
    (hc : 1 ≤ C) (hcq : ∀ p ∈ Q, |c p| ≤ C) (x : ℕ) :
    |test Q c x| ≤ 2*C*shell (Q.erase q) x ^ 2 ∧
    |test (Q.erase q) c x + c q * (1/q)| ≤ 2*C*shell (Q.erase q) x ^ 2 := by
  have h := shell_ge (Q.erase q) x
  have hp := (pq q hq).pos
  have h' : C * shell (Q.erase q) x + C ≤ 2*C*shell (Q.erase q) x ^ 2 := by
    have : shell (Q.erase q) x + 1 ≤ 2 * shell (Q.erase q) x ^ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ C)]
  have hh := test_bound (Q := Q.erase q) (fun p h => pq p (mem_erase.mp h).2)
    (zero_le_one.trans hc) (c := c) (fun p h => hcq p (mem_erase.mp h).2) x
  have aux (a : ℝ) (ha : |a| ≤ 1) : |test (Q.erase q) c x + c q*a| ≤ 2*C*shell (Q.erase q) x ^ 2 := by
    refine (abs_add_le ..).trans ((add_le_add hh ?_).trans h')
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans (hcq q hq)
  have ht : test Q c x = test (Q.erase q) c x + c q * (1 / (q:ℝ) - hit q x) :=
    (sum_erase_add _ _ hq).symm
  rw [ht]
  refine ⟨aux _ (centered_abs ..),aux _ ?_⟩
  rw [abs_of_nonneg (by positivity : 0 ≤ 1/(q:ℝ)), div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hp

set_option maxHeartbeats 550000 in
theorem centered_term [Nonempty I] (s : I → ℕ) (S : Finset I) (a : ℕ)
    (pq : ∀ p ∈ Q, Nat.Prime p) (hq : q ∈ Q) (hs : Q ⊆ U)
    (hc : 1 ≤ C) (hcq : ∀ p ∈ Q, |c p| ≤ C) :
    |avg (periodOf Q) (fun x => c q*(1/(q:ℝ)-hit q (x+a)) * ∏ j ∈ S, test Q c (x+s j))| ≤
      2*C * (∑ j ∈ S, collision a (s j) q) * densityFee U (Fintype.card I) C := by
  let V := Q.erase q
  let T (x : ℕ) := 1/(q:ℝ)-hit q (x+a)
  let K (x : ℕ) := test V c x + c q * (1/q)
  let E (x : ℕ) := 2*C*shell V x^2
  let R (x : ℕ) := ∏ j ∈ S, E (x+s j)
  let G (x : ℕ) := ∏ j ∈ S, K (x+s j)
  let F (x : ℕ) := ∏ j ∈ S, test Q c (x+s j)
  let H (x : ℕ) := ∑ j ∈ S, hit q (x+s j)
  have hp := (pq q hq).pos
  have pt : Period q T := by intro x y e; simp only [T,period_hit q (e.add_right a)]
  have pg : Period (periodOf V) G := by
    intro x y e; exact prod_congr rfl fun j _ => by simp only [K,period_test V c (e.add_right (s j))]
  have pr : Period (periodOf V) R := by
    intro x y e; exact prod_congr rfl fun j _ => by simp only [E,period_shell V (e.add_right (s j))]
  have ph : Period q H := by
    intro x y e; exact sum_congr rfl fun j _ => period_hit q (e.add_right (s j))
  have et : avg q T = 0 := by
    have h := (avg_shift hp (period_hit q) a).trans (avg_hit hp)
    unfold avg at h
    unfold T avg
    rw [sum_sub_distrib,sub_div,show (∑ _ ∈ range q, 1/(q:ℝ)) / q = _ from avg_const hp (1/(q:ℝ)),h]
    exact sub_self _
  have ez : avg (periodOf Q) (fun x => c q*T x*G x) = 0 := by
    simp only [mul_assoc,avg_smul,period_split pq hq pt pg,et,mul_zero,zero_mul]
  have ed (x) : |F x - G x| ≤ H x * (2*R x) := by
    refine diff_product S _ _ (fun j => E (x+s j)) (fun j => hit q (x+s j))
      (fun j _ => (deleted_bound pq hq hc hcq _).1) (fun j _ => (deleted_bound pq hq hc hcq _).2)
      (fun j _ => (hit_bounds ..).1) ?_
    intro j _ hn
    by_cases h : q ∣ x+s j
    · simp [hit,h]
    apply False.elim; apply hn
    rw [test,← sum_erase_add _ _ hq,hit,ite_eq_right h,sub_zero]; rfl
  have hn (x) : 0 ≤ H x := sum_nonneg fun _ _ => (hit_bounds ..).1
  have hr (x) : 0 ≤ R x := prod_nonneg fun _ _ => by unfold E; positivity
  have hpnt (x) : |c q*T x*F x - c q*T x*G x| ≤ 2*C * (|T x| * H x * R x) := by
    rw [← mul_sub,abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hcq q hq) (abs_nonneg _)) (ed x)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have eq : avg (periodOf Q) (fun x => c q*T x*F x) =
      avg (periodOf Q) (fun x => c q*T x*F x - c q*T x*G x) := by
    rw [avg,avg,sum_sub_distrib,sub_div,show (∑ x ∈ range (periodOf Q), c q*T x*G x) / _ = 0 from ez,sub_zero]
  change |avg (periodOf Q) (fun x => c q*T x*F x)| ≤ _
  rw [eq]
  apply (abs_avg_le ..).trans
  apply (avg_mono _ hpnt).trans
  rw [avg_smul, period_split pq hq (f := fun x => |T x| * H x)
    (by intro x y e; simp only [pt e,ph e]) pr, ← mul_assoc]
  have hfirst : avg q (fun x => |T x| * H x) ≤ ∑ j ∈ S, collision a (s j) q := by
    simp only [H,mul_sum]
    rw [avg_sum q S (fun j x => |T x| * hit q (x+s j))]
    exact sum_le_sum fun j _ => one_coordinate (pq q hq) _ _
  have pv (p) (h : p ∈ V) := pq p (mem_erase.mp h).2
  exact mul_le_mul (mul_le_mul_of_nonneg_left hfirst (by positivity)) (envelope s pv
    ((erase_subset q Q).trans hs) S hc) (div_nonneg (sum_nonneg fun x _ => hr x) (by positivity))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => collision_nonneg ..))

#print axioms centered_term
#print axioms envelope
end LeastPrimeBitBounds
