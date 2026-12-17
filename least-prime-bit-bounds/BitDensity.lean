module
public import BitNumerics
public import BitSquarefree
public import BitProgression

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.SieveModel
open Finset Real GrowingBudget AdaptiveDivisorBounds
open scoped Classical

structure Band (m k h : ℕ) (Q U : Finset ℕ) : Prop extends Valid m k h where
  part : Q ∪ U = primes (1024*window m k h)
  dj : Disjoint Q U
  high : ∀ p ∈ Q, 2^window m k h < p
  low : 1/1024 ≤ harmonic Q
  small : harmonic Q ≤ 1/16

variable {m k h : ℕ} {Q U : Finset ℕ}

def signed (Q U : Finset ℕ) (r x : ℕ) := test Q (fun _ => 1) (4*x+1) * W U r (4*x+1)
def payment (m k h : ℕ) (Q U : Finset ℕ) (x : Input m) :=
  light Q (number x) * (light U (number x) * W U (depth m h) (number x)) +
    if x ∈ repeats m (window m k h) then ((m:ℝ)+3) * (G U)^2 else 0

namespace Valid
variable (v : Valid m k h)
include v
lemma kr : (k:ℝ) ≤ m := by
  have h1 : (k:ℝ) ≤ h := by exact_mod_cast v.kh
  linarith [v.hm_small.1,Nat.cast_nonneg (α:=ℝ) h]
lemma rd : 32*(1024*window m k h) ≤ depth m h ∧ depth m h ≤ m ∧ 0 < depth m h := by
  have kp : 1 ≤ k := by have := v.hk;omega
  have hp : 1 ≤ h := by have := v.hh;omega
  refine ⟨?_,?_,by have := v.depth_bounds.1;omega⟩
  · nlinarith only [v.window_bounds.2,Nat.mul_le_mul_right (window m k h) kp,Nat.zero_le (window m k h)]
  · exact (Nat.le_mul_of_pos_left _ (show 0 < 128*h by positivity)).trans v.depth_bounds.2.1
lemma leak : (k:ℝ)*(4*((↑(1024*window m k h:ℕ):ℝ)/depth m h)^2) ≤ 1/2^30 := by
  have hp : 0 < depth m h := v.rd.2.2
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := v.hk;omega)
  have hd : (2:ℝ)^26*k*window m k h ≤ depth m h := by exact_mod_cast v.window_bounds.2
  push_cast; field_simp
  nlinarith only [pow_le_pow_left₀ (by positivity) hd 2,mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ k^2 by nlinarith) (sq_nonneg (window m k h:ℝ))]
lemma short_error : (k:ℝ)*((2:ℝ)^depth m h)^8 ≤ 2^m/2^32 := by
  have hp := v.pos
  have ht : (128:ℝ)*h*depth m h ≤ m := by exact_mod_cast v.depth_bounds.2.1
  have hh : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by have := v.hh;omega)
  apply (mul_le_mul_of_nonneg_right v.kr (by positivity)).trans
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow]
  push_cast
  have h1 := v.depth_bounds.2.2.2
  nlinarith only [h1,ht,log_two_le,v.large,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (depth m h)),
    mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α:=ℝ) (depth m h))]
lemma tail_error : (k:ℝ)*(8*2^m*(2/(2^window m k h+1))*(((m:ℝ)+3)*m^32)) ≤ 2^m/2^32 := by
  have hp := v.pos
  have hm : (m:ℝ)+3 ≤ (m:ℝ)^2 := by nlinarith [v.hm_small.2]
  have h1 : (2:ℝ)^36*m^35 ≤ 2^window m k h := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    push_cast
    linarith only [v.window_bounds.1,v.large,log_two_le,mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) (window m k h))]
  apply le_trans (b:=(m:ℝ)*(8*2^m*(2/(2^window m k h+1))*(m^2*m^32)))
  · gcongr; exact_mod_cast v.kr
  field_simp;linarith
end Valid

namespace Band
variable (b : Band m k h Q U)
include b
lemma pu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ 2^(1024*window m k h) :=
  prime_set (by rw [← b.part];exact subset_union_right)
lemma pq : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ 2^(1024*window m k h) :=
  prime_set (by rw [← b.part];exact subset_union_left)
lemma pu' : ∀ p ∈ U, Nat.Prime p := fun p hp => (b.pu p hp).1
lemma pq' : ∀ p ∈ Q, Nat.Prime p := fun p hp => (b.pq p hp).1
lemma bound (p : ℕ) (hp : p ∈ Q ∪ U) : Nat.Prime p ∧ p ≤ 2^depth m h := by
  obtain ⟨h1,h2⟩ := prime_set b.part.subset _ hp
  exact ⟨h1,h2.trans (Nat.pow_le_pow_right (by decide) (by have := b.rd.1; omega))⟩
lemma gu : G U ≤ (m:ℝ)^32 := by
  apply G_upper _ (by linarith [b.large])
  intro p hp
  obtain ⟨h1,h2⟩ := b.bound _ (mem_union_right _ hp)
  exact ⟨h1,h2.trans (Nat.pow_le_pow_right (by decide) b.rd.2.1)⟩
lemma qshort {f : ℕ → ℝ} {A : ℝ}
    (hf : Period (periodOf U) f) (ha : 0 ≤ A)
    (hs : Short (periodOf Q*periodOf U) A f) (hn : ∀ n, 0 ≤ f n) :
    (∑ x : Input m, light Q (number x) * f (number x)) ≤
      8*2^m * (harmonic Q * avg (periodOf U) f) + 2*(((2:ℝ)^depth m h)^2*A) := by
  have cop : (periodOf Q).Coprime (periodOf U) := Nat.Coprime.prod_left fun q hq =>
    Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes (b.pq' q hq) (b.pu' p hp)).mpr
      (fun h => disjoint_left.mp b.dj hq (h.symm ▸ hp))
  have s := light_short (fun p hp => b.bound p (mem_union_left U hp)) (dvd_mul_right (periodOf Q) (periodOf U))
  rw [← light_avg b.pq',← avg_mul (period_pos b.pq') (period_pos b.pu') cop (light_period Q) hf]
  exact sum_upper (mul_pos (period_pos b.pq') (period_pos b.pu')) (s.mul hs ha) (fun n => mul_nonneg (light_pos ..) (hn n))

lemma ushort {M : ℕ} (hd : periodOf U ∣ M) :
    Short M (((2:ℝ)^depth m h)^6) (fun n => light U n * W U (depth m h) n) := by
  have s := light_short (fun p hp => b.bound p (mem_union_right Q hp)) hd
  exact (s.mul (W_short b.pu' _ hd) (by positivity)).mono (by rw [← pow_add])

set_option maxHeartbeats 600000 in
lemma total_payment : (k:ℝ) * (∑ x, payment m k h Q U x) ≤ 2^m * G U / 2^24 := by
  have hg := G_ge b.pu'
  have gp : 0 ≤ G U := by linarith
  have kp : (0:ℝ) < k := by have := b.hk; exact_mod_cast (show 0 < k by omega)
  have hq : 0 ≤ harmonic Q := by linarith [b.low]
  have e := b.qshort (f:=fun n => light U n * W U (depth m h) n)
    (fun _ _ h => congrArg₂ (· * ·) (light_period U h) (W_period U _ h)) (by positivity)
    (b.ushort (dvd_mul_left _ _)) (fun n => mul_nonneg (light_pos ..) (W_pos ..))
  rw [← pow_add,show 2+6=8 by decide] at e
  have hr := W_light b.pu b.rd.2.2
  have em := mul_le_mul_of_nonneg_left hr (show 0 ≤ (k:ℝ)*(8*2^m)*harmonic Q by positivity)
  have hq' : harmonic Q ≤ 1 := by linarith [b.small]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul hq' b.leak (by positivity) zero_le_one)
    (show 0 ≤ (2:ℝ)^m*G U by positivity)
  have et := mul_le_mul_of_nonneg_right hg (show 0 ≤ (2:ℝ)^m by positivity)
  have r := mul_le_mul_of_nonneg_right (b.toValid.tail_error) gp
  have s := mul_le_mul (repeats_bound m (window m k h)) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right b.gu gp) (show 0 ≤ (m:ℝ)+3 by positivity)) (by positivity) (by positivity)
  unfold payment
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  linarith only [et,r,mul_le_mul_of_nonneg_left s kp.le,em,hh,b.short_error,mul_le_mul_of_nonneg_left e kp.le,
    show 0 ≤ (2:ℝ)^m*G U by positivity]

set_option maxHeartbeats 800000 in
lemma many : (2:ℝ)^m/8 ≤ (marks m (1024*window m k h)).card * G U := by
  let r := depth m h
  let H := marks m (1024*window m k h)
  have hg := G_ge b.pu'
  have gp : 0 < G U := by linarith
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := b.hk;omega)
  have hq : 0 ≤ harmonic Q := by linarith [b.low]
  have cp : Nat.Coprime 4 (periodOf U) := by
    apply Nat.Coprime.prod_right;intro p hp
    have hn := (mem_erase.mp (b.part.subset (mem_union_right _ hp))).1
    exact (show Nat.Coprime 2 p from (Nat.coprime_primes Nat.prime_two (b.pu' _ hp)).mpr hn.symm).pow_left 2
  have e := sum_lower (m:=m) (period_pos b.pu') cp (W_short b.pu' r (dvd_mul_left _ _)) (by positivity) (W_period U r)
  have e1 := b.qshort (W_period U r) (by positivity) (W_short b.pu' r (dvd_mul_left _ _)) (W_pos U r)
  have e2 := sum_upper (m:=m) (period_pos b.pu') (b.ushort (dvd_refl _)) (fun n => mul_nonneg (light_pos ..) (W_pos ..))
  have he (x : Input m) (_ : x ∈ univ) : W U r (number x) ≤
      light Q (number x)*W U r (number x) + light U (number x)*W U r (number x) +
        (if x ∈ H then (G U)^2 else 0) := by
    have hw := W_pos U r (number x)
    have hu := mul_nonneg (light_pos U (number x)) hw
    have hq' := mul_nonneg (light_pos Q (number x)) hw
    by_cases h : Rough U (number x)
    · by_cases h' : Rough Q (number x)
      · have hm : x ∈ H := mem_filter.mpr ⟨mem_univ _, by
          rw [← b.part];intro p hp;exact (mem_union.mp hp).elim (h' p) (h p)⟩
        rw [ite_eq_left hm]; linarith only [hu,hq',(W_rough b.pu b.rd.2.2 b.rd.1 h).2]
      split <;> linarith only [hu,mul_le_mul_of_nonneg_right (light_one h') hw,sq_nonneg (G U)]
    split <;> linarith only [hq',mul_le_mul_of_nonneg_right (light_one h) hw,sq_nonneg (G U)]
  have el := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at el
  obtain ⟨hlo,hhi⟩ := W_mean b.pu b.rd.2.2 b.rd.1
  have h1 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ (2:ℝ)^m by positivity)
  have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hhi hq).trans
    (mul_le_mul_of_nonneg_right b.small gp.le)) (show 0 ≤ (2:ℝ)^m by positivity)
  have h3 := mul_le_mul_of_nonneg_left ((W_light b.pu b.rd.2.2).trans (mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left (by positivity) kp).trans b.leak) gp.le)) (show 0 ≤ (2:ℝ)^m by positivity)
  have h4 : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  have h5 := (le_mul_of_one_le_left (by positivity) kp).trans b.short_error
  have h6 := mul_le_mul_of_nonneg_left hg (show 0 ≤ (2:ℝ)^m by positivity)
  apply le_of_mul_le_mul_right _ gp
  rw [show depth m h = r from rfl,← pow_add,show 2+4=6 by decide] at e1
  change _ ≤ (H.card:ℝ)*G U*G U
  linarith only [el,e,e1,e2,h1,h2,h3,h5,h6,show 0 ≤ (2:ℝ)^m by positivity,
    pow_le_pow_right₀ h4 (by decide : 6 ≤ 8),pow_le_pow_right₀ h4 (by decide : 4 ≤ 8)]
end Band
#print axioms Band.many
#print axioms Band.total_payment
end LeastPrimeBitBounds.SieveModel
