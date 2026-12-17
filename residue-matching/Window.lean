import Frequencies
import ReservePrimes

noncomputable section
namespace ResidueMatching
open Finset Filter Real

def segment (X : ℕ) := Ico (X/2) X
def lengthR (X : ℕ) := (X:ℝ)/2
def cutoff (n : ℕ) := ⌊√((2:ℝ)^n) / (2^16 * (n:ℝ)^3)⌋₊

def largePrime (X r : ℕ) := r.Prime ∧ √(X:ℝ) / 2 ≤ r ∧ (r:ℝ) ≤ 2*√(X:ℝ)

structure Scale (n X Q : ℕ) : Prop where
  n16 : 16 ≤ n
  Xeq : X = 2^n
  huge : n^16 ≤ X
  qpos : 0 < Q
  cut : 65536 * (Q:ℝ) * n^3 ≤ √(X:ℝ)
  primes : 2^n < (∏ p ∈ band n, p)^2

variable {n X Q : ℕ}
lemma scales : ∀ᶠ n : ℕ in atTop, Scale n (2^n) (cutoff n) := by
  filter_upwards [eventually_ge_atTop 16, poly_small 16, band_large] with n hn hx hp
  have h : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hz : (0:ℝ) < n := by linarith
  have hden : 0 < 2^16 * (n:ℝ)^3 := by positivity
  refine ⟨hn,rfl,hx,?_,?_,hp⟩
  · apply Nat.floor_pos.mpr
    rw [one_le_div hden, Real.le_sqrt (by positivity) (by positivity)]
    refine le_trans ?_ (by exact_mod_cast hx : (n:ℝ)^16 ≤ 2^n)
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) h 10
    calc
      _ = 2^32 * (n:ℝ)^6 := by ring
      _ ≤ (n:ℝ)^10*n^6 := by gcongr; exact le_trans (by norm_num) hpow
      _ = _ := by ring
  · have hfloor := (le_div_iff₀ hden).mp (Nat.floor_le (by positivity :
      0 ≤ √((2:ℝ)^n) / (2^16 * (n:ℝ)^3)))
    unfold cutoff; push_cast; linarith

namespace Scale
variable (s : Scale n X Q)
include s
lemma np : 0 < n := by have := s.n16; omega
lemma xp : 0 < X := by rw [s.Xeq]; positivity
lemma nr : (16:ℝ) ≤ n := by exact_mod_cast s.n16
lemma xr : (0:ℝ) < X := by exact_mod_cast s.xp
lemma enough : 64*n ≤ X := by
  refine le_trans ?_ s.huge
  calc
    _ ≤ n^2*n := by have := s.n16; gcongr; nlinarith
    _ = n^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_right s.np (by decide)
lemma blocks : X = 16*(X/16) := by
  have h : 16 ∣ X := by rw [s.Xeq]; exact pow_dvd_pow 2 (by have := s.n16; omega : 4 ≤ n)
  exact (Nat.mul_div_cancel' h).symm
lemma size : ((segment X).card:ℝ) = lengthR X := by
  rw [segment, Nat.card_Ico, lengthR, eq_div_iff (by norm_num)]
  exact_mod_cast (show (X-X/2)*2 = X by have := s.blocks; omega)
lemma qle : (Q:ℝ) ≤ √(X:ℝ) := by
  have h := s.nr
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) h 3
  nlinarith [s.cut, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) Q)]
lemma qsq : Q^2 ≤ X := by
  exact_mod_cast (Real.le_sqrt (by positivity : (0:ℝ) ≤ Q) (by positivity : (0:ℝ) ≤ X)).mp s.qle
lemma qX : Q ≤ X := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) s.qsq
lemma tiny : 10*(n:ℝ)^2*Q^2 * (128 * n^4) ≤ lengthR X := by
  have h := pow_le_pow_left₀ (by positivity) s.cut 2
  rw [Real.sq_sqrt (by positivity)] at h
  unfold lengthR
  linarith [show 0 ≤ (n:ℝ)^6*Q^2 by positivity]
end Scale

abbrev moment (X : ℕ) (f : ℕ → ℂ) (z : ℂ) := ∑ x ∈ segment X, z^x * f x
abbrev liftR (w : ℕ → ℝ) (x : ℕ) := (w x : ℂ)

def geom (z : ℂ) (k : ℕ) := ∑ i ∈ range k, z^i

private lemma shifted {J k A : ℕ} (hJ : 0 < J) (a : ℕ) (hlo : X/2 ≤ a)
    (hhi : a+A+k*J ≤ X) : ∃ w : ℕ → ℝ,
    (∀ x, 0 ≤ w x ∧ w x ≤ 2) ∧
    (∀ x, a+k*J ≤ x → x < a+A → w x = 2) ∧
    ∀ z : ℂ, moment X (liftR w) z = 2*z^a * geom z A * (geom z J / J)^k := by
  induction k generalizing a with
  | zero =>
    let t := Ico a (a+A)
    refine ⟨fun x => if x ∈ t then 2 else 0, fun x => by by_cases h : x ∈ t <;> simp [h], ?_, ?_⟩
    · intro x hx hx'
      have h : x ∈ t := mem_Ico.mpr ⟨by simpa using hx, hx'⟩
      simp [h]
    intro z
    have sub : t ⊆ segment X := by
      intro x hx; rw [mem_Ico] at hx; rw [segment,mem_Ico]; omega
    rw [moment, ← sum_subset sub (by intro x _ h; simp [liftR,h])]
    calc
      _ = ∑ x ∈ t, z^x * 2 := sum_congr rfl fun x hx => by simp [liftR,hx]
      _ = _ := by
        rw [← sum_mul, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, pow_zero, mul_one]
        simp_rw [pow_add]; rw [← mul_sum, geom]; ring
  | succ k ih =>
    rw [Nat.succ_mul] at hhi
    have ex (j : ℕ) (hj : j < J) := ih (a+j) (by omega) (by omega)
    choose! w hbd hp hw using ex
    refine ⟨fun x => (∑ j ∈ range J, w j x) / J, ?_, ?_, ?_⟩
    · intro x
      have hle := sum_le_card_nsmul (range J) (fun j => w j x) 2
        (fun j hj => (hbd j (mem_range.mp hj) x).2)
      constructor
      · exact div_nonneg (sum_nonneg fun j hj => (hbd j (mem_range.mp hj) x).1) (by positivity)
      rw [div_le_iff₀ (by positivity : (0:ℝ)<J)]; simpa [mul_comm] using hle
    · intro x hx hy
      rw [Nat.succ_mul] at hx
      rw [div_eq_iff (by positivity : (J:ℝ) ≠ 0)]
      have he (j) (hj : j ∈ range J) : w j x = 2 := by
        rw [mem_range] at hj; exact hp j hj x (by omega) (by omega)
      rw [sum_congr rfl he]; simp [mul_comm]
    intro z
    simp only [moment, liftR, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
      ← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
    have he (j) (hj : j ∈ range J) := hw j (mem_range.mp hj) z
    rw [sum_congr rfl he, pow_succ]
    simp_rw [pow_add, ← mul_assoc, ← sum_mul, ← mul_sum]
    unfold geom; ring

structure Window (n X : ℕ) (w : ℕ → ℝ) : Prop where
  bounds : ∀ x, 0 ≤ w x ∧ w x ≤ 2
  plateau : ∀ x, 5*X ≤ 8*x → 4*x < 3*X → w x = 2
  total : moment X (liftR w) 1 = lengthR X
  decay : ∀ {z : ℂ} {d : ℕ}, 0 < d → 4096*n*d ≤ X → z^d = 1 → z ≠ 1 →
    ‖moment X (liftR w) z‖ ≤ 1/(X:ℝ)^5

lemma smooth (s : Scale n X Q) : ∃ w, Window n X w := by
  let J := X/(32*n)
  let T := X/16
  have hn := s.np
  have hJ : 0 < J := Nat.div_pos (by have := s.enough; omega) (by omega)
  have hJ1 : n*J ≤ T := by
    have h := Nat.mul_div_le X (32*n)
    change 32*n*J ≤ X at h
    unfold T; nlinarith [s.blocks]
  have ht : X = 16*T := s.blocks
  obtain ⟨w,hb,hp,hm⟩ := shifted (X:=X) (k:=n) (A:=4*T) hJ (9*T) (by omega) (by omega)
  refine ⟨w, hb, fun x h h' => hp x (by omega) (by omega), ?_, ?_⟩
  · have hc : (J:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
    rw [hm]; simp [geom, hc, lengthR]
    have ht' : (X:ℂ) = 16*T := by exact_mod_cast ht
    rw [ht']; ring
  intro z d hd hdx hz hne
  have hnz := Complex.norm_eq_one_of_pow_eq_one hz hd.ne'
  have hlen : 64*d ≤ J := by
    rw [show J = X/(32*n) from rfl, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have hgeom : ‖geom z J / J‖ ≤ (1:ℝ)/64 := by
    rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h : ‖geom z J‖ ≤ d := by
      unfold geom; rw [range_eq_Ico]; exact (geometric _ _ hnz hne).trans (fee_bound hd hz)
    have hj : 64*(d:ℝ) ≤ J := by exact_mod_cast hlen
    linarith
  have hA : ‖geom z (4*T)‖ ≤ 4*(T:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hnz]
  rw [hm, norm_mul, norm_mul, norm_mul, norm_pow, hnz, one_pow, mul_one, norm_pow,
    Complex.norm_ofNat]
  calc
    _ ≤ (X:ℝ) * (1/64:ℝ)^n := by
      have ht' : (X:ℝ) = 16*T := by exact_mod_cast ht
      gcongr; linarith
    _ = _ := by
      rw [show (64:ℝ) = 2^6 by norm_num, div_pow, one_pow, pow_right_comm, s.Xeq]
      push_cast; field_simp
end ResidueMatching
