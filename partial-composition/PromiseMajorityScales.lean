module

public import PromiseAnnulusScale

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open PromiseGuard PromiseGuard.Annulus
variable {G : ℕ}

def B (G : ℕ) := (4^G:ℕ)^2

def L (G : ℕ) := threshold G (4^G)

def dim (G : ℕ) := B G * L G / 8

lemma B_large (h : Good G) : 24*G ≤ B G := by
  have a : G ≤ 4^G := (Nat.lt_pow_self (by decide)).le
  have b := good_d h
  exact (Nat.mul_le_mul (by omega : 24 ≤ 4^G) a).trans_eq (sq _).symm

lemma L_large (h : Good G) : 4^G ≤ L G := by
  have n : 100000 ≤ G := le_trans (by decide) h.large
  have := Nat.mul_le_mul_right (4^G) n
  unfold L threshold
  omega

lemma B_le_dim (h : Good G) : B G ≤ dim G := by
  have n : 8 ≤ L G := (show 8 ≤ 200000 by decide).trans ((good_d h).trans (L_large h))
  have := Nat.mul_le_mul_left (B G) n
  unfold dim
  omega

lemma dim_large (h : Good G) : 1000 ≤ dim G := by
  have g := h.large
  exact (show 1000 ≤ 24*G by omega).trans ((B_large h).trans (B_le_dim h))

lemma dim_upper (G : ℕ) : dim G ≤ 2^(8*G) := by
  have a : G ≤ (4:ℕ)^G := (Nat.lt_pow_self (by decide)).le
  have l : L G ≤ B G := (Nat.div_le_self _ _).trans ((Nat.mul_le_mul_right _ a).trans_eq (sq _).symm)
  calc
    dim G ≤ B G * L G := Nat.div_le_self _ _
    _ ≤ B G * B G := Nat.mul_le_mul_left _ l
    _ = 2^(8*G) := by
      have e : B G = (4^2)^G := by unfold B; rw [← pow_mul,← pow_mul,Nat.mul_comm G 2]
      rw [e,← mul_pow,← show (2:ℕ)^8 = 4^2*4^2 by decide,← pow_mul]

lemma aux_fit (h : Good G) : (dim G)^3 ≤ 2^(B G) := by
  apply (Nat.pow_le_pow_left (dim_upper G) 3).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := B_large h; omega)

lemma hidden_room (h : Good G) : 2*(G+1) + 2*B G*(L G/64) < dim G := by
  have a := Nat.mul_le_mul_left (B G) (Nat.div_mul_le_self (L G) 64)
  rw [← Nat.mul_assoc] at a
  have e : 8*B G ≤ B G * L G := by
    have p := (good_d h).trans (L_large h)
    rw [mul_comm 8]
    exact Nat.mul_le_mul_left _ (by omega)
  have p := B_large h
  have g := h.large
  unfold dim
  rw [Nat.mul_assoc 2 (B G)]
  omega

lemma main_scale (h : Good G) {v : ℕ} (p : 0 < v) :
    2*(dim G:ℝ)+2 ≤ ((2^(B G*v):ℕ):ℝ)*(PromiseGuard.radius (B G) v)^2/2 := by
  have e : ((2^(B G*v):ℕ):ℝ)*(PromiseGuard.radius (B G) v)^2 = (2:ℝ)^(((B G:ℝ)*v)/2) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,PromiseGuard.radius,← Real.rpow_natCast (2:ℝ) (B G*v),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    push_cast
    congr 1
    ring
  have base := B_large h
  have g := h.large
  have l := Nat.le_mul_of_pos_right (B G) p
  have t : 2*(8*G+3) ≤ B G * v := by omega
  have ex : (↑(8*G+3:ℕ):ℝ) ≤ ((B G:ℝ)*v)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
    exact_mod_cast t
  rw [e]
  have level := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ex
  rw [Real.rpow_natCast,pow_add] at level
  have dm : (dim G:ℝ) ≤ (2:ℝ)^(8*G) := by exact_mod_cast dim_upper G
  have dp : (1000:ℝ) ≤ dim G := by exact_mod_cast dim_large h
  linarith only [level,dm,dp]

lemma auxiliary_scale (h : Good G) :
    2*(dim G:ℝ)+2 ≤ (((dim G)^3:ℕ):ℝ)*(1/10)^2/2 := by
  have p : (1000:ℝ) ≤ dim G := by exact_mod_cast dim_large h
  have d : (1000:ℝ)^2 ≤ (dim G:ℝ)^2 := pow_le_pow_left₀ (by norm_num) p 2
  rw [Nat.cast_pow]
  linarith only [p,mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) (dim G))]

end PartialComposition.MajoritySeed
