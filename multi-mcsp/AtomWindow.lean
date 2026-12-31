module

public import AtomRowCode

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec

def window (s : ℕ) := Nat.clog 2 (Nat.clog 2 s)

private lemma cubic {b : ℕ} (large : 32 ≤ b) : 8*b^3 + 1 ≤ 2^(b-1) := by
  induction b,large using Nat.le_induction with
  | base => decide
  | succ b h ih =>
    rw [show b+1-1 = b-1+1 by omega,pow_succ 2 (b-1)]
    have a := Nat.mul_le_mul_right (b^2) h
    have c := Nat.mul_le_mul_right b h
    nlinarith only [a,c,ih,h]

private lemma pair {b m : ℕ} (size : m ≤ 2*b) : m.choose 2 ≤ 2*b^2 := by
  have h := Nat.mul_le_mul size ((Nat.sub_le m 1).trans size)
  rw [Nat.choose_two_right]
  rw [show 2*b*(2*b) = 4*b^2 by ring] at h
  omega

lemma first_window {s m v : ℕ} (large : 32 ≤ window s) (fit : v ≤ s) (width : m ≤ 2*window s) :
    modulus v m ≤ 2^(2*window s) := by
  let b := window s
  have hb : 32 ≤ b := large
  have l : Nat.clog 2 v ≤ 2^b := (Nat.clog_mono_right 2 fit).trans (Nat.le_pow_clog (by decide) _)
  have a : 4*b^2 ≤ 2^b := by
    have h := (cubic hb).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))
    have := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 3)
    omega
  have h : floorPrime v m ≤ 2*b^2 * 2^b :=
    max_le (by
      have : 0 < b := by omega
      apply Nat.succ_le_of_lt
      positivity) (Nat.mul_le_mul (pair width) l)
  exact ((modulus_spec v m).2.2.1.trans (Nat.mul_le_mul_left 2 h)).trans
    ((show 2*(2*b^2 * 2^b) = 4*b^2 * 2^b by ring).le.trans
      ((Nat.mul_le_mul_right _ a).trans_eq (by rw [← pow_add,two_mul])))

/-- Although the row count uses only small subsets, it is safe to test
    *all* second-field masks and count failures in a polynomial sweep. -/
lemma full_scan {s m v : ℕ} (large : 32 ≤ window s) (fit : v ≤ s) (width : m ≤ 2*window s) :
    2^second v m ≤ s := by
  let b := window s
  have hb : 32 ≤ b := large
  have l := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (first_window large fit width)
  have h : floorPrime (modulus v m) m ≤ 2*b^2 * (2*b) :=
    max_le (by
      have : 0 < b := by omega
      apply Nat.succ_le_of_lt
      positivity) (Nat.mul_le_mul (pair width) l)
  have q : second v m ≤ 8*b^3 :=
    ((modulus_spec _ _).2.2.1.trans (Nat.mul_le_mul_left 2 h)).trans_eq (by ring)
  have high : 2^(b-1) < Nat.clog 2 s := Nat.pow_lt_of_lt_clog (show b-1 < b by omega)
  have low : second v m < Nat.clog 2 s := by have := cubic hb; omega
  exact (Nat.pow_lt_of_lt_clog low).le

lemma scan_code {X : Type} {Γ : X → Env} {s m v : X → ℕ} (hs : N Γ s) (hv : N Γ v) (hm : N Γ m)
    (large : ∀ x, 32 ≤ window (s x)) (fit : ∀ x, v x ≤ s x) (width : ∀ x, m x ≤ 2*window (s x)) :
    N Γ (fun x => 2^second (v x) (m x)) :=
  (((modulus_code (modulus_code hv hm) hm).pow2 hs)).congr fun x =>
    min_eq_left (full_scan (large x) (fit x) (width x))

end Multi.UnorderedGap.Atoms
