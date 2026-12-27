module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ThresholdCounting.Recover
open Finset Matrix

/-- Length of the reduced denominator and absolute numerator, charging one bit for zero. -/
def heightBits (q : ℚ) : ℕ := (Nat.log 2 q.den + 1) + (Nat.log 2 q.num.natAbs + 1)

private lemma ratio_height {q : ℚ} {a b : ℤ} {n : ℕ} (hb : b ≠ 0)
    (he : (b : ℚ) * q = a) (ha : a.natAbs ≤ 2 ^ n) (hd : b.natAbs ≤ 2 ^ n) :
    heightBits q ≤ 2 * (n + 1) := by
  have eq : q = (a : ℚ) / b := (eq_div_iff (by exact_mod_cast hb)).mpr (by rwa [mul_comm])
  rw [← Rat.divInt_eq_div] at eq
  obtain ⟨k, ka, kb⟩ := Rat.num_den_mk hb eq
  have hk : 0 < k.natAbs := Int.natAbs_pos.mpr (by intro g; simp [g] at kb; contradiction)
  rw [ka, Int.natAbs_mul] at ha
  rw [kb, Int.natAbs_mul, Int.natAbs_natCast] at hd
  have logBound : ∀ z : ℕ, k.natAbs * z ≤ 2 ^ n → Nat.log 2 z ≤ n := fun _ h =>
    (Nat.log_mono_right ((Nat.le_mul_of_pos_left _ hk).trans h)).trans_eq (Nat.log_pow (by decide) _)
  exact Nat.add_le_add (Nat.succ_le_succ (logBound _ hd)) (Nat.succ_le_succ (logBound _ ha))
    |>.trans_eq (two_mul _).symm

variable {s v r N : ℕ}

private lemma rank_bound (r : ℕ) : r ≤ 2 ^ (Nat.log 2 (r + 1) + 1) :=
  (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self (by decide) _).le

private lemma det_bound (Z : Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ i j, (Z i j).natAbs ≤ 2 ^ (N + N)) :
    Z.det.natAbs ≤ 2 ^ ((Nat.log 2 (r + 1) + 1 + (N + N)) * r) := by
  rw [Matrix.det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have step : ∀ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ • ∏ i, Z (σ i) i).natAbs ≤ (2 ^ (N + N)) ^ r := by
    intro σ
    rw [show (Equiv.Perm.sign σ • ∏ i, Z (σ i) i) =
        ((Equiv.Perm.sign σ : ℤ) * ∏ i, Z (σ i) i) from rfl,
      Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_prod]
    calc ∏ i, (Z (σ i) i).natAbs ≤ ∏ _i : Fin r, 2 ^ (N + N) :=
            Finset.prod_le_prod fun i _ => h _ _
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  refine (Finset.sum_le_sum (fun σ _ => step σ)).trans ?_
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
    pow_mul 2 (Nat.log 2 (r + 1) + 1 + (N + N)), pow_add 2 (Nat.log 2 (r + 1) + 1), mul_pow]
  exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (rank_bound r) r))

/-- The same positive multiplier clears every column, including the right hand side. -/
private lemma clear_entries (W : Matrix (Fin s) (Fin v) ℚ)
    (hW : ∑ i, ∑ j, heightBits (W i j) ≤ N) :
    ∃ (D : ℕ) (Z : Matrix (Fin s) (Fin v) ℤ), 0 < D ∧ D ≤ 2 ^ N ∧
      (∀ i j, (Z i j : ℚ) = (D : ℚ) * W i j) ∧ ∀ i j, (Z i j).natAbs ≤ 2 ^ (N + N) := by
  let D := ∏ i, ∏ j, (W i j).den
  have hD : D ≤ 2 ^ N := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hW)
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun i _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun j _ => (Nat.lt_pow_succ_log_self (by decide) _).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  let Z : Matrix (Fin s) (Fin v) ℤ := fun i j => ((D : ℚ) * W i j).num
  have hpos : 0 < D := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => (W i j).den_pos.ne')
  refine ⟨D, Z, hpos, hD, ?_⟩
  suffices ∀ i j, (Z i j : ℚ) = (D : ℚ) * W i j ∧ (Z i j).natAbs ≤ 2 ^ (N + N) from
    ⟨fun i j => (this i j).1, fun i j => (this i j).2⟩
  intro i j
  have hd : (W i j).den ∣ D :=
    dvd_trans (Finset.dvd_prod_of_mem (fun j => (W i j).den) (mem_univ j))
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (W i j).den) (mem_univ i))
  obtain ⟨m, hm⟩ := hd
  have hm' : m ≤ 2 ^ N := (Nat.le_mul_of_pos_left m (W i j).den_pos).trans (hm ▸ hD)
  have hq : heightBits (W i j) ≤ N := by
    refine le_trans ?_ hW
    exact (Finset.single_le_sum (f := fun j => heightBits (W i j)) (fun _ _ => Nat.zero_le _)
      (mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, heightBits (W i j))
        (fun _ _ => Nat.zero_le _) (mem_univ i))
  have e : (D : ℚ) * W i j = (((m : ℤ) * (W i j).num : ℤ) : ℚ) := by
    rw [hm]; push_cast
    rw [mul_comm ((W i j).den : ℚ) (m : ℚ), mul_assoc, Rat.den_mul_eq_num]
  change ((((D : ℚ) * W i j).num : ℚ) = _ ∧ ((D : ℚ) * W i j).num.natAbs ≤ _)
  rw [e, Rat.num_intCast, Int.natAbs_mul, Int.natAbs_natCast, pow_add]
  exact ⟨rfl, Nat.mul_le_mul hm' ((Nat.lt_pow_succ_log_self (by decide) _).le.trans
    (Nat.pow_le_pow_right (by decide) ((Nat.le_add_left ..).trans hq)))⟩

private lemma minor_cast {W : Matrix (Fin s) (Fin v) ℚ} {Z : Matrix (Fin s) (Fin v) ℤ}
    {D : ℕ} (h : ∀ i j, (Z i j : ℚ) = (D : ℚ) * W i j)
    (I : Fin r → Fin s) (J : Fin r → Fin v) :
    ((Z.submatrix I J).det : ℚ) = (D : ℚ) ^ r * (W.submatrix I J).det := by
  have e : (Int.castRingHom ℚ).mapMatrix (Z.submatrix I J) = (D : ℚ) • W.submatrix I J := by
    ext a b
    simpa using h (I a) (J b)
  have he := congrArg Matrix.det e
  rw [← RingHom.map_det, Matrix.det_smul, Fintype.card_fin] at he
  exact he

/-- Cramer numerators share a single determinant denominator, even for row evaluation. -/
theorem minor_heights (W : Matrix (Fin s) (Fin v) ℚ) (I : Fin r → Fin s) (J : Fin r → Fin v)
    (i : Fin s) (j : Fin v) (x : Fin r → ℚ)
    (hdet : (W.submatrix I J).det ≠ 0) (hx : (W.submatrix I J) *ᵥ x = fun k => W (I k) j)
    (hW : ∑ a, ∑ b, heightBits (W a b) ≤ N) :
    (∀ k, heightBits (x k) ≤ 2 * ((Nat.log 2 (r + 1) + 1 + (N + N)) * r + 1)) ∧
    heightBits (∑ k, W i (J k) * x k) ≤
      2 * ((Nat.log 2 (r + 1) + 1 + (N + N)) * (r + 1) + 1) := by
  obtain ⟨D, Z, hp, hD, hc, hz⟩ := clear_entries W hW
  let B := Nat.log 2 (r + 1) + 1 + (N + N)
  let d := (Z.submatrix I J).det
  let a := fun k => (Z.submatrix I (Function.update J k j)).det
  have hd : d ≠ 0 := by
    have h : (d : ℚ) ≠ 0 := by
      unfold d
      rw [minor_cast hc]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne')) hdet
    exact_mod_cast h
  have hd' : d.natAbs ≤ 2 ^ (B * r) := det_bound _ (fun _ _ => hz _ _)
  have ha : ∀ k, (a k).natAbs ≤ 2 ^ (B * r) := fun _ => det_bound _ (fun _ _ => hz _ _)
  have he : ∀ k, (d : ℚ) * x k = a k := by
    intro k
    have ec : W.submatrix I (Function.update J k j) =
        (W.submatrix I J).updateCol k (fun u => W (I u) j) := by
      ext u t
      by_cases h : t = k <;> simp [h]
    unfold a d
    rw [minor_cast hc, minor_cast hc, ec, ← Matrix.cramer_apply, ← hx,
      Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨fun k => ratio_height hd (he k) (ha k) hd', ?_⟩
  refine ratio_height (a := ∑ k, Z i (J k) * a k) (mul_ne_zero (Int.ofNat_ne_zero.mpr hp.ne') hd)
    ?_ ?_ ?_
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc, ← he, mul_mul_mul_comm]
  · refine (Int.natAbs_sum_le _ _).trans ?_
    have h : ∀ k, (Z i (J k) * a k).natAbs ≤ 2 ^ (N + N) * 2 ^ (B * r) := by
      intro k
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hz _ _) (ha k)
    refine (Finset.sum_le_sum (fun k _ => h k)).trans ?_
    change _ ≤ 2 ^ (B * (r + 1))
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_succ, add_comm (B * r),
      pow_add 2 B, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    unfold B
    rw [pow_add 2 (Nat.log 2 (r + 1) + 1)]
    exact Nat.mul_le_mul_right _ (rank_bound r)
  · change _ ≤ 2 ^ (B * (r + 1))
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_succ, add_comm (B * r), pow_add]
    exact Nat.mul_le_mul (hD.trans (Nat.pow_le_pow_right (by decide) (by unfold B; omega))) hd'

#print axioms minor_heights

end ThresholdCounting.Recover
