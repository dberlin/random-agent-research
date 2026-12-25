module
public import SharedPool
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot.SharedPool
open Finset Polynomial Unbounded
open scoped Classical
noncomputable section

/-! ### Univariate shifted extrapolation helper -/

/-- Extrapolating a degree-`≤ n - 1` polynomial from `[C / n^2, C]` back to `1`
    loses at most a universal constant factor `15 / 2`. -/
private theorem line_bound_shifted {n : ℕ} (hn : 2 ≤ n) {C B : ℝ}
    (hC : (n : ℝ) ^ 2 ≤ C) (hB : 0 < B) {q : ℝ[X]} (deg : q.natDegree ≤ n - 1)
    (box : ∀ u, C / (n : ℝ) ^ 2 ≤ u → u ≤ C → |q.eval u| ≤ B) :
    |q.eval 1| ≤ (15 / 2) * B := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hC4 : (4 : ℝ) ≤ C := by nlinarith
  let b : ℝ := 1 / (n : ℝ) ^ 2
  let r : ℝ := 1 + 2 / ((n : ℝ) - 1)
  have bp : 0 < b := by unfold b; positivity
  have bs : b ≤ 1 / 2 := by unfold b; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have rp : 1 < r := lt_add_of_pos_right _ (div_pos (by norm_num) (by linarith))
  have reach : 2 * b ≤ (1 - b) * ((r - 1) ^ 2 / (2 * r)) := by
    rw [← mul_div_assoc (1 - b), le_div_iff₀ (by linarith : 0 < 2 * r)]
    apply le_of_eq
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    unfold b r; field_simp; ring
  have growth : r ^ (n - 1) ≤ 15 / 2 := by
    have e : r ^ (n - 1) ≤ Real.exp 2 := by
      simpa [r, Nat.cast_sub (show 1 ≤ n by omega)] using
        Real.one_add_div_pow_le_exp (m := n - 1) (x := 2)
          ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (by norm_num))
    refine e.trans ?_
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  let L : ℝ[X] := Polynomial.C 1 + Polynomial.C (C - 1) * Polynomial.X
  have hLdeg : L.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  let h : ℝ[X] := Polynomial.C (1 / B) * q.comp L
  have hhdeg : h.natDegree ≤ n - 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_comp_le.trans ?_
    calc q.natDegree * L.natDegree ≤ (n - 1) * 1 := Nat.mul_le_mul deg hLdeg
      _ = n - 1 := Nat.mul_one _
  have hunit : ∀ w : ℝ, b ≤ w → w ≤ 1 → |h.eval w| ≤ 1 := by
    intro w hbw hw1
    have hev : h.eval w = (1 / B) * q.eval (1 + (C - 1) * w) := by
      simp [h, L, eval_comp]
    rw [hev, abs_mul, abs_of_pos (div_pos one_pos hB), one_div, inv_mul_le_iff₀ hB, mul_one]
    apply box
    · have h1 : C / (n : ℝ) ^ 2 ≤ 1 + (C - 1) * b := by
        unfold b
        rw [div_le_iff₀ (by positivity)]
        have : (1 + (C - 1) * (1 / (n : ℝ) ^ 2)) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 + (C - 1) := by
          field_simp
        rw [this]; nlinarith
      nlinarith
    · nlinarith
  have est := (line_bound hhdeg bp.le bs rp reach hunit).trans growth
  have hev0 : h.eval 0 = (1 / B) * q.eval 1 := by simp [h, L, eval_comp]
  rw [hev0, abs_mul, abs_of_pos (div_pos one_pos hB), one_div, inv_mul_le_iff₀ hB] at est
  linarith

/-! ### Abstract bivariate slot-polynomial structure and the finite-box `Φ` contradiction -/

/-- A single-slot bivariate polynomial factor of budget `n`:
    - degree in `(c, t)` is at most `n`,
    - degree in `t` is at most `n - 1` (so for `n ≤ 1`, it is affine in `c` and independent of `t`). -/
private inductive FactorPoly (n : ℕ) : (ℝ × ℝ → ℝ) → Prop where
  | mon (a b : ℕ) (α : ℝ) (htot : a + b ≤ n) (ht : b ≤ n - 1) :
      FactorPoly n (fun p => α * p.1 ^ a * p.2 ^ b)
  | add {U V} : FactorPoly n U → FactorPoly n V → FactorPoly n (fun p => U p + V p)

private theorem FactorPoly.continuous {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : FactorPoly n f) :
    Continuous f := by
  induction hf with
  | mon a b α _ _ =>
    exact (continuous_const.mul (continuous_fst.pow a)).mul (continuous_snd.pow b)
  | add _ _ ih1 ih2 => exact ih1.add ih2

private theorem FactorPoly.affine_of_le_one {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : FactorPoly n f)
    (hn : n ≤ 1) : ∃ α β : ℝ, ∀ p : ℝ × ℝ, f p = α + β * p.1 := by
  induction hf with
  | add _ _ ih1 ih2 =>
    obtain ⟨a1, b1, h1⟩ := ih1
    obtain ⟨a2, b2, h2⟩ := ih2
    exact ⟨a1 + a2, b1 + b2, fun p => by dsimp only; rw [h1 p, h2 p]; ring⟩
  | mon a b α htot ht =>
    have hb : b = 0 := by omega
    subst hb
    rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
    · exact ⟨α, 0, fun p => by simp⟩
    · exact ⟨0, α, fun p => by simp⟩

private theorem FactorPoly.poly_snd {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : FactorPoly n f) (u : ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ n - 1 ∧ ∀ v : ℝ, q.eval v = f (u, v) := by
  induction hf with
  | add _ _ ih1 ih2 =>
    obtain ⟨q1, d1, e1⟩ := ih1
    obtain ⟨q2, d2, e2⟩ := ih2
    exact ⟨q1 + q2, (natDegree_add_le _ _).trans (max_le d1 d2), fun v => by
      simp [e1 v, e2 v]⟩
  | mon a b α _ ht =>
    refine ⟨Polynomial.C (α * u ^ a) * Polynomial.X ^ b, ?_, fun v => by simp [mul_assoc]⟩
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le b).trans ht)

/-- A leading-slot bivariate polynomial factor of total degree `≤ n` (after factoring out `c₀^d`). -/
private inductive LeadPoly (n : ℕ) : (ℝ × ℝ → ℝ) → Prop where
  | mon (a b : ℕ) (α : ℝ) (htot : a + b ≤ n) :
      LeadPoly n (fun p => α * p.1 ^ a * p.2 ^ b)
  | add {U V} : LeadPoly n U → LeadPoly n V → LeadPoly n (fun p => U p + V p)

private theorem LeadPoly.poly_snd {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : LeadPoly n f) (u : ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ v : ℝ, q.eval v = f (u, v) := by
  induction hf with
  | add _ _ ih1 ih2 =>
    obtain ⟨q1, d1, e1⟩ := ih1
    obtain ⟨q2, d2, e2⟩ := ih2
    exact ⟨q1 + q2, (natDegree_add_le _ _).trans (max_le d1 d2), fun v => by
      simp [e1 v, e2 v]⟩
  | mon a b α htot =>
    refine ⟨Polynomial.C (α * u ^ a) * Polynomial.X ^ b, ?_, fun v => by simp [mul_assoc]⟩
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le b).trans (by omega))

private theorem LeadPoly.poly_fst {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : LeadPoly n f) (v : ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ u : ℝ, q.eval u = f (u, v) := by
  induction hf with
  | add _ _ ih1 ih2 =>
    obtain ⟨q1, d1, e1⟩ := ih1
    obtain ⟨q2, d2, e2⟩ := ih2
    exact ⟨q1 + q2, (natDegree_add_le _ _).trans (max_le d1 d2), fun u => by
      simp [e1 u, e2 u]⟩
  | mon a b α htot =>
    refine ⟨Polynomial.C (α * v ^ b) * Polynomial.X ^ a, ?_, fun u => by simp; ring⟩
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le a).trans (by omega))

/-- Multi-slot bivariate polynomial `R(p₀; p₁, ..., p_k)` with total budget `≤ m`. -/
private inductive SlotPoly (k m : ℕ) : ((ℝ × ℝ) → (Fin k → ℝ × ℝ) → ℝ) → Prop where
  | term (α : ℝ) (n₀ : ℕ) (n : Fin k → ℕ) (L : ℝ × ℝ → ℝ) (P : Fin k → ℝ × ℝ → ℝ)
      (hL : LeadPoly n₀ L) (hP : ∀ j, FactorPoly (n j) (P j))
      (hsize : n₀ + ∑ j : Fin k, n j ≤ m) :
      SlotPoly k m (fun p₀ p => α * L p₀ * ∏ j : Fin k, P j (p j))
  | add {U V} : SlotPoly k m U → SlotPoly k m V →
      SlotPoly k m (fun p₀ p => U p₀ p + V p₀ p)

private theorem SlotPoly.sum {k m : ℕ} {I : Type} (s : Finset I)
    (F : I → (ℝ × ℝ) → (Fin k → ℝ × ℝ) → ℝ) (hF : ∀ i ∈ s, SlotPoly k m (F i)) :
    SlotPoly k m (fun p₀ p => ∑ i ∈ s, F i p₀ p) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using SlotPoly.term (k := k) (m := m) 0 0 (fun _ => 0)
      (fun _ => 0) (fun _ _ => 0)
      (by simpa using LeadPoly.mon (n := 0) 0 0 0 le_rfl)
      (fun _ => by simpa using FactorPoly.mon (n := 0) 0 0 0 le_rfl le_rfl)
      (by simp)
  | @insert i s hi ih =>
    have h1 := hF i (mem_insert_self i s)
    have h2 := ih (fun j hj => hF j (mem_insert_of_mem hj))
    convert h1.add h2 using 1
    funext p₀ p; rw [sum_insert hi]

private theorem SlotPoly.continuous_rest {k m : ℕ} {R : (ℝ × ℝ) → (Fin k → ℝ × ℝ) → ℝ}
    (hR : SlotPoly k m R) (p₀ : ℝ × ℝ) :
    Continuous (fun p : Fin k → ℝ × ℝ => R p₀ p) := by
  induction hR with
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | term α _ _ L P _ hP _ =>
    refine continuous_const.mul (continuous_finsetProd univ fun j _ => ?_)
    exact (hP j).continuous.comp (continuous_apply j)

private theorem SlotPoly.poly_lead_snd {k m : ℕ} {R : (ℝ × ℝ) → (Fin k → ℝ × ℝ) → ℝ}
    (hR : SlotPoly k m R) (u : ℝ) (p : Fin k → ℝ × ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ v : ℝ, q.eval v = R (u, v) p := by
  induction hR with
  | add _ _ ih1 ih2 =>
    obtain ⟨q1, d1, e1⟩ := ih1
    obtain ⟨q2, d2, e2⟩ := ih2
    exact ⟨q1 + q2, (natDegree_add_le _ _).trans (max_le d1 d2), fun v => by
      simp [e1 v, e2 v]⟩
  | term α n₀ n L P hL _ hsize =>
    obtain ⟨q, dq, eq⟩ := hL.poly_snd u
    let c : ℝ := α * ∏ j : Fin k, P j (p j)
    refine ⟨Polynomial.C c * q, (natDegree_C_mul_le _ _).trans (dq.trans (by omega)), fun v => ?_⟩
    simp only [eval_mul, eval_C, eq v, c]; ring

private theorem SlotPoly.poly_lead_fst {k m : ℕ} {R : (ℝ × ℝ) → (Fin k → ℝ × ℝ) → ℝ}
    (hR : SlotPoly k m R) (v : ℝ) (p : Fin k → ℝ × ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ u : ℝ, q.eval u = R (u, v) p := by
  induction hR with
  | add _ _ ih1 ih2 =>
    obtain ⟨q1, d1, e1⟩ := ih1
    obtain ⟨q2, d2, e2⟩ := ih2
    exact ⟨q1 + q2, (natDegree_add_le _ _).trans (max_le d1 d2), fun u => by
      simp [e1 u, e2 u]⟩
  | term α n₀ n L P hL _ hsize =>
    obtain ⟨q, dq, eq⟩ := hL.poly_fst v
    let c : ℝ := α * ∏ j : Fin k, P j (p j)
    refine ⟨Polynomial.C c * q, (natDegree_C_mul_le _ _).trans (dq.trans (by omega)), fun u => ?_⟩
    simp only [eval_mul, eval_C, eq u, c]; ring

private theorem SlotPoly.poly_slot_snd {k m : ℕ} {R : (ℝ × ℝ) → (Fin k → ℝ × ℝ) → ℝ}
    (hR : SlotPoly k m R) (p₀ : ℝ × ℝ) (p : Fin k → ℝ × ℝ) (i : Fin k) (u : ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ m ∧ ∀ v : ℝ, q.eval v = R p₀ (Function.update p i (u, v)) := by
  induction hR with
  | add _ _ ih1 ih2 =>
    obtain ⟨q1, d1, e1⟩ := ih1
    obtain ⟨q2, d2, e2⟩ := ih2
    exact ⟨q1 + q2, (natDegree_add_le _ _).trans (max_le d1 d2), fun v => by
      simp [e1 v, e2 v]⟩
  | term α n₀ n L P _ hP hsize =>
    obtain ⟨q, dq, eq⟩ := (hP i).poly_snd u
    have hni : n i ≤ m :=
      ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (Nat.le_add_left _ n₀)).trans hsize
    let c : ℝ := α * L p₀ * ∏ j ∈ univ.erase i, P j (p j)
    refine ⟨Polynomial.C c * q, (natDegree_C_mul_le _ _).trans (dq.trans (by omega)), fun v => ?_⟩
    simp only [eval_mul, eval_C, eq v, c]
    rw [← mul_prod_erase univ (fun j => P j (Function.update p i (u, v) j)) (mem_univ i),
      Function.update_self]
    have hrest : ∏ j ∈ univ.erase i, P j (Function.update p i (u, v) j) =
        ∏ j ∈ univ.erase i, P j (p j) := by
      apply prod_congr rfl; intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [hrest]; ring

private def pt3 {k : ℕ} (a : ℝ) (c t : Fin k → ℝ) (z : Fin k → Fin 3) (j : Fin k) : ℝ × ℝ :=
  if z j = 0 then (0, t j)
  else if z j = 1 then (1, a)
  else (c j, t j)

private def wΦ {k : ℕ} (C : ℝ) (c : Fin k → ℝ) (z : Fin k → Fin 3) : ℝ :=
  ∏ j : Fin k, if z j = 0 then c j - 1 else if z j = 1 then 2 * C else 1

private def wμ {k : ℕ} (c : Fin k → ℝ) (z : Fin k → Fin 3) : ℝ :=
  ∏ j : Fin k, if z j = 0 then c j - 1 else if z j = 1 then -(c j) else 1

private def phiMass {k : ℕ} (a C : ℝ) (Q : (Fin k → ℝ × ℝ) → ℝ) (c t : Fin k → ℝ) : ℝ :=
  ∑ z : Fin k → Fin 3, wΦ C c z * Q (pt3 a c t z)

private theorem SlotPoly.cancel3 {k m : ℕ} {R : (ℝ × ℝ) → (Fin k → ℝ × ℝ) → ℝ}
    (hR : SlotPoly k m R) (hlow : m < 2 * k) (a : ℝ) (p₀ : ℝ × ℝ) (c t : Fin k → ℝ) :
    ∑ z : Fin k → Fin 3, wμ c z * R p₀ (pt3 a c t z) = 0 := by
  induction hR with
  | add _ _ ih1 ih2 =>
    simp only [mul_add, sum_add_distrib, ih1, ih2, add_zero]
  | term α n₀ n L P _ hP hsize =>
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, n j₀ ≤ 1 := by
      by_contra! hge
      have hsum : 2 * k ≤ ∑ j : Fin k, n j := by
        calc 2 * k = ∑ _j : Fin k, 2 := by simp [mul_comm]
          _ ≤ ∑ j : Fin k, n j := sum_le_sum fun j _ => hge j
      omega
    obtain ⟨u₀, u₁, haff⟩ := (hP j₀).affine_of_le_one hj₀
    let g (j : Fin k) (s : Fin 3) : ℝ :=
      (if s = 0 then c j - 1 else if s = 1 then -(c j) else 1) *
        P j (if s = 0 then (0, t j) else if s = 1 then (1, a) else (c j, t j))
    have hzero : ∑ s : Fin 3, g j₀ s = 0 := by
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      rw [Fin.sum_univ_three]
      simp only [g, ite_true, h10, h20, h21, ite_false, haff]
      ring
    calc
      ∑ z : Fin k → Fin 3, wμ c z * (α * L p₀ * ∏ j : Fin k, P j (pt3 a c t z j))
          = (α * L p₀) * ∑ z : Fin k → Fin 3, ∏ j : Fin k, g j (z j) := by
            rw [mul_sum]
            apply sum_congr rfl; intro z _
            unfold wμ g pt3
            rw [prod_mul_distrib]; ring
      _ = (α * L p₀) * ∏ j : Fin k, ∑ s : Fin 3, g j s := by
            rw [Fintype.prod_sum (κ := fun _ : Fin k => Fin 3) g]
      _ = 0 := by rw [prod_eq_zero (mem_univ j₀) hzero, mul_zero]

set_option maxHeartbeats 400000 in
/-- Core finite-box contradiction for `SlotPoly` of budget `m < 2 * k` and exponent `d ≥ 2`. -/
private theorem general_pin_contradiction {k d m : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    (hlow : m < 2 * k) {a C : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hC_ge : (2 * k : ℝ) ^ 2 ≤ C)
    (ha_small : a * (2 * k : ℝ) ^ 2 ≤ 1 / 16)
    (hbudget : 30 * (k : ℝ) * (2 * k : ℝ) ^ 4 / C +
      16 * (k : ℝ) * C * a * (2 * k : ℝ) ^ 2 < 2 / 3)
    {R : (ℝ × ℝ) → (Fin k → ℝ × ℝ) → ℝ} (hR : SlotPoly k m R)
    (hpos : ∀ p : Fin k → ℝ × ℝ,
      (∀ j, 0 ≤ (p j).1 ∧ (p j).1 ≤ C ∧ a ≤ (p j).2 ∧ (p j).2 ≤ 1) →
      0 < R (1, 0) p)
    (hdom : ∀ (p : Fin k → ℝ × ℝ),
      (∀ j, 0 ≤ (p j).1 ∧ (p j).1 ≤ C ∧ a ≤ (p j).2 ∧ (p j).2 ≤ 1) →
      ∀ i : Fin k,
        (p i).1 ^ d * |R (p i) (Function.update p i (1, 0))| < R (1, 0) p) :
    False := by
  let n : ℕ := 2 * k
  have hn2 : 2 ≤ n := by omega
  have hnr : (n : ℝ) = 2 * (k : ℝ) := by unfold n; push_cast; ring
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hC4 : (4 : ℝ) ≤ C := by nlinarith
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have hCpos : 0 < C := by linarith
  let Q (p : Fin k → ℝ × ℝ) : ℝ := R (1, 0) p
  -- Compact box `[1, C]^k × [a, 1]^k`:
  let boxC : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 1 C)
  let boxT : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ => Set.Icc a 1)
  let box := boxC ×ˢ boxT
  have hcomp : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hne : box.Nonempty :=
    ⟨(fun _ => C, fun _ => a), ⟨fun _ _ => ⟨hC1, le_rfl⟩, fun _ _ => ⟨le_rfl, ha1⟩⟩⟩
  have hcont_phi : Continuous (fun ct : (Fin k → ℝ) × (Fin k → ℝ) => phiMass a C Q ct.1 ct.2) := by
    unfold phiMass
    apply continuous_finsetSum; intro z _
    apply Continuous.mul
    · unfold wΦ
      apply continuous_finsetProd; intro j _
      split
      · exact (continuous_apply j |>.comp continuous_fst).sub continuous_const
      · exact continuous_const
    · refine (hR.continuous_rest (1, 0)).comp (continuous_pi fun j => ?_)
      unfold pt3
      split
      · exact continuous_const.prodMk (continuous_apply j |>.comp continuous_snd)
      · split
        · exact continuous_const
        · exact (continuous_apply j |>.comp continuous_fst).prodMk
            (continuous_apply j |>.comp continuous_snd)
  obtain ⟨⟨cstar, tstar⟩, hmem, hmax⟩ := hcomp.exists_isMaxOn hne hcont_phi.continuousOn
  have hcstar : ∀ j, 1 ≤ cstar j ∧ cstar j ≤ C := fun j => hmem.1 j (Set.mem_univ j)
  have htstar : ∀ j, a ≤ tstar j ∧ tstar j ≤ 1 := fun j => hmem.2 j (Set.mem_univ j)
  let M : ℝ := phiMass a C Q cstar tstar
  have hpt_valid (c t : Fin k → ℝ) (hc : ∀ j, 1 ≤ c j ∧ c j ≤ C) (ht : ∀ j, a ≤ t j ∧ t j ≤ 1)
      (z : Fin k → Fin 3) :
      ∀ j, 0 ≤ (pt3 a c t z j).1 ∧ (pt3 a c t z j).1 ≤ C ∧
        a ≤ (pt3 a c t z j).2 ∧ (pt3 a c t z j).2 ≤ 1 := by
    intro j; unfold pt3
    split
    · exact ⟨le_rfl, hCpos.le, (ht j).1, (ht j).2⟩
    · split
      · exact ⟨zero_le_one, hC1, le_rfl, ha1⟩
      · exact ⟨by linarith [(hc j).1], (hc j).2, (ht j).1, (ht j).2⟩
  have hwΦ_nn (c : Fin k → ℝ) (hc : ∀ j, 1 ≤ c j ∧ c j ≤ C) (z : Fin k → Fin 3) :
      0 ≤ wΦ C c z := by
    unfold wΦ
    apply prod_nonneg; intro j _
    split
    · linarith [(hc j).1]
    · split <;> positivity
  -- `M > 0` because the `z = fun _ => 2` term has weight `1` and positive `Q`:
  have hMpos : 0 < M := by
    have hterm : 0 < wΦ C cstar (fun _ => 2) * Q (pt3 a cstar tstar (fun _ => 2)) := by
      have hw1 : wΦ C cstar (fun _ => 2) = 1 := by
        unfold wΦ; apply prod_eq_one; intro j _; simp
      rw [hw1, one_mul]
      exact hpos _ (hpt_valid cstar tstar hcstar htstar _)
    have hle : wΦ C cstar (fun _ => 2) * Q (pt3 a cstar tstar (fun _ => 2)) ≤ M :=
      single_le_sum (f := fun z => wΦ C cstar z * Q (pt3 a cstar tstar z))
        (fun z _ => mul_nonneg (hwΦ_nn cstar hcstar z) (hpos _ (hpt_valid cstar tstar hcstar htstar z)).le)
        (mem_univ _)
    linarith
  -- Step 2 & 3: Add `2` copies of the vanishing 3-point sum to get `(2/3) * M ≤ ∑_{∃ j, z j = 1} ...`:
  let has1 (z : Fin k → Fin 3) : Prop := ∃ j : Fin k, z j = 1
  have hgap : (2 / 3) * M ≤ ∑ z ∈ univ.filter has1, wΦ C cstar z * Q (pt3 a cstar tstar z) := by
    have hcancel : ∑ z : Fin k → Fin 3, wμ cstar z * Q (pt3 a cstar tstar z) = 0 :=
      hR.cancel3 hlow a (1, 0) cstar tstar
    have hcomb : M = ∑ z : Fin k → Fin 3, (wΦ C cstar z + 2 * wμ cstar z) * Q (pt3 a cstar tstar z) := by
      simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hcancel, mul_zero, add_zero]
      rfl
    have hno1 (z : Fin k → Fin 3) (hz : ¬ has1 z) : wμ cstar z = wΦ C cstar z := by
      unfold wμ wΦ
      apply prod_congr rfl; intro j _
      have hj : z j ≠ 1 := fun e => hz ⟨j, e⟩
      simp [hj]
    have hhas1_nn (z : Fin k → Fin 3) (hz : has1 z) : 0 ≤ wΦ C cstar z + 2 * wμ cstar z := by
      obtain ⟨j₁, hj₁⟩ := hz
      have habs : 2 * |wμ cstar z| ≤ wΦ C cstar z := by
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        unfold wμ wΦ
        rw [Finset.abs_prod, ← mul_prod_erase _ _ (mem_univ j₁),
          ← mul_prod_erase _ _ (mem_univ j₁), hj₁]
        simp only [h10, ite_false, ite_true, abs_neg,
          abs_of_nonneg (by linarith [(hcstar j₁).1] : 0 ≤ cstar j₁)]
        rw [← mul_assoc]
        apply mul_le_mul
        · linarith [(hcstar j₁).2]
        · have hprod_le : ∀ (s : Finset (Fin k)) (f g : Fin k → ℝ),
              (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) → ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
            intro s f g hf hfg
            induction s using Finset.induction_on with
            | empty => simp
            | @insert x s hx ih =>
              rw [prod_insert hx, prod_insert hx]
              exact mul_le_mul (hfg x (mem_insert_self x s))
                (ih (fun j hj => hf j (mem_insert_of_mem hj)) (fun j hj => hfg j (mem_insert_of_mem hj)))
                (prod_nonneg fun j hj => hf j (mem_insert_of_mem hj))
                ((hf x (mem_insert_self x s)).trans (hfg x (mem_insert_self x s)))
          apply hprod_le
          · intro j _; exact abs_nonneg _
          · intro j _
            split
            · rw [abs_of_nonneg (by linarith [(hcstar j).1])]
            · split
              · rw [abs_neg, abs_of_nonneg (by linarith [(hcstar j).1])]; linarith [(hcstar j).2]
              · norm_num
        · exact prod_nonneg fun _ _ => abs_nonneg _
        · positivity
      linarith [(abs_le.mp (le_of_eq rfl : |wμ cstar z| ≤ |wμ cstar z|)).1]
    have hle_M : 3 * (∑ z ∈ univ.filter (fun z => ¬ has1 z),
        wΦ C cstar z * Q (pt3 a cstar tstar z)) ≤ M := by
      rw [hcomb, ← sum_filter_add_sum_filter_not univ has1]
      have h1 : 0 ≤ ∑ z ∈ univ.filter has1,
          (wΦ C cstar z + 2 * wμ cstar z) * Q (pt3 a cstar tstar z) :=
        sum_nonneg fun z hz => mul_nonneg (hhas1_nn z (mem_filter.mp hz).2)
          (hpos _ (hpt_valid cstar tstar hcstar htstar z)).le
      have h2 : ∑ z ∈ univ.filter (fun z => ¬ has1 z),
          (wΦ C cstar z + 2 * wμ cstar z) * Q (pt3 a cstar tstar z) =
          3 * ∑ z ∈ univ.filter (fun z => ¬ has1 z), wΦ C cstar z * Q (pt3 a cstar tstar z) := by
        rw [mul_sum]
        apply sum_congr rfl; intro z hz
        rw [hno1 z (mem_filter.mp hz).2]; ring
      linarith
    have hsplit : M = (∑ z ∈ univ.filter has1, wΦ C cstar z * Q (pt3 a cstar tstar z)) +
        (∑ z ∈ univ.filter (fun z => ¬ has1 z), wΦ C cstar z * Q (pt3 a cstar tstar z)) := by
      unfold M phiMass
      exact (sum_filter_add_sum_filter_not univ has1 _).symm
    linarith
  -- Step 4: Count each `z` with `has1 z` once for each `i` with `z i = 1`, then shift `z i` from `1` to `2`:
  let A (i : Fin k) (v : ℝ) : ℝ :=
    ∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 2),
      wΦ C cstar z * Q (Function.update (pt3 a cstar tstar z) i (1, v))
  have hcount : (2 / 3) * M ≤ (2 * C) * ∑ i : Fin k, A i a := by
    refine hgap.trans ?_
    have h1 : ∑ z ∈ univ.filter has1, wΦ C cstar z * Q (pt3 a cstar tstar z) ≤
        ∑ i : Fin k, ∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 1),
          wΦ C cstar z * Q (pt3 a cstar tstar z) := by
      have hrewrite : ∑ i : Fin k, ∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 1),
            wΦ C cstar z * Q (pt3 a cstar tstar z) =
          ∑ z : Fin k → Fin 3, ((univ.filter (fun i : Fin k => z i = 1)).card : ℝ) *
            (wΦ C cstar z * Q (pt3 a cstar tstar z)) := by
        simp only [sum_filter]
        rw [sum_comm]
        apply sum_congr rfl; intro z _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [hrewrite, sum_filter]
      apply sum_le_sum; intro z _
      have hterm_nn : 0 ≤ wΦ C cstar z * Q (pt3 a cstar tstar z) :=
        mul_nonneg (hwΦ_nn cstar hcstar z) (hpos _ (hpt_valid cstar tstar hcstar htstar z)).le
      split
      · rename_i hz
        obtain ⟨j₁, hj₁⟩ := hz
        have hcard : (1 : ℝ) ≤ ((univ.filter (fun i : Fin k => z i = 1)).card : ℝ) := by
          exact_mod_cast card_pos.mpr ⟨j₁, mem_filter.mpr ⟨mem_univ j₁, hj₁⟩⟩
        nlinarith
      · exact mul_nonneg (Nat.cast_nonneg _) hterm_nn
    refine h1.trans (le_of_eq ?_)
    rw [mul_sum]
    apply sum_congr rfl; intro i _
    rw [mul_sum]
    refine Finset.sum_bij (fun z _ => Function.update z i 2) ?_ ?_ ?_ ?_
    · intro z _; exact mem_filter.mpr ⟨mem_univ _, by simp⟩
    · intro z1 hz1 z2 hz2 heq
      funext j
      by_cases hji : j = i
      · subst hji; exact (mem_filter.mp hz1).2.trans (mem_filter.mp hz2).2.symm
      · have := congrFun heq j; simpa [hji] using this
    · intro z' hz'
      refine ⟨Function.update z' i 1, mem_filter.mpr ⟨mem_univ _, by simp⟩, ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji; simp [(mem_filter.mp hz').2]
      · simp [hji]
    · intro z hz
      have hzi : z i = 1 := (mem_filter.mp hz).2
      have hw : wΦ C cstar z = (2 * C) * wΦ C cstar (Function.update z i 2) := by
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        unfold wΦ
        rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i),
          hzi, Function.update_self]
        simp only [h10, h20, h21, ite_false, ite_true, one_mul]
        congr 1
        apply prod_congr rfl; intro j hj
        rw [Function.update_of_ne (mem_erase.mp hj).1]
      have hpt : pt3 a cstar tstar z =
          Function.update (pt3 a cstar tstar (Function.update z i 2)) i (1, a) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [pt3, hzi]
        · simp [pt3, hji]
      rw [hw, hpt, mul_assoc]
  -- Key sub-sum bound: for `u ∈ [1, C]` and `v ∈ [a, 1]`, the `z i = 2` sum of `Q` is `≤ M`:
  have hsubsum (i : Fin k) (u v : ℝ) (hu1 : 1 ≤ u) (huC : u ≤ C) (hva : a ≤ v) (hv1 : v ≤ 1) :
      ∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 2),
        wΦ C cstar z * Q (Function.update (pt3 a cstar tstar z) i (u, v)) ≤ M := by
    let c' := Function.update cstar i u
    let t' := Function.update tstar i v
    have hc' : ∀ j, 1 ≤ c' j ∧ c' j ≤ C := fun j => by
      by_cases hji : j = i
      · subst hji; simpa [c'] using And.intro hu1 huC
      · simpa [c', hji] using hcstar j
    have ht' : ∀ j, a ≤ t' j ∧ t' j ≤ 1 := fun j => by
      by_cases hji : j = i
      · subst hji; simpa [t'] using And.intro hva hv1
      · simpa [t', hji] using htstar j
    have hle_phi : phiMass a C Q c' t' ≤ M := by
      have hmem' : (c', t') ∈ box := Set.mk_mem_prod (fun j _ => hc' j) (fun j _ => ht' j)
      exact hmax hmem'
    refine le_trans ?_ hle_phi
    unfold phiMass
    have hrewrite : ∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 2),
          wΦ C cstar z * Q (Function.update (pt3 a cstar tstar z) i (u, v)) =
        ∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 2),
          wΦ C c' z * Q (pt3 a c' t' z) := by
      apply sum_congr rfl; intro z hz
      have hzi : z i = 2 := (mem_filter.mp hz).2
      have hw : wΦ C cstar z = wΦ C c' z := by
        unfold wΦ
        apply prod_congr rfl; intro j _
        by_cases hji : j = i
        · subst hji; simp [hzi]
        · simp [c', hji]
      have hpt : Function.update (pt3 a cstar tstar z) i (u, v) = pt3 a c' t' z := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [pt3, c', t', hzi]
        · simp [pt3, c', t', hji]
      rw [hw, hpt]
    rw [hrewrite]
    exact sum_le_univ_sum_of_nonneg fun z =>
      mul_nonneg (hwΦ_nn c' hc' z) (hpos _ (hpt_valid c' t' hc' ht' z)).le
  -- Step 5: Bound `A i a` for each `i : Fin k`!
  have hAi_bound (i : Fin k) :
      A i a ≤ (15 * ((n : ℝ) ^ 2 / C) ^ d + 8 * a * (n : ℝ) ^ 2) * M := by
    -- Step 5a: `|A i 0 - A i a| ≤ 8 * a * n^2 * M` via `signed_pin`
    have hA_poly : ∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ v, q.eval v = A i v := by
      choose q dq eq using fun z : Fin k → Fin 3 =>
        hR.poly_slot_snd (1, 0) (pt3 a cstar tstar z) i 1
      refine ⟨∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 2),
          Polynomial.C (wΦ C cstar z) * q z, ?_, fun v => ?_⟩
      · refine (natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun z _ => (natDegree_C_mul_le _ _).trans ((dq z).trans (by omega))⟩
      · change (evalRingHom v) _ = _
        rw [map_sum]
        simp only [coe_evalRingHom, eval_mul, eval_C, eq, A, Q]
    obtain ⟨qA, dqA, eqA⟩ := hA_poly
    have hA_box (v : ℝ) (hva : a ≤ v) (hv1 : v ≤ 1) : 0 < A i v ∧ A i v ≤ M := by
      constructor
      · unfold A
        apply sum_pos'
        · intro z hz
          have hvalid : ∀ j, 0 ≤ (Function.update (pt3 a cstar tstar z) i (1, v) j).1 ∧
              (Function.update (pt3 a cstar tstar z) i (1, v) j).1 ≤ C ∧
              a ≤ (Function.update (pt3 a cstar tstar z) i (1, v) j).2 ∧
              (Function.update (pt3 a cstar tstar z) i (1, v) j).2 ≤ 1 := by
            intro j; by_cases hji : j = i
            · subst hji; simpa using And.intro hC1 (And.intro hva hv1)
            · simpa [hji] using hpt_valid cstar tstar hcstar htstar z j
          exact mul_nonneg (hwΦ_nn cstar hcstar z) (hpos _ hvalid).le
        · refine ⟨fun _ => 2, mem_filter.mpr ⟨mem_univ _, rfl⟩, ?_⟩
          have hw1 : wΦ C cstar (fun _ => 2) = 1 := by
            unfold wΦ; apply prod_eq_one; intro j _; simp
          rw [hw1, one_mul]
          apply hpos; intro j; by_cases hji : j = i
          · subst hji; simpa using And.intro hC1 (And.intro hva hv1)
          · simpa [hji] using hpt_valid cstar tstar hcstar htstar (fun _ => 2) j
      · exact hsubsum i 1 v le_rfl hC1 hva hv1
    have hA_diff : |A i 0 - A i a| ≤ 8 * a * (n : ℝ) ^ 2 * M := by
      have hpin := Triangle.signed_pin hn2 ha (by rw [hnr]; exact ha_small) hMpos dqA (by
        intro v hva hv1
        rw [eqA v, eqA a]
        have h1 := hA_box v hva hv1
        have h2 := hA_box a le_rfl ha1
        rw [abs_le]; constructor <;> linarith)
      rwa [eqA 0, eqA a] at hpin
    -- Step 5b: Define `B u v` and bound `|B 1 0| = |A i 0| ≤ 15 * (n^2 / C)^d * M`
    let B (u v : ℝ) : ℝ :=
      ∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 2),
        wΦ C cstar z * R (u, v) (Function.update (pt3 a cstar tstar z) i (1, 0))
    have hAB : A i 0 = B 1 0 := rfl
    let E : ℝ := ((n : ℝ) ^ 2 / C) ^ d * M
    have hEpos : 0 < E := by unfold E; positivity
    have hB_box (u v : ℝ) (hu_lo : C / (n : ℝ) ^ 2 ≤ u) (hu_hi : u ≤ C)
        (hva : a ≤ v) (hv1 : v ≤ 1) : |B u v| ≤ E := by
      have hu1 : 1 ≤ u := by
        have : 1 ≤ C / (n : ℝ) ^ 2 := by rw [one_le_div (by positivity)]; rw [hnr]; exact hC_ge
        linarith
      have hupos : 0 < u := by linarith
      have hsum_le : u ^ d * |B u v| ≤ M := by
        calc u ^ d * |B u v|
            ≤ u ^ d * ∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 2),
                |wΦ C cstar z * R (u, v) (Function.update (pt3 a cstar tstar z) i (1, 0))| :=
              mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg hupos.le d)
          _ = ∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 2),
                wΦ C cstar z * (u ^ d * |R (u, v) (Function.update (pt3 a cstar tstar z) i (1, 0))|) := by
              rw [mul_sum]
              apply sum_congr rfl; intro z _
              rw [abs_mul, abs_of_nonneg (hwΦ_nn cstar hcstar z)]; ring
          _ ≤ ∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 2),
                wΦ C cstar z * Q (Function.update (pt3 a cstar tstar z) i (u, v)) := by
              apply sum_le_sum; intro z _
              apply mul_le_mul_of_nonneg_left _ (hwΦ_nn cstar hcstar z)
              let p := Function.update (pt3 a cstar tstar z) i (u, v)
              have hp : ∀ j, 0 ≤ (p j).1 ∧ (p j).1 ≤ C ∧ a ≤ (p j).2 ∧ (p j).2 ≤ 1 := by
                intro j; by_cases hji : j = i
                · subst hji; simpa [p] using And.intro hupos.le (And.intro hu_hi (And.intro hva hv1))
                · simpa [p, hji] using hpt_valid cstar tstar hcstar htstar z j
              have hd1 := hdom p hp i
              have hpi : p i = (u, v) := by simp [p]
              have hupd : Function.update p i (1, 0) =
                  Function.update (pt3 a cstar tstar z) i (1, 0) := by
                simp [p]
              rw [hpi, hupd] at hd1
              exact hd1.le
          _ ≤ M := hsubsum i u v hu1 hu_hi hva hv1
      have hpow : (C / (n : ℝ) ^ 2) ^ d ≤ u ^ d :=
        pow_le_pow_left₀ (by positivity) hu_lo d
      have hdiv : |B u v| ≤ M / u ^ d := (le_div_iff₀ (pow_pos hupos d)).mpr (by linarith)
      refine hdiv.trans ?_
      unfold E
      rw [div_pow, div_mul_eq_mul_div, mul_comm, div_le_div_iff₀ (pow_pos hupos d) (pow_pos hCpos d)]
      calc M * C ^ d = M * ((C / (n : ℝ) ^ 2) ^ d * ((n : ℝ) ^ 2) ^ d) := by
            rw [div_pow, div_mul_cancel₀ _ (by positivity)]
        _ ≤ M * (u ^ d * ((n : ℝ) ^ 2) ^ d) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) hMpos.le
        _ = M * ((n : ℝ) ^ 2) ^ d * u ^ d := by ring
    -- Extrapolate `v → 0` for each `u ∈ [C / n^2, C]`:
    have hB0_box (u : ℝ) (hu_lo : C / (n : ℝ) ^ 2 ≤ u) (hu_hi : u ≤ C) : |B u 0| ≤ 2 * E := by
      have hBv_poly : ∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ v, q.eval v = B u v := by
        choose q dq eq using fun z : Fin k → Fin 3 =>
          hR.poly_lead_snd u (Function.update (pt3 a cstar tstar z) i (1, 0))
        refine ⟨∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 2),
            Polynomial.C (wΦ C cstar z) * q z, ?_, fun v => ?_⟩
        · refine (natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          exact ⟨Nat.zero_le _, fun z _ => (natDegree_C_mul_le _ _).trans ((dq z).trans (by omega))⟩
        · change (evalRingHom v) _ = _
          rw [map_sum]
          simp only [coe_evalRingHom, eval_mul, eval_C, eq, B]
      obtain ⟨qB, dqB, eqB⟩ := hBv_poly
      have hpin := Triangle.signed_pin hn2 ha (by rw [hnr]; exact ha_small)
        (by positivity : 0 < 2 * E) dqB (by
          intro v hva hv1
          rw [eqB v, eqB a]
          have h1 := abs_le.mp (hB_box u v hu_lo hu_hi hva hv1)
          have h2 := abs_le.mp (hB_box u a hu_lo hu_hi le_rfl ha1)
          rw [abs_le]; constructor <;> linarith)
      rw [eqB 0, eqB a] at hpin
      have h16 : 8 * a * (n : ℝ) ^ 2 * (2 * E) ≤ E := by
        have : 16 * a * (n : ℝ) ^ 2 ≤ 1 := by rw [hnr]; linarith
        nlinarith
      have hba := abs_le.mp (hB_box u a hu_lo hu_hi le_rfl ha1)
      have hdiff := abs_le.mp (hpin.trans h16)
      rw [abs_le]; constructor <;> linarith
    -- Extrapolate `u → 1` using `line_bound_shifted`:
    have hB10 : |B 1 0| ≤ 15 * E := by
      have hBu_poly : ∃ q : ℝ[X], q.natDegree ≤ n - 1 ∧ ∀ u, q.eval u = B u 0 := by
        choose q dq eq using fun z : Fin k → Fin 3 =>
          hR.poly_lead_fst 0 (Function.update (pt3 a cstar tstar z) i (1, 0))
        refine ⟨∑ z ∈ univ.filter (fun z : Fin k → Fin 3 => z i = 2),
            Polynomial.C (wΦ C cstar z) * q z, ?_, fun u => ?_⟩
        · refine (natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          exact ⟨Nat.zero_le _, fun z _ => (natDegree_C_mul_le _ _).trans ((dq z).trans (by omega))⟩
        · change (evalRingHom u) _ = _
          rw [map_sum]
          simp only [coe_evalRingHom, eval_mul, eval_C, eq, B]
      obtain ⟨qU, dqU, eqU⟩ := hBu_poly
      have hsh := line_bound_shifted hn2 (C := C) (by rw [hnr]; exact hC_ge)
        (by positivity : 0 < 2 * E) dqU (by
          intro u hu1 hu2; rw [eqU u]; exact hB0_box u hu1 hu2)
      rw [eqU 1] at hsh
      linarith
    -- Combine Step 5a and Step 5b:
    have h1 := abs_le.mp hA_diff
    have h2 := abs_le.mp (hAB.symm ▸ hB10)
    unfold E at h2
    linarith
  -- Step 6: Sum over `i : Fin k` and contradict `hbudget`:
  have hsum_A : ∑ i : Fin k, A i a ≤
      (k : ℝ) * ((15 * ((n : ℝ) ^ 2 / C) ^ d + 8 * a * (n : ℝ) ^ 2) * M) := by
    calc ∑ i : Fin k, A i a
        ≤ ∑ _i : Fin k, (15 * ((n : ℝ) ^ 2 / C) ^ d + 8 * a * (n : ℝ) ^ 2) * M :=
          sum_le_sum fun i _ => hAi_bound i
      _ = (k : ℝ) * ((15 * ((n : ℝ) ^ 2 / C) ^ d + 8 * a * (n : ℝ) ^ 2) * M) := by
          simp [Finset.card_univ]
  have hpow_le : ((n : ℝ) ^ 2 / C) ^ d ≤ ((n : ℝ) ^ 2 / C) ^ 2 := by
    have hle1 : (n : ℝ) ^ 2 / C ≤ 1 := by
      rw [div_le_one hCpos]; rw [hnr]; exact hC_ge
    exact pow_le_pow_of_le_one (by positivity) hle1 hd
  have hfinal : (2 / 3) * M ≤
      (30 * (k : ℝ) * (n : ℝ) ^ 4 / C + 16 * (k : ℝ) * C * a * (n : ℝ) ^ 2) * M := by
    have h1 := hcount.trans (mul_le_mul_of_nonneg_left hsum_A (by positivity))
    have h2 : (2 * C) * ((k : ℝ) * ((15 * ((n : ℝ) ^ 2 / C) ^ d + 8 * a * (n : ℝ) ^ 2) * M)) ≤
        (2 * C) * ((k : ℝ) * ((15 * ((n : ℝ) ^ 2 / C) ^ 2 + 8 * a * (n : ℝ) ^ 2) * M)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hMpos.le
      linarith
    have h3 : (2 * C) * ((k : ℝ) * ((15 * ((n : ℝ) ^ 2 / C) ^ 2 + 8 * a * (n : ℝ) ^ 2) * M)) =
        (30 * (k : ℝ) * (n : ℝ) ^ 4 / C + 16 * (k : ℝ) * C * a * (n : ℝ) ^ 2) * M := by
      field_simp; ring
    linarith
  have hcancelM : 2 / 3 ≤ 30 * (k : ℝ) * (n : ℝ) ^ 4 / C + 16 * (k : ℝ) * C * a * (n : ℝ) ^ 2 :=
    le_of_mul_le_mul_right hfinal hMpos
  rw [hnr] at hcancelM
  linarith

/-! ### Scaled row-cloud helpers (local copies of private helpers from `SharedPool.lean`) -/

variable {G A : Type} [Fintype G] [Fintype A]

private theorem lawC_sum' (c p : ℝ) (f : Cube A → ℝ) :
    ∑ x, lawC c p x * f x = (1 - c / ((Fintype.card A : ℝ) * p)) * f (fun _ => false) +
      (c / ((Fintype.card A : ℝ) * p)) * (∑ x, (∏ a, coin p (x a)) * f x) := by
  simp only [lawC, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  simp

private theorem lawC_mass' (c p : ℝ) : ∑ x : Cube A, lawC c p x = 1 := by
  have total : ∑ x : Cube A, ∏ a, coin p (x a) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun _ b => coin p b)]
    apply prod_eq_one; intro a _; simp [coin]
  simpa only [mul_one, total, sub_add_cancel] using lawC_sum' c p (fun _ : Cube A => 1)

private theorem lawC_atom' {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) (one : p ≤ 1)
    (room : 2 * c ≤ (Fintype.card A : ℝ) * p) :
    (∀ x : Cube A, 0 ≤ lawC c p x) ∧ 1 / 2 ≤ lawC c p (fun _ : A => false) := by
  have bpos : 0 ≤ (Fintype.card A : ℝ) * p := by positivity
  have hhalf : c / ((Fintype.card A : ℝ) * p) ≤ 1 / 2 := by
    by_cases hz : (Fintype.card A : ℝ) * p = 0
    · rw [hz, div_zero]; norm_num
    · rw [div_le_iff₀ (lt_of_le_of_ne bpos (Ne.symm hz))]; linarith
  have hnn : 0 ≤ c / ((Fintype.card A : ℝ) * p) := div_nonneg hc bpos
  have tail (x : Cube A) : 0 ≤ (c / ((Fintype.card A : ℝ) * p)) * (∏ a, coin p (x a)) := by
    apply mul_nonneg hnn
    apply prod_nonneg; intro a _; unfold coin; split <;> linarith
  constructor
  · intro x; apply add_nonneg _ (tail x)
    exact mul_nonneg (by linarith) (by split <;> norm_num)
  · unfold lawC; rw [ite_eq_left rfl, mul_one]
    exact le_add_of_le_of_nonneg (by linarith) (tail _)

private def indA' (a : A) (x : Cube A) : ℝ := if x a then 1 else 0
private def monA' (s : Finset A) (x : Cube A) : ℝ := ∏ a ∈ s, indA' a x

private theorem coin_monA' (s : Finset A) (p : ℝ) :
    ∑ x : Cube A, (∏ a, coin p (x a)) * monA' s x = p ^ s.card := by
  let W := fun (a : A) (b : Bool) => coin p b * (if a ∈ s then if b then 1 else 0 else 1)
  have e (a : A) : ∑ b, W a b = if a ∈ s then p else 1 := by
    by_cases h : a ∈ s <;> simp [W, coin, h]
  calc
    _ = ∑ x : Cube A, ∏ a, W a (x a) := by
      apply sum_congr rfl; intro x _
      simp only [W, prod_mul_distrib, ← prod_filter, monA', indA']
      simp
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ => Bool) W]
      simp only [e, ← prod_filter]
      simp

private theorem lawC_monA' [Nonempty A] (s : Finset A) {c p : ℝ} (hp : 0 < p) :
    ∑ x : Cube A, lawC c p x * monA' s x =
      if s = ∅ then 1 else (c / (Fintype.card A : ℝ)) * p ^ (s.card - 1) := by
  by_cases hs : s = ∅
  · subst hs; simp [monA', lawC_mass']
  · rw [ite_eq_right hs, lawC_sum', coin_monA']
    obtain ⟨a₀, ha₀⟩ := nonempty_iff_ne_empty.mpr hs
    have h0 : monA' s (fun _ => false) = 0 := prod_eq_zero ha₀ (by simp [indA'])
    rw [h0, mul_zero, zero_add]
    have hcard : 1 ≤ s.card := card_pos.mpr ⟨a₀, ha₀⟩
    have hb : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hp' : p ^ s.card = p * p ^ (s.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hcard]
    rw [hp']
    field_simp

private theorem Scaled.mono' {n m : ℕ} {U : Cube G → ℝ → ℝ → ℝ} (h : Scaled G n U) (hle : n ≤ m) :
    Scaled G m U := by
  induction h with
  | term k j g hg tot tb => exact Scaled.term k j g hg (tot.trans hle) (tb.trans (by omega))
  | add _ _ ih1 ih2 => exact ih1.add ih2

private theorem Scaled.smul' {n : ℕ} {U : Cube G → ℝ → ℝ → ℝ} (a : ℝ) (h : Scaled G n U) :
    Scaled G n (fun y c t => a * U y c t) := by
  induction h with
  | term k j g hg tot tb =>
    convert Scaled.term k j (fun y => a * g y) (hg.smul a) tot tb using 1
    funext y c t; ring
  | add _ _ ih1 ih2 =>
    convert ih1.add ih2 using 1
    funext y c t; ring

private theorem Scaled.mul' {n₁ n₂ : ℕ} {U V : Cube G → ℝ → ℝ → ℝ}
    (h1 : Scaled G n₁ U) (h2 : Scaled G n₂ V) :
    Scaled G (n₁ + n₂) (fun y c t => U y c t * V y c t) := by
  induction h1 with
  | add _ _ ih1 ih2 =>
    convert ih1.add ih2 using 1
    funext y c t; ring
  | term k₁ j₁ g₁ hg₁ tot₁ tb₁ =>
    induction h2 with
    | add _ _ jh1 jh2 =>
      convert jh1.add jh2 using 1
      funext y c t; ring
    | term k₂ j₂ g₂ hg₂ tot₂ tb₂ =>
      have hterm := Scaled.term (G := G) (n := n₁ + n₂) (k₁ + k₂) (j₁ + j₂)
        (fun y => g₁ y * g₂ y) (hg₁.mul hg₂) (by omega) (by omega)
      convert hterm using 1
      funext y c t; rw [pow_add, pow_add]; ring

private theorem Scaled.prod' {I : Type} (s : Finset I) (n : I → ℕ)
    (U : I → Cube G → ℝ → ℝ → ℝ) (hU : ∀ i ∈ s, Scaled G (n i) (U i)) :
    Scaled G (∑ i ∈ s, n i) (fun y c t => ∏ i ∈ s, U i y c t) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using Scaled.term (G := G) (n := 0) 0 0 (fun _ => 1) (Deg.constant 1) le_rfl le_rfl
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have h1 := hU i (mem_insert_self i s)
    have h2 := ih (fun j hj => hU j (mem_insert_of_mem hj))
    convert h1.mul' h2 using 1
    funext y c t; rw [prod_insert hi]

private theorem group_scaled_line' [Nonempty A] (g : G) {n : ℕ} {f : Cube (Bool × A) → ℝ}
    (deg : Deg (ordinary (Bool × A)).coord n f) :
    ∃ H : Cube G → ℝ → ℝ → ℝ, Scaled G n H ∧
      (∀ y, H y 1 0 = ∑ a : A, uni A * f (fun ca => decide (ca = (y g, a)))) ∧
      (∀ y c p, 0 < p → H y c p = ∑ x : Cube A, lawC c p x *
        f (fun ca => if ca.1 = y g then x ca.2 else false)) := by
  let indBA (ca : Bool × A) (x : Cube (Bool × A)) : ℝ := if x ca then 1 else 0
  let monBA (s : Finset (Bool × A)) (x : Cube (Bool × A)) : ℝ := ∏ ca ∈ s, indBA ca x
  have base (ca : Bool × A) : Deg indBA 1 (fun x => (ordinary (Bool × A)).coord ca (id x)) := by
    convert ((Deg.var (x := indBA) ca).smul 2).sub (Deg.constant 1) using 1
    funext x; change sgn (x ca) = 2 * indBA ca x - 1
    cases h : x ca <;> norm_num [indBA, sgn, h]
  have b : Deg indBA n f := by simpa using deg.subst id base
  let Good (d : ℕ) (h : Cube (Bool × A) → ℝ) : Prop :=
    ∃ H : Cube G → ℝ → ℝ → ℝ, Scaled G d H ∧
      (∀ y, H y 1 0 = ∑ a : A, uni A * h (fun ca => decide (ca = (y g, a)))) ∧
      (∀ y c p, 0 < p → H y c p = ∑ x : Cube A, lawC c p x *
        h (fun ca => if ca.1 = y g then x ca.2 else false))
  have mon_good (α : ℝ) (s : Finset (Bool × A)) :
      Good s.card (fun x => α * monBA s x) := by
    by_cases hs : s = ∅
    · subst hs
      refine ⟨fun _ _ _ => α, ?_, ?_, ?_⟩
      · simpa using Scaled.term (G := G) (n := 0) 0 0 (fun _ => α) (Deg.constant α) le_rfl le_rfl
      · intro y; simp only [monBA, prod_empty, mul_one]; rw [← sum_mul, uniform, one_mul]
      · intro y c p _; simp only [monBA, prod_empty, mul_one]; rw [← sum_mul, lawC_mass', one_mul]
    · by_cases hT : ∀ ca ∈ s, ca.1 = true
      · let sA : Finset A := s.image Prod.snd
        have hcard : sA.card = s.card := card_image_of_injOn fun u hu v hv heq =>
          Prod.ext ((hT u hu).trans (hT v hv).symm) heq
        have hsA : sA ≠ ∅ := fun e => hs (Finset.image_eq_empty.mp e)
        let gfun (y : Cube G) : ℝ := α * uni A * (if y g then 1 else 0)
        have hgfun : Deg (ordinary G).coord 1 gfun :=
          (affine_bool (fun b => if b then (1 : ℝ) else 0) g).smul (α * uni A)
        refine ⟨fun y c t => gfun y * c ^ 1 * t ^ (s.card - 1), ?_, ?_, ?_⟩
        · exact Scaled.term 1 (s.card - 1) gfun hgfun
            (by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs); omega) le_rfl
        · intro y
          have h1 : (∑ a : A, uni A * (α * monBA s (fun ca => decide (ca = (y g, a))))) =
              gfun y * 1 ^ 1 * (0 : ℝ) ^ (s.card - 1) := by
            cases hy : y g with
            | false =>
              obtain ⟨ca₀, hca₀⟩ := nonempty_iff_ne_empty.mpr hs
              have hzero (a : A) : monBA s (fun ca => decide (ca = (false, a))) = 0 :=
                prod_eq_zero hca₀ (by
                  have hne : ca₀ ≠ (false, a) := fun e => by
                    have := hT ca₀ hca₀; rw [e] at this; exact Bool.false_ne_true this
                  simp [indBA, hne])
              simp [gfun, hy, hzero]
            | true =>
              by_cases h1c : s.card = 1
              · obtain ⟨⟨b₀, a₀⟩, hmem⟩ := Finset.card_eq_one.mp h1c
                have hb₀ : b₀ = true := hT (b₀, a₀) (by rw [hmem]; simp)
                subst hb₀
                rw [h1c, Nat.sub_self, pow_zero, pow_one, mul_one, sum_eq_single a₀]
                · simp [gfun, hy, hmem, monBA, indBA]; ring
                · intro a _ hne; simp [hmem, monBA, indBA, Ne.symm hne]
                · intro h; exact absurd (mem_univ _) h
              · have hge2 : 1 < s.card := by
                  have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs); omega
                rw [zero_pow (by omega), mul_zero]
                apply sum_eq_zero; intro a _
                have hzero : monBA s (fun ca => decide (ca = (true, a))) = 0 := by
                  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hge2
                  by_cases h1 : u = (true, a)
                  · exact prod_eq_zero hv (by
                      have hne : v ≠ (true, a) := fun e => huv (h1.trans e.symm)
                      simp [indBA, hne])
                  · exact prod_eq_zero hu (by simp [indBA, h1])
                rw [hzero, mul_zero, mul_zero]
          exact h1.symm
        · intro y c p hp
          cases hy : y g with
          | false =>
            obtain ⟨ca₀, hca₀⟩ := nonempty_iff_ne_empty.mpr hs
            have hzero (x : Cube A) :
                monBA s (fun ca => if ca.1 = false then x ca.2 else false) = 0 :=
              prod_eq_zero hca₀ (by simp [indBA, hT ca₀ hca₀])
            simp only [gfun, hy, Bool.false_eq_true, ite_false, mul_zero, zero_mul]
            symm; apply sum_eq_zero; intro x _; rw [hzero x, mul_zero, mul_zero]
          | true =>
            have hmon (x : Cube A) :
                monBA s (fun ca => if ca.1 = true then x ca.2 else false) = monA' sA x := by
              unfold monBA monA' sA
              rw [prod_image (fun u hu v hv heq =>
                Prod.ext ((hT u hu).trans (hT v hv).symm) heq)]
              apply prod_congr rfl; intro ca hca; simp [indBA, indA', hT ca hca]
            simp only [hmon, ← mul_assoc]
            have hcomm : ∀ x : Cube A, lawC c p x * α * monA' sA x =
                α * (lawC c p x * monA' sA x) := fun _ => by ring
            simp only [hcomm, ← mul_sum, lawC_monA' sA hp, ite_eq_right hsA, hcard]
            unfold gfun uni; simp [hy]; ring
      · by_cases hF : ∀ ca ∈ s, ca.1 = false
        · let sA : Finset A := s.image Prod.snd
          have hcard : sA.card = s.card := card_image_of_injOn fun u hu v hv heq =>
            Prod.ext ((hF u hu).trans (hF v hv).symm) heq
          have hsA : sA ≠ ∅ := fun e => hs (Finset.image_eq_empty.mp e)
          let gfun (y : Cube G) : ℝ := α * uni A * (if y g then 0 else 1)
          have hgfun : Deg (ordinary G).coord 1 gfun :=
            (affine_bool (fun b => if b then (0 : ℝ) else 1) g).smul (α * uni A)
          refine ⟨fun y c t => gfun y * c ^ 1 * t ^ (s.card - 1), ?_, ?_, ?_⟩
          · exact Scaled.term 1 (s.card - 1) gfun hgfun
              (by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs); omega) le_rfl
          · intro y
            have h1 : (∑ a : A, uni A * (α * monBA s (fun ca => decide (ca = (y g, a))))) =
                gfun y * 1 ^ 1 * (0 : ℝ) ^ (s.card - 1) := by
              cases hy : y g with
              | true =>
                obtain ⟨ca₀, hca₀⟩ := nonempty_iff_ne_empty.mpr hs
                have hzero (a : A) : monBA s (fun ca => decide (ca = (true, a))) = 0 :=
                  prod_eq_zero hca₀ (by
                    have hne : ca₀ ≠ (true, a) := fun e => by
                      have := hF ca₀ hca₀; rw [e] at this; exact Bool.false_ne_true this.symm
                    simp [indBA, hne])
                simp [gfun, hy, hzero]
              | false =>
                by_cases h1c : s.card = 1
                · obtain ⟨⟨b₀, a₀⟩, hmem⟩ := Finset.card_eq_one.mp h1c
                  have hb₀ : b₀ = false := hF (b₀, a₀) (by rw [hmem]; simp)
                  subst hb₀
                  rw [h1c, Nat.sub_self, pow_zero, pow_one, mul_one, sum_eq_single a₀]
                  · simp [gfun, hy, hmem, monBA, indBA]; ring
                  · intro a _ hne; simp [hmem, monBA, indBA, Ne.symm hne]
                  · intro h; exact absurd (mem_univ _) h
                · have hge2 : 1 < s.card := by
                    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs); omega
                  rw [zero_pow (by omega), mul_zero]
                  apply sum_eq_zero; intro a _
                  have hzero : monBA s (fun ca => decide (ca = (false, a))) = 0 := by
                    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hge2
                    by_cases h1 : u = (false, a)
                    · exact prod_eq_zero hv (by
                        have hne : v ≠ (false, a) := fun e => huv (h1.trans e.symm)
                        simp [indBA, hne])
                    · exact prod_eq_zero hu (by simp [indBA, h1])
                  rw [hzero, mul_zero, mul_zero]
            exact h1.symm
          · intro y c p hp
            cases hy : y g with
            | true =>
              obtain ⟨ca₀, hca₀⟩ := nonempty_iff_ne_empty.mpr hs
              have hzero (x : Cube A) :
                  monBA s (fun ca => if ca.1 = true then x ca.2 else false) = 0 :=
                prod_eq_zero hca₀ (by simp [indBA, hF ca₀ hca₀])
              simp only [gfun, hy, ite_true, mul_zero, zero_mul]
              symm; apply sum_eq_zero; intro x _; rw [hzero x, mul_zero, mul_zero]
            | false =>
              have hmon (x : Cube A) :
                  monBA s (fun ca => if ca.1 = false then x ca.2 else false) = monA' sA x := by
                unfold monBA monA' sA
                rw [prod_image (fun u hu v hv heq =>
                  Prod.ext ((hF u hu).trans (hF v hv).symm) heq)]
                apply prod_congr rfl; intro ca hca; simp [indBA, indA', hF ca hca]
              simp only [hmon, ← mul_assoc]
              have hcomm : ∀ x : Cube A, lawC c p x * α * monA' sA x =
                  α * (lawC c p x * monA' sA x) := fun _ => by ring
              simp only [hcomm, ← mul_sum, lawC_monA' sA hp, ite_eq_right hsA, hcard]
              unfold gfun uni; simp [hy]; ring
        · push Not at hT hF
          obtain ⟨u, hu, huF⟩ := hT
          obtain ⟨v, hv, hvT⟩ := hF
          refine ⟨fun _ _ _ => 0, ?_, ?_, ?_⟩
          · simpa using Scaled.term (G := G) (n := s.card) 0 0 (fun _ => 0)
              (Deg.constant 0) (Nat.zero_le _) (Nat.zero_le _)
          · intro y
            symm; apply sum_eq_zero; intro a _
            have hz : monBA s (fun ca => decide (ca = (y g, a))) = 0 := by
              cases hy : y g with
              | true =>
                have hne : u ≠ (true, a) := fun e => huF (by rw [e])
                exact prod_eq_zero hu (by simp [indBA, hne])
              | false =>
                have hne : v ≠ (false, a) := fun e => hvT (by rw [e])
                exact prod_eq_zero hv (by simp [indBA, hne])
            dsimp only; rw [hz, mul_zero, mul_zero]
          · intro y c p _
            symm; apply sum_eq_zero; intro x _
            have hz : monBA s (fun ca => if ca.1 = y g then x ca.2 else false) = 0 := by
              cases hy : y g with
              | true => exact prod_eq_zero hu (by simp [indBA, huF])
              | false => exact prod_eq_zero hv (by simp [indBA, hvT])
            dsimp only; rw [hz, mul_zero, mul_zero]
  have hmon_insert (s : Finset (Bool × A)) (ca : Bool × A) (x : Cube (Bool × A)) :
      monBA (insert ca s) x = indBA ca x * monBA s x := by
    by_cases h : ca ∈ s
    · rw [insert_eq_of_mem h]
      by_cases e : x ca = true
      · simp [indBA, e]
      · have z : monBA s x = 0 := prod_eq_zero h (by simp [indBA, e])
        rw [z, mul_zero]
    · exact prod_insert h
  let P (m : ℕ) (h : Cube (Bool × A) → ℝ) : Prop :=
    ∀ s : Finset (Bool × A), Good (m + s.card) (fun x => h x * monBA s x)
  have hk : P n f := by
    apply b.by_var P
    · intro α s; rw [zero_add]; exact mon_good α s
    · intro m u v hu hv s
      obtain ⟨Hu, hSu, hzu, heu⟩ := hu s
      obtain ⟨Hv, hSv, hzv, hev⟩ := hv s
      refine ⟨fun y c t => Hu y c t + Hv y c t, hSu.add hSv, ?_, ?_⟩
      · intro y; simp only [hzu, hzv, add_mul, mul_add, sum_add_distrib]
      · intro y c p hp; simp only [heu y c p hp, hev y c p hp, add_mul, mul_add, sum_add_distrib]
    · intro m u hu ca s
      obtain ⟨H, hS, hz, he⟩ := hu (insert ca s)
      refine ⟨H, hS.mono' (by have := card_insert_le ca s; omega), ?_, ?_⟩
      · intro y; simpa only [hmon_insert, mul_assoc] using hz y
      · intro y c p hp; simpa only [hmon_insert, mul_assoc] using he y c p hp
    · intro j m u hu le s
      obtain ⟨H, hS, hz, he⟩ := hu s
      exact ⟨H, hS.mono' (by omega), hz, he⟩
  simpa [Good, monBA] using hk ∅

private theorem row_scaled_line' [Nonempty A] {n : ℕ} {f : Row G (Bool × A) → ℝ}
    (deg : Deg (ordinary (G × (Bool × A))).coord n f) :
    ∃ H : Cube G → ℝ → ℝ → ℝ, Scaled G n H ∧
      (∀ y, H y 1 0 = start (fun r => f (embedRow y (joint r)))) ∧
      (∀ y c p, 0 < p → H y c p = mean (fun _ : G => lawC c p)
        (fun r => f (embedRow y (joint r)))) := by
  let Target (F : (G → Cube (Bool × A)) → ℝ) : Prop :=
    ∃ H : Cube G → ℝ → ℝ → ℝ, Scaled G n H ∧
      (∀ y, H y 1 0 = start (fun r => F (fun g ca => if ca.1 = y g then r g ca.2 else false))) ∧
      (∀ y c p, 0 < p → H y c p = mean (fun _ : G => lawC c p)
        (fun r => F (fun g ca => if ca.1 = y g then r g ca.2 else false)))
  have htarget : Target (fun x => f (joint x)) := by
    apply factor f deg Target
    · rintro u v ⟨Hu, hSu, hzu, heu⟩ ⟨Hv, hSv, hzv, hev⟩
      refine ⟨fun y c t => Hu y c t + Hv y c t, hSu.add hSv, ?_, ?_⟩
      · intro y; dsimp only; rw [hzu y, hzv y]; unfold start; exact (mean_add _ _ _).symm
      · intro y c p hp; dsimp only; rw [heu y c p hp, hev y c p hp]; exact (mean_add _ _ _).symm
    · intro α m q size low
      choose H hS hz he using fun g => group_scaled_line' g (low g)
      refine ⟨fun y c t => α * ∏ g, H g y c t,
        (Scaled.prod' univ m H (fun g _ => hS g)).mono' size |>.smul' α, ?_, ?_⟩
      · intro y
        simp_rw [fun g => hz g y]
        unfold start
        refine (disjoint_mean (fun _ : G => fun _ : A => uni A) α
          (fun g a => q g (fun ca => decide (ca = (y g, a))))).symm.trans ?_
        unfold mean
        apply sum_congr rfl; intro z _
        dsimp only; congr 1; congr 1
        apply prod_congr rfl; intro g _
        congr 1; funext ⟨cb, a⟩
        by_cases hcb : cb = y g <;> simp [hcb]
      · intro y c p hp
        simp_rw [fun g => he g y c p hp]
        exact (disjoint_mean (fun _ : G => lawC c p) α
          (fun g r => q g (fun ca => if ca.1 = y g then r ca.2 else false))).symm
  obtain ⟨H, hS, hz, he⟩ := htarget
  refine ⟨H, hS, ?_, ?_⟩
  · intro y; rw [hz y]; unfold start mean; apply sum_congr rfl; intro z _; congr 2
  · intro y c p hp; rw [he y c p hp]; unfold mean; apply sum_congr rfl; intro r _; congr 2

/-! ### Finite-`b` lower bound for arbitrary `s ≥ 2` -/

/-- Converting `Scaled` averages against `μ0` into `FactorPoly`. -/
private theorem scaled_to_factorPoly {w : Cube G → ℝ} {n : ℕ} {H : Cube G → ℝ → ℝ → ℝ}
    (hS : Scaled G n H) :
    FactorPoly n (fun p => ∑ y, w y * H y p.1 p.2) := by
  induction hS with
  | add _ _ ih1 ih2 =>
    convert ih1.add ih2 using 1
    funext p; simp only [mul_add, sum_add_distrib]
  | term a b g _ htot ht =>
    convert FactorPoly.mon a b (∑ y, w y * g y) htot ht using 1
    funext p; rw [sum_mul, sum_mul]; apply sum_congr rfl; intro y _; ring

/-- Converting `Scaled` averages against an orthogonal difference `δ` (killing degree `< d`)
    into `c^d * LeadPoly (n - d)`. -/
private theorem scaled_to_leadPoly {δ : Cube G → ℝ} {d n : ℕ}
    (hδ : ∀ q : Cube G → ℝ, Deg (ordinary G).coord (d - 1) q → ∑ y, δ y * q y = 0)
    {H : Cube G → ℝ → ℝ → ℝ} (hS : Scaled G n H) :
    ∃ L : ℝ × ℝ → ℝ, LeadPoly (n - d) L ∧
      (n < d → ∀ p, L p = 0) ∧
      ∀ p : ℝ × ℝ, ∑ y, δ y * H y p.1 p.2 = p.1 ^ d * L p := by
  induction hS with
  | add _ _ ih1 ih2 =>
    obtain ⟨L1, hL1, hz1, he1⟩ := ih1
    obtain ⟨L2, hL2, hz2, he2⟩ := ih2
    refine ⟨fun p => L1 p + L2 p, hL1.add hL2, fun h p => by simp [hz1 h p, hz2 h p], fun p => ?_⟩
    simp only [mul_add, sum_add_distrib, he1 p, he2 p]
  | term a b g hg htot _ =>
    by_cases had : a < d
    · refine ⟨fun _ => 0, by simpa using LeadPoly.mon (n := n - d) 0 0 0 (Nat.zero_le _),
        fun _ _ => rfl, fun p => ?_⟩
      have h0 : ∑ y, δ y * (g y * p.1 ^ a * p.2 ^ b) =
          (∑ y, δ y * g y) * (p.1 ^ a * p.2 ^ b) := by
        rw [sum_mul]; apply sum_congr rfl; intro y _; ring
      rw [h0, hδ g (hg.mono (by omega)), zero_mul, mul_zero]
    · set α := ∑ y, δ y * g y
      refine ⟨fun p => α * p.1 ^ (a - d) * p.2 ^ b,
        LeadPoly.mon (a - d) b α (by omega), fun hlt => by omega, fun p => ?_⟩
      have hpow : p.1 ^ a = p.1 ^ d * p.1 ^ (a - d) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      calc ∑ y, δ y * (g y * p.1 ^ a * p.2 ^ b)
          = α * p.1 ^ a * p.2 ^ b := by
            unfold α; rw [sum_mul, sum_mul]; apply sum_congr rfl; intro y _; ring
        _ = p.1 ^ d * (α * p.1 ^ (a - d) * p.2 ^ b) := by rw [hpow]; ring

/-- General finite-`b` homogeneous lower bound for arbitrary `s ≥ 2` and `d ≥ 2`:
    when `10^9 * (s - 1)^13 ≤ b`, `sdeg (sharedPool o) ≥ min K (d + 2 * (s - 1))`. -/
theorem sharedPool_lower_general [Nonempty G] {s d : ℕ} (hs : 2 ≤ s) (hd : 2 ≤ d)
    {o : Fin s → Promise (Cube G)} (ho : ∀ i : Fin s, d ≤ sdeg (ordinary G) (o i))
    (room : 10 ^ 9 * (s - 1) ^ 13 ≤ Fintype.card A) :
    min (Fintype.card G) (d + 2 * (s - 1)) ≤ sdeg (ordinary _) (sharedPool (A := A) o) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hb_ge : 10 ^ 9 * k ^ 13 ≤ Fintype.card A := by simpa using room
  have hb_pos : 0 < Fintype.card A := lt_of_lt_of_le (by positivity) hb_ge
  let _ : Nonempty A := Fintype.card_pos_iff.mp hb_pos
  by_contra! hlt
  obtain ⟨p, dp, hsign⟩ := sign_spec (sharedPool (A := A) o)
  set m := sdeg (ordinary _) (sharedPool (A := A) o)
  have hmK : m < Fintype.card G := hlt.trans_le (min_le_left _ _)
  have hmd : m < d + 2 * k := by
    have := hlt.trans_le (min_le_right _ _)
    simpa using this
  -- Dual moment-matching distributions on each of the `k + 1` slots:
  choose νp νm hpmass hpnn hpsupp hmmass hmnn hmsupp horth using
    fun i : Fin (k + 1) => dual_pair (o := o i) (by omega) (ho i)
  let μ0 (i : Fin (k + 1)) (y : Cube G) : ℝ := (νp i y + νm i y) / 2
  let δ (i : Fin (k + 1)) (y : Cube G) : ℝ := (νp i y - νm i y) / 2
  have hδ_orth (i : Fin (k + 1)) (q : Cube G → ℝ) (hq : Deg (ordinary G).coord (d - 1) q) :
      ∑ y, δ i y * q y = 0 := by
    unfold δ
    calc ∑ y, (νp i y - νm i y) / 2 * q y
        = (1 / 2) * (∑ y, νp i y * q y - ∑ y, νm i y * q y) := by
          rw [← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro y _; ring
      _ = 0 := by rw [horth i q hq, sub_self, mul_zero]
  let ν (i : Fin (k + 1)) (b : Bool) (y : Cube G) : ℝ := if b then νp i y else νm i y
  -- Build the single-slot measure family `W i b c t` for all valid `(c, t)`:
  let ValidCT (c t : ℝ) : Prop :=
    (c = 1 ∧ t = 0) ∨ (0 ≤ c ∧ 0 < t ∧ t ≤ 1 ∧ 2 * c ≤ (Fintype.card A : ℝ) * t)
  have hrow_measure (i : Fin (k + 1)) (b : Bool) (c t : ℝ) :
      ∃ w : Row G (Bool × A) → ℝ, ValidCT c t →
        (∑ x, w x = 1) ∧ (∀ x, 0 ≤ w x) ∧
        (∀ x, w x ≠ 0 →
          if t = 0 then ∃ y z, x = labeledWord y z ∧ o i y = some b
          else dead x) ∧
        ∀ {n : ℕ} {f : Row G (Bool × A) → ℝ}, n < Fintype.card G →
          Deg (ordinary (G × (Bool × A))).coord n f →
          ∀ {H : Cube G → ℝ → ℝ → ℝ},
            (∀ y, H y 1 0 = start (fun r => f (embedRow y (joint r)))) →
            (∀ y c' p', 0 < p' → H y c' p' = mean (fun _ : G => lawC c' p')
              (fun r => f (embedRow y (joint r)))) →
            ∑ x, w x * f x = ∑ y, ν i b y * H y c t := by
    by_cases hct : ValidCT c t
    · have hνmass : ∑ y, ν i b y = 1 := by cases b <;> simp [ν, hpmass, hmmass]
      have hνnn : ∀ y, 0 ≤ ν i b y := by cases b <;> simp [ν, hpnn, hmnn]
      have hνsupp : ∀ y, ν i b y ≠ 0 → o i y = some b := by
        cases b <;> intro y hy
        · exact hmsupp i y hy
        · exact hpsupp i y hy
      rcases hct with ⟨rfl, rfl⟩ | ⟨hc0, ht0, ht1, hroom⟩
      · let w (x : Row G (Bool × A)) : ℝ :=
          ∑ y : Cube G, ∑ z : G → A,
            if x = labeledWord y z then ν i b y * (∏ _ : G, uni A) else 0
        have hsum_u : ∑ _z : G → A, (∏ _ : G, uni A) = 1 := by
          rw [← Fintype.prod_sum (κ := fun _ : G => A) (fun _ _ => uni A)]
          exact prod_eq_one fun _ _ => uniform
        have heval (f : Row G (Bool × A) → ℝ) :
            ∑ x, w x * f x = ∑ y, ν i b y * start (fun r => f (embedRow y (joint r))) := by
          simp only [w, sum_mul, ite_mul, zero_mul]
          rw [sum_comm]
          apply sum_congr rfl; intro y _
          rw [sum_comm]
          simp only [sum_ite_eq', mem_univ, ite_true]
          unfold start mean
          rw [mul_sum]
          apply sum_congr rfl; intro z _
          have hemb : embedRow y (joint (fun g a => decide (a = z g))) = labeledWord y z :=
            embedRow_single y z
          dsimp only; rw [hemb]; ring
        refine ⟨w, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · have h1 := heval (fun _ => 1)
          simp only [mul_one] at h1
          rw [h1]
          have hstart : start (fun _ : G → Cube A => (1 : ℝ)) = 1 := by
            unfold start mean; simpa using hsum_u
          simp [hstart, hνmass]
        · intro x
          apply sum_nonneg; intro y _
          apply sum_nonneg; intro z _
          split
          · exact mul_nonneg (hνnn y) (prod_nonneg fun _ _ => by unfold uni; positivity)
          · exact le_rfl
        · intro x hx
          rw [ite_eq_left rfl]
          by_contra! hbad
          apply hx
          apply sum_eq_zero; intro y _
          apply sum_eq_zero; intro z _
          split
          · rename_i heq
            by_cases hν0 : ν i b y = 0
            · simp [hν0]
            · exfalso; exact hbad y z heq (hνsupp y hν0)
          · rfl
        · intro n f _ _ H hH0 _
          rw [heval f]; apply sum_congr rfl; intro y _; rw [hH0 y]
      · obtain ⟨hnn, hhalf⟩ := lawC_atom' hc0 ht0 ht1 hroom
        obtain ⟨u, humass, hunn, husupp, hueq⟩ :=
          filter_law (G := G) (lawC c t) (lawC_mass' c t) hnn hhalf
        let w (x : Row G (Bool × A)) : ℝ :=
          ∑ y : Cube G, ∑ r : G → Cube A,
            if x = embedRow y (joint r) then ν i b y * u r else 0
        have heval (f : Row G (Bool × A) → ℝ) :
            ∑ x, w x * f x = ∑ y, ν i b y * ∑ r, u r * f (embedRow y (joint r)) := by
          simp only [w, sum_mul, ite_mul, zero_mul]
          rw [sum_comm]
          apply sum_congr rfl; intro y _
          rw [sum_comm]
          simp only [sum_ite_eq', mem_univ, ite_true, mul_sum]
          apply sum_congr rfl; intro r _; ring
        refine ⟨w, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · have h1 := heval (fun _ => 1)
          simp only [mul_one, humass, hνmass] at h1; exact h1
        · intro x
          apply sum_nonneg; intro y _
          apply sum_nonneg; intro r _
          split
          · exact mul_nonneg (hνnn y) (hunn r)
          · exact le_rfl
        · intro x hx
          rw [ite_eq_right ht0.ne']
          by_contra hnotdead
          apply hx
          apply sum_eq_zero; intro y _
          apply sum_eq_zero; intro r _
          split
          · rename_i heq
            by_cases hu0 : u r = 0
            · simp [hu0]
            · exfalso; exact hnotdead (heq ▸ embedRow_dead y (husupp r hu0))
          · rfl
        · intro n f hn df H _ hHt
          rw [heval f]
          apply sum_congr rfl; intro y _
          rw [hHt y c t ht0]
          have df' : Deg (ordinary (G × A)).coord n (fun r : Row G A => f (embedRow y r)) := by
            have hsub := df.subst (y := (ordinary (G × A)).coord) (a := 1) (embedRow y) (by
              intro ⟨g, ⟨cb, a⟩⟩
              by_cases hcb : cb = y g
              · simp only [Bits.coord, ordinary, bit, id_eq, embedRow, ite_eq_left hcb]
                exact Deg.var (x := (ordinary (G × A)).coord) (g, a)
              · simp only [Bits.coord, ordinary, bit, id_eq, embedRow, ite_eq_right hcb]
                exact Deg.constant _)
            rwa [mul_one] at hsub
          rw [hueq hn df']
    · exact ⟨fun _ => 0, fun h => (hct h).elim⟩
  choose W hW using hrow_measure
  -- Factor `p` across `Fin (k + 1)` to get `eval` and `R_perm`:
  let FactorProp (F : (Fin (k + 1) → Row G (Bool × A)) → ℝ) : Prop :=
    ∃ (eval : (Fin (k + 1) → Bool) → (Fin (k + 1) → ℝ × ℝ) → ℝ)
      (Rπ : Equiv.Perm (Fin (k + 1)) → (ℝ × ℝ) → (Fin k → ℝ × ℝ) → ℝ),
      (∀ (σ : Fin (k + 1) → Bool) (ct : Fin (k + 1) → ℝ × ℝ),
        (∀ i, ValidCT (ct i).1 (ct i).2) →
        eval σ ct = mean (fun i => W i (σ i) (ct i).1 (ct i).2) F) ∧
      (∀ π : Equiv.Perm (Fin (k + 1)), SlotPoly k (m - d) (Rπ π)) ∧
      (∀ (π : Equiv.Perm (Fin (k + 1))) (p₀ : ℝ × ℝ) (p : Fin k → ℝ × ℝ),
        (1 / (2 : ℝ) ^ (k + 1)) *
          ∑ σ : Fin (k + 1) → Bool, sgn (σ (π 0)) * eval σ ((Fin.cons p₀ p) ∘ π.symm) =
          p₀.1 ^ d * Rπ π p₀ p)
  have hfac : FactorProp (fun x => p (joint x)) := by
    apply factor p dp FactorProp
    · rintro u v ⟨eu, Ru, hmu, hSu, heu⟩ ⟨ev, Rv, hmv, hSv, hev⟩
      refine ⟨fun σ ct => eu σ ct + ev σ ct, fun π p₀ p => Ru π p₀ p + Rv π p₀ p, ?_, ?_, ?_⟩
      · intro σ ct hct; dsimp only; rw [hmu σ ct hct, hmv σ ct hct]; exact (mean_add _ _ _).symm
      · intro π; exact (hSu π).add (hSv π)
      · intro π p₀ p
        simp only [mul_add, sum_add_distrib, heu π p₀ p, hev π p₀ p]
    · intro α n f size hf
      have hcost (i : Fin (k + 1)) : n i ≤ m :=
        (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans size
      choose H hS hH0 hHt using fun i : Fin (k + 1) => row_scaled_line' (hf i)
      let eval (σ : Fin (k + 1) → Bool) (ct : Fin (k + 1) → ℝ × ℝ) : ℝ :=
        α * ∏ i : Fin (k + 1), ∑ y, ν i (σ i) y * H i y (ct i).1 (ct i).2
      have hagree (σ : Fin (k + 1) → Bool) (ct : Fin (k + 1) → ℝ × ℝ)
          (hct : ∀ i, ValidCT (ct i).1 (ct i).2) :
          eval σ ct = mean (fun i => W i (σ i) (ct i).1 (ct i).2) (fun y => α * ∏ i, f i (y i)) := by
        rw [disjoint_mean]
        unfold eval; congr 1
        apply prod_congr rfl; intro i _
        exact ((hW i (σ i) (ct i).1 (ct i).2 (hct i)).2.2.2
          ((hcost i).trans_lt hmK) (hf i) (hH0 i) (hHt i)).symm
      -- For each `i : Fin (k + 1)`, factor out `c^d * L i` from `avg (δ i) (H i)`:
      choose L hL hLzero hLeq using fun i : Fin (k + 1) =>
        scaled_to_leadPoly (hδ_orth i) (hS i)
      let P (i : Fin (k + 1)) (pt : ℝ × ℝ) : ℝ := ∑ y, μ0 i y * H i y pt.1 pt.2
      have hP (i : Fin (k + 1)) : FactorPoly (n i) (P i) := scaled_to_factorPoly (hS i)
      -- Define `Rπ π`:
      let Rπ (π : Equiv.Perm (Fin (k + 1))) (p₀ : ℝ × ℝ) (p : Fin k → ℝ × ℝ) : ℝ :=
        if n (π 0) < d then 0
        else α * L (π 0) p₀ * ∏ j : Fin k, P (π j.succ) (p j)
      have hSlot (π : Equiv.Perm (Fin (k + 1))) : SlotPoly k (m - d) (Rπ π) := by
        unfold Rπ
        split
        · simpa using SlotPoly.term (k := k) (m := m - d) 0 0 (fun _ => 0)
            (fun _ => 0) (fun _ _ => 0)
            (by simpa using LeadPoly.mon (n := 0) 0 0 0 le_rfl)
            (fun _ => by simpa using FactorPoly.mon (n := 0) 0 0 0 le_rfl le_rfl)
            (by simp)
        · rename_i hge
          have hsum_eq : n (π 0) + ∑ j : Fin k, n (π j.succ) = ∑ i : Fin (k + 1), n i := by
            rw [← Fin.sum_univ_succ (f := fun i => n (π i))]
            exact Equiv.sum_comp π n
          exact SlotPoly.term α (n (π 0) - d) (fun j => n (π j.succ))
            (L (π 0)) (fun j => P (π j.succ)) (hL (π 0)) (fun j => hP (π j.succ)) (by omega)
      have hFourier (π : Equiv.Perm (Fin (k + 1))) (p₀ : ℝ × ℝ) (p : Fin k → ℝ × ℝ) :
          (1 / (2 : ℝ) ^ (k + 1)) *
            ∑ σ : Fin (k + 1) → Bool, sgn (σ (π 0)) * eval σ ((Fin.cons p₀ p) ∘ π.symm) =
            p₀.1 ^ d * Rπ π p₀ p := by
        let ct : Fin (k + 1) → ℝ × ℝ := (Fin.cons p₀ p) ∘ π.symm
        let g (i : Fin (k + 1)) (b : Bool) : ℝ :=
          (if i = π 0 then sgn b else 1) * (∑ y, ν i b y * H i y (ct i).1 (ct i).2)
        have hsum_sig : ∑ σ : Fin (k + 1) → Bool, sgn (σ (π 0)) * eval σ ct =
            α * ∏ i : Fin (k + 1), ∑ b : Bool, g i b := by
          unfold eval
          calc ∑ σ : Fin (k + 1) → Bool, sgn (σ (π 0)) *
                (α * ∏ i : Fin (k + 1), ∑ y, ν i (σ i) y * H i y (ct i).1 (ct i).2)
              = α * ∑ σ : Fin (k + 1) → Bool, ∏ i : Fin (k + 1), g i (σ i) := by
                rw [mul_sum]
                apply sum_congr rfl; intro σ _
                unfold g
                simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]; ring
            _ = α * ∏ i : Fin (k + 1), ∑ b : Bool, g i b := by
                rw [Fintype.prod_sum (κ := fun _ : Fin (k + 1) => Bool) g]
        have hg_eval (i : Fin (k + 1)) : ∑ b : Bool, g i b =
            2 * if i = π 0 then (∑ y, δ i y * H i y (ct i).1 (ct i).2)
                else P i (ct i) := by
          rw [Fintype.sum_bool]
          by_cases hi : i = π 0
          · simp only [g, hi, ite_true, sgn, one_mul, Bool.false_eq_true, ite_false, ν, δ]
            rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
            apply sum_congr rfl; intro y _; ring
          · simp only [g, hi, ite_false, ite_true, Bool.false_eq_true, one_mul, ν, P, μ0]
            rw [Finset.mul_sum, ← sum_add_distrib]
            apply sum_congr rfl; intro y _; ring
        rw [hsum_sig]
        simp_rw [hg_eval]
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        have hcancel2 : (1 / (2 : ℝ) ^ (k + 1)) * (α * ((2 : ℝ) ^ (k + 1) *
            ∏ i : Fin (k + 1), if i = π 0 then (∑ y, δ i y * H i y (ct i).1 (ct i).2)
              else P i (ct i))) =
            α * ∏ i : Fin (k + 1), if i = π 0 then (∑ y, δ i y * H i y (ct i).1 (ct i).2)
              else P i (ct i) := by
          field_simp
        rw [hcancel2]
        rw [← Equiv.prod_comp π (fun i => if i = π 0 then (∑ y, δ i y * H i y (ct i).1 (ct i).2)
          else P i (ct i)), Fin.prod_univ_succ]
        have h0 : ct (π 0) = p₀ := by simp [ct]
        have hsucc (j : Fin k) : ct (π j.succ) = p j := by simp [ct]
        simp only [ite_true, h0, hLeq (π 0)]
        have hrest : (∏ j : Fin k, if π j.succ = π 0 then
              (∑ y, δ (π j.succ) y * H (π j.succ) y (ct (π j.succ)).1 (ct (π j.succ)).2)
              else P (π j.succ) (ct (π j.succ))) =
            ∏ j : Fin k, P (π j.succ) (p j) := by
          apply prod_congr rfl; intro j _
          have hne : π j.succ ≠ π 0 := fun e => Fin.succ_ne_zero j (π.injective e)
          rw [ite_eq_right hne, hsucc j]
        rw [hrest]
        unfold Rπ
        split
        · rename_i hlt; rw [hLzero (π 0) hlt p₀]; ring
        · ring
      exact ⟨eval, Rπ, hagree, hSlot, hFourier⟩
  -- Extract `eval`, `Rπ`, symmetrize `R := ∑ π, Rπ π`, and apply `general_pin_contradiction`!
  obtain ⟨eval, Rπ, hagree, hSlot, hFourier⟩ := hfac
  let R (p₀ : ℝ × ℝ) (p : Fin k → ℝ × ℝ) : ℝ := ∑ π : Equiv.Perm (Fin (k + 1)), Rπ π p₀ p
  have hR_slot : SlotPoly k (m - d) R := SlotPoly.sum univ Rπ (fun π _ => hSlot π)
  have hR_eval (p₀ : ℝ × ℝ) (p : Fin k → ℝ × ℝ) :
      p₀.1 ^ d * R p₀ p = ∑ π : Equiv.Perm (Fin (k + 1)),
        (1 / (2 : ℝ) ^ (k + 1)) *
          ∑ σ : Fin (k + 1) → Bool, sgn (σ (π 0)) * eval σ ((Fin.cons p₀ p) ∘ π.symm) := by
    unfold R; rw [mul_sum]
    apply sum_congr rfl; intro π _; exact (hFourier π p₀ p).symm
  -- Strict sign of `eval` when slot `i` is live (`t i = 0`) and all `j ≠ i` are dead (`t j ≠ 0`):
  have hstrict (σ : Fin (k + 1) → Bool) (ct : Fin (k + 1) → ℝ × ℝ) (i : Fin (k + 1))
      (hct : ∀ j, ValidCT (ct j).1 (ct j).2) (hi : (ct i).2 = 0)
      (hother : ∀ j, j ≠ i → (ct j).2 ≠ 0) :
      0 < sgn (σ i) * eval σ ct := by
    rw [hagree σ ct hct]
    let prodW (y : Fin (k + 1) → Row G (Bool × A)) :=
      ∏ j : Fin (k + 1), W j (σ j) (ct j).1 (ct j).2 (y j)
    have hmass : ∑ y, prodW y = 1 := by
      unfold prodW
      rw [← Fintype.prod_sum (κ := fun _ : Fin (k + 1) => Row G (Bool × A))
        (fun j => W j (σ j) (ct j).1 (ct j).2)]
      exact prod_eq_one fun j _ => (hW j (σ j) (ct j).1 (ct j).2 (hct j)).1
    have hgood (y : Fin (k + 1) → Row G (Bool × A)) (hy : prodW y ≠ 0) :
        0 < sgn (σ i) * (p (joint y) * prodW y) := by
      have hnz (j : Fin (k + 1)) : W j (σ j) (ct j).1 (ct j).2 (y j) ≠ 0 :=
        prod_ne_zero_iff.mp hy j (mem_univ j)
      have hnn : 0 ≤ prodW y :=
        prod_nonneg fun j _ => (hW j (σ j) (ct j).1 (ct j).2 (hct j)).2.1 _
      have hlive := (hW i (σ i) (ct i).1 (ct i).2 (hct i)).2.2.1 (y i) (hnz i)
      rw [ite_eq_left hi] at hlive
      obtain ⟨lbl, z, hyl, hoi⟩ := hlive
      have hdead (j : Fin (k + 1)) (hj : j ≠ i) : dead (y j) := by
        have hdj := (hW j (σ j) (ct j).1 (ct j).2 (hct j)).2.2.1 (y j) (hnz j)
        rwa [ite_eq_right (hother j hj)] at hdj
      rw [← mul_assoc]
      refine mul_pos (hsign (joint y) (σ i) (sharedPool_iff.mpr ⟨i, lbl, z, ?_, ?_, hoi⟩))
        (lt_of_le_of_ne hnn hy.symm)
      · funext q; simp [atSlot, joint, hyl]
      · intro j hj; exact hdead j hj
    unfold mean; rw [mul_sum]
    apply sum_pos'
    · intro y _
      by_cases h : prodW y = 0
      · change 0 ≤ sgn (σ i) * (p (joint y) * prodW y); rw [h, mul_zero, mul_zero]
      exact (hgood y h).le
    · obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero (hmass.trans_ne one_ne_zero)
      exact ⟨y, by simp, hgood y hy⟩
  -- Choose explicit parameters `C = 1440 * k^5` and `a = 1 / (300000 * k^8)`:
  let C : ℝ := 1440 * (k : ℝ) ^ 5
  let a : ℝ := 1 / (300000 * (k : ℝ) ^ 8)
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := by
    unfold a; rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hkr
    linarith
  have hC_ge : (2 * (k : ℝ)) ^ 2 ≤ C := by
    unfold C
    have hpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 5 := pow_le_pow_right₀ hkr (by norm_num)
    nlinarith
  have ha_small : a * (2 * (k : ℝ)) ^ 2 ≤ 1 / 16 := by
    unfold a
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hkr (by norm_num)
    nlinarith
  have hbudget : 30 * (k : ℝ) * (2 * (k : ℝ)) ^ 4 / C +
      16 * (k : ℝ) * C * a * (2 * (k : ℝ)) ^ 2 < 2 / 3 := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hterm1 : 30 * (k : ℝ) * (2 * (k : ℝ)) ^ 4 / C = 1 / 3 := by
      unfold C; field_simp; ring
    have hterm2 : 16 * (k : ℝ) * C * a * (2 * (k : ℝ)) ^ 2 = 92160 / 300000 := by
      unfold C a; field_simp; ring
    rw [hterm1, hterm2]; norm_num
  have hroom_ct : 2 * C ≤ (Fintype.card A : ℝ) * a := by
    have hb_real : (10 : ℝ) ^ 9 * (k : ℝ) ^ 13 ≤ (Fintype.card A : ℝ) := by exact_mod_cast hb_ge
    unfold C a
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have : 2 * (1440 * (k : ℝ) ^ 5) * (300000 * (k : ℝ) ^ 8) = 864000000 * (k : ℝ) ^ 13 := by ring
    rw [this]
    have hpos13 : (0 : ℝ) < (k : ℝ) ^ 13 := by positivity
    nlinarith
  -- Verify `hpos` and `hdom` for `R`:
  have hbox_valid (p : Fin k → ℝ × ℝ)
      (hp : ∀ j, 0 ≤ (p j).1 ∧ (p j).1 ≤ C ∧ a ≤ (p j).2 ∧ (p j).2 ≤ 1)
      (π : Equiv.Perm (Fin (k + 1))) :
      (∀ l, ValidCT (((Fin.cons (1, 0) p) ∘ π.symm) l).1 (((Fin.cons (1, 0) p) ∘ π.symm) l).2) ∧
      (((Fin.cons (1, 0) p) ∘ π.symm) (π 0)).2 = 0 ∧
      (∀ l, l ≠ π 0 → (((Fin.cons (1, 0) p) ∘ π.symm) l).2 ≠ 0) := by
    refine ⟨fun l => ?_, by simp, fun l hl => ?_⟩
    · simp only [Function.comp_apply]
      generalize π.symm l = r
      cases r using Fin.cases with
      | zero => exact Or.inl ⟨rfl, rfl⟩
      | succ j =>
        obtain ⟨hc0, hcC, hta, ht1⟩ := hp j
        refine Or.inr ⟨hc0, ha.trans_le hta, ht1, ?_⟩
        calc 2 * (p j).1 ≤ 2 * C := by linarith
          _ ≤ (Fintype.card A : ℝ) * a := hroom_ct
          _ ≤ (Fintype.card A : ℝ) * (p j).2 := mul_le_mul_of_nonneg_left hta (Nat.cast_nonneg _)
    · simp only [Function.comp_apply]
      have hne0 : π.symm l ≠ 0 := fun e => hl (by rw [← e, Equiv.apply_symm_apply])
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne0
      rw [← hj, Fin.cons_succ]
      exact (ha.trans_le (hp j).2.2.1).ne'
  have hR_pos (p : Fin k → ℝ × ℝ)
      (hp : ∀ j, 0 ≤ (p j).1 ∧ (p j).1 ≤ C ∧ a ≤ (p j).2 ∧ (p j).2 ≤ 1) :
      0 < R (1, 0) p := by
    have h1 := hR_eval (1, 0) p
    simp only [one_pow, one_mul] at h1
    rw [h1]
    apply sum_pos _ univ_nonempty
    intro π _
    obtain ⟨hv, h0, hoth⟩ := hbox_valid p hp π
    apply mul_pos (by positivity)
    apply sum_pos _ univ_nonempty
    intro σ _
    exact hstrict σ _ (π 0) hv h0 hoth
  have hR_dom (p : Fin k → ℝ × ℝ)
      (hp : ∀ j, 0 ≤ (p j).1 ∧ (p j).1 ≤ C ∧ a ≤ (p j).2 ∧ (p j).2 ≤ 1) (i : Fin k) :
      (p i).1 ^ d * |R (p i) (Function.update p i (1, 0))| < R (1, 0) p := by
    rw [← abs_of_nonneg (pow_nonneg (hp i).1 d), ← abs_mul, hR_eval (p i) (Function.update p i (1, 0))]
    have h1 := hR_eval (1, 0) p
    simp only [one_pow, one_mul] at h1
    rw [h1]
    -- Reindex the LHS sum by `π ↦ π * Equiv.swap 0 i.succ`:
    let sw : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i.succ
    have hcons_sw : Fin.cons (p i) (Function.update p i (1, 0)) = (Fin.cons (1, 0) p) ∘ sw := by
      funext r
      cases r using Fin.cases with
      | zero => simp [sw]
      | succ j =>
        by_cases hji : j = i
        · subst hji; simp [sw]
        · have hne0 : j.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero j
          have hnei : j.succ ≠ i.succ := fun e => hji (Fin.succ_injective _ e)
          simp [sw, Equiv.swap_apply_of_ne_of_ne hne0 hnei, hji]
    have hlhs_eq : ∑ π : Equiv.Perm (Fin (k + 1)),
          (1 / (2 : ℝ) ^ (k + 1)) *
            ∑ σ : Fin (k + 1) → Bool, sgn (σ (π 0)) *
              eval σ ((Fin.cons (p i) (Function.update p i (1, 0))) ∘ π.symm) =
        ∑ π : Equiv.Perm (Fin (k + 1)),
          (1 / (2 : ℝ) ^ (k + 1)) *
            ∑ σ : Fin (k + 1) → Bool, sgn (σ (π i.succ)) *
              eval σ ((Fin.cons (1, 0) p) ∘ π.symm) := by
      refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ (fun π => ?_)
      have h0 : ((Equiv.mulRight sw) π) i.succ = π 0 := by simp [sw]
      have hcomp : (Fin.cons (1, 0) p) ∘ ((Equiv.mulRight sw) π).symm =
          (Fin.cons (p i) (Function.update p i (1, 0))) ∘ π.symm := by
        rw [hcons_sw]; funext l
        simp only [Function.comp_apply]
        congr 1
      rw [h0, hcomp]
    rw [hlhs_eq]
    refine (abs_sum_le_sum_abs _ _).trans_lt ?_
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro π _
    obtain ⟨hv, h0, hoth⟩ := hbox_valid p hp π
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1))]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    have hne : π i.succ ≠ π 0 := fun e => Fin.succ_ne_zero i (π.injective e)
    let ct := (Fin.cons (1, 0) p) ∘ π.symm
    have hpos_sub : 0 < ∑ σ : Fin (k + 1) → Bool, (sgn (σ (π 0)) - sgn (σ (π i.succ))) * eval σ ct := by
      apply sum_pos'
      · intro σ _
        have hst := hstrict σ ct (π 0) hv h0 hoth
        cases h1 : σ (π 0) with
        | true =>
          cases h2 : σ (π i.succ) with
          | true => simp [sgn]
          | false => simp [sgn, h1] at hst; simp [sgn]; linarith
        | false =>
          cases h2 : σ (π i.succ) with
          | true => simp [sgn, h1] at hst; simp [sgn]; linarith
          | false => simp [sgn]
      · refine ⟨fun l => decide (l = π 0), mem_univ _, ?_⟩
        have hst := hstrict (fun l => decide (l = π 0)) ct (π 0) hv h0 hoth
        simp [sgn, hne] at hst ⊢; linarith
    have hpos_add : 0 < ∑ σ : Fin (k + 1) → Bool, (sgn (σ (π 0)) + sgn (σ (π i.succ))) * eval σ ct := by
      apply sum_pos'
      · intro σ _
        have hst := hstrict σ ct (π 0) hv h0 hoth
        cases h1 : σ (π 0) with
        | true =>
          cases h2 : σ (π i.succ) with
          | true => simp [sgn, h1] at hst; simp [sgn]; linarith
          | false => simp [sgn]
        | false =>
          cases h2 : σ (π i.succ) with
          | true => simp [sgn]
          | false => simp [sgn, h1] at hst; simp [sgn]; linarith
      · refine ⟨fun _ => true, mem_univ _, ?_⟩
        have hst := hstrict (fun _ => true) ct (π 0) hv h0 hoth
        simp [sgn] at hst ⊢; linarith
    simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib] at hpos_sub hpos_add
    rw [abs_lt]; constructor <;> linarith
  exact general_pin_contradiction hk hd (by omega : m - d < 2 * k) ha ha1 hC_ge ha_small hbudget
    hR_slot hR_pos hR_dom

/-! ### Sharp equalities for homogeneous and heterogeneous shared pools -/

/-- Exact sharp strict sign degree for `s ≥ 2` homogeneous slots with orientation degree `d ≥ 2`. -/
theorem sharp_sharedPool_homogeneous [Nonempty G] {s d : ℕ} (hs : 2 ≤ s) (hd : 2 ≤ d)
    {o : Fin s → Promise (Cube G)} (ho : ∀ i : Fin s, sdeg (ordinary G) (o i) = d)
    (room : 10 ^ 9 * (s - 1) ^ 13 ≤ Fintype.card A) :
    sdeg (ordinary _) (sharedPool (A := A) o) = min (Fintype.card G) (d + 2 * (s - 1)) := by
  apply le_antisymm
  · simpa using sharedPool_upper_homogeneous (A := A) o (d := d) (fun i => (ho i).le)
  · exact sharedPool_lower_general hs hd (fun i => (ho i).ge) room

/-- Transferring `sdeg (sharedPool o)` across an equivalence of slot index types. -/
private theorem sdeg_sharedPool_le_equiv {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (e : S₁ ≃ S₂) (o : S₂ → Promise (Cube G)) :
    sdeg (ordinary _) (sharedPool (A := A) (o ∘ e)) ≤
      sdeg (ordinary _) (sharedPool (A := A) o) := by
  let pull_x (x : Cube (S₁ × G × (Bool × A))) (k : S₂ × G × (Bool × A)) : Bool :=
    x (e.symm k.1, k.2)
  obtain ⟨p, dp, sign⟩ := sign_spec (sharedPool (A := A) o)
  have hpull := dp.subst (y := (ordinary (S₁ × G × (Bool × A))).coord) (a := 1) pull_x (by
    intro k
    simp only [Bits.coord, ordinary, bit, id_eq, pull_x]
    exact Deg.var (x := (ordinary (S₁ × G × (Bool × A))).coord) (e.symm k.1, k.2))
  rw [mul_one] at hpull
  apply sdeg_le hpull
  intro x v hv
  obtain ⟨i, y, z, hw, hd, ho⟩ := sharedPool_iff.mp hv
  apply sign (pull_x x) v
  apply sharedPool_iff.mpr
  refine ⟨e i, y, z, ?_, ?_, ho⟩
  · funext q; simp [atSlot, pull_x, ← hw]
  · intro j hj
    have hkeep : atSlot (pull_x x) j = atSlot x (e.symm j) := by
      funext q; simp [atSlot, pull_x]
    rw [hkeep]
    exact hd (e.symm j) (fun eq => hj (by rw [← eq, e.apply_symm_apply]))

/-- General finite-`b` heterogeneous lower bound for sorted orientations `d_0 ≥ ... ≥ d_{s-1} ≥ 2`:
    when `10^9 * (s - 1)^13 ≤ b`, `sdeg (sharedPool o) ≥ min K (max_k (d_k + 2 * k))`. -/
theorem sharedPool_lower_heterogeneous [Nonempty G] [Nonempty A] {s : ℕ} (hs : 1 ≤ s)
    {o : Fin s → Promise (Cube G)} {d : Fin s → ℕ}
    (hsort : ∀ i j : Fin s, i ≤ j → d j ≤ d i)
    (hd : ∀ i : Fin s, 2 ≤ d i)
    (ho : ∀ i : Fin s, d i ≤ sdeg (ordinary G) (o i))
    (room : 10 ^ 9 * (s - 1) ^ 13 ≤ Fintype.card A) :
    min (Fintype.card G) (univ.sup (fun k : Fin s => d k + 2 * k.val)) ≤
      sdeg (ordinary _) (sharedPool (A := A) o) := by
  have hne : (univ : Finset (Fin s)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩
  obtain ⟨k₀, _, hmax⟩ := Finset.exists_mem_eq_sup univ hne (fun k : Fin s => d k + 2 * k.val)
  rw [hmax]
  by_cases hk0 : k₀.val = 0
  · rw [hk0, mul_zero, add_zero]
    exact (min_le_right _ _).trans ((ho k₀).trans (sharedPool_one_slot o k₀))
  · let r : ℕ := k₀.val + 1
    have hr2 : 2 ≤ r := by omega
    let T : Finset (Fin s) := univ.filter (fun j : Fin s => j.val ≤ k₀.val)
    let e : Fin r ≃ ↥T :=
      { toFun := fun j => ⟨⟨j.val, by have := j.isLt; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by change j.val ≤ k₀.val; have := j.isLt; omega⟩⟩
        invFun := fun j => ⟨j.val.val, by have := (mem_filter.mp j.property).2; omega⟩
        left_inv := fun j => Fin.ext rfl
        right_inv := fun j => Subtype.ext (Fin.ext rfl) }
    have hlower : min (Fintype.card G) (d k₀ + 2 * (r - 1)) ≤
        sdeg (ordinary _) (sharedPool (A := A) (fun j : Fin r => o (e j).val)) := by
      apply sharedPool_lower_general hr2 (hd k₀)
      · intro j
        have hle : (e j).val ≤ k₀ := by
          change (e j).val.val ≤ k₀.val
          exact (mem_filter.mp (e j).property).2
        exact (hsort (e j).val k₀ hle).trans (ho (e j).val)
      · refine le_trans ?_ room
        have hle : r - 1 ≤ s - 1 := by omega
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 13)
    have hstep1 : sdeg (ordinary _) (sharedPool (A := A) (fun j : Fin r => o (e j).val)) ≤
        sdeg (ordinary _) (sharedPool (A := A) (fun j : ↥T => o j.val)) :=
      sdeg_sharedPool_le_equiv e (fun j : ↥T => o j.val)
    have hstep2 := fewer_slots (A := A) o T
    have hr_sub : r - 1 = k₀.val := by omega
    rw [hr_sub] at hlower
    exact hlower.trans (hstep1.trans hstep2)

/-- Exact sharp strict sign degree for arbitrary `s ≥ 1` heterogeneous sorted slots
    with orientation degrees `d_0 ≥ ... ≥ d_{s-1} ≥ 2` and `10^9 * (s - 1)^13 ≤ b`. -/
theorem sharp_sharedPool_heterogeneous [Nonempty G] [Nonempty A] {s : ℕ} (hs : 1 ≤ s)
    {o : Fin s → Promise (Cube G)} {d : Fin s → ℕ}
    (hsort : ∀ i j : Fin s, i ≤ j → d j ≤ d i)
    (hd : ∀ i : Fin s, 2 ≤ d i)
    (ho : ∀ i : Fin s, sdeg (ordinary G) (o i) = d i)
    (room : 10 ^ 9 * (s - 1) ^ 13 ≤ Fintype.card A) :
    sdeg (ordinary _) (sharedPool (A := A) o) =
      min (Fintype.card G) (univ.sup (fun k : Fin s => d k + 2 * k.val)) := by
  apply le_antisymm
  · have hup := sharedPool_upper (A := A) o (Equiv.refl (Fin s))
    simpa [ho] using hup
  · exact sharedPool_lower_heterogeneous hs hsort hd (fun i => (ho i).ge) room

#check sharedPool_lower_general
#print axioms sharedPool_lower_general
#check sharp_sharedPool_homogeneous
#print axioms sharp_sharedPool_homogeneous
#check sharedPool_lower_heterogeneous
#print axioms sharedPool_lower_heterogeneous
#check sharp_sharedPool_heterogeneous
#print axioms sharp_sharedPool_heterogeneous
end
end PartialComposition.Secret.Linear.Slot.SharedPool
