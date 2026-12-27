module

public import Basic
public import PruneDefs
public import PoissonBinomial
public import SliceLower
public import SliceFourier
public import Pruning
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Loss from pruning

The deficit bound `(1 - Z)_+ ≤ 8 (|H| + √v) / √V`, orthogonality of fresh centred answers
under the product law, and the bound `256 a / (λ (1 - 1/λ)²)` on the probability under the
slice law that the pruned algorithm stops early (paper, paragraph "Loss from pruning"). -/

namespace AdaptiveSearch

open Finset

/-! ## Expectations of the number of ones -/

section Pexp

variable {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (s : Finset ι)

theorem pwt_nonneg (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) {t : Finset ι} (ht : t ⊆ s) :
    0 ≤ pwt p s t :=
  mul_nonneg (Finset.prod_nonneg fun j hj => (hp j (ht hj)).1)
    (Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hp j (Finset.mem_sdiff.mp hj).1).2)

theorem pexp_mono (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) {g h : ℤ → ℝ} (hgh : ∀ c, g c ≤ h c) :
    pexp p s g ≤ pexp p s h :=
  Finset.sum_le_sum fun _ ht =>
    mul_le_mul_of_nonneg_right (hgh _) (pwt_nonneg p s hp (Finset.mem_powerset.mp ht))

theorem pexp_const (a : ℝ) : pexp p s (fun _ => a) = a := by
  simpa [pexp_one] using pexp_mul_left p s a (fun _ => 1)

/-- Cauchy–Schwarz against a probability law. -/
theorem pexp_abs_le_sqrt (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (h : ℤ → ℝ) :
    pexp p s (fun c => |h c|) ≤ Real.sqrt (pexp p s (fun c => h c ^ 2)) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = pexp p s (fun c => |h c|) := ⟨_, rfl⟩
  have h0 : 0 ≤ pexp p s (fun c => (|h c| - a) ^ 2) := by
    have h1 := pexp_mono p s hp (g := fun _ => 0) (h := fun c => (|h c| - a) ^ 2)
      (fun c => sq_nonneg _)
    rwa [pexp_const] at h1
  have e : (fun c => (|h c| - a) ^ 2) = fun c => h c ^ 2 + ((-2 * a) * |h c| + a ^ 2) := by
    funext c
    have := sq_abs (h c)
    linear_combination this
  rw [e, pexp_add, pexp_add, pexp_mul_left, pexp_const, ← ha] at h0
  rw [← ha]
  exact (le_abs_self a).trans (Real.abs_le_sqrt (by linarith))

/-- Convolution: the number of ones in a disjoint union. -/
theorem pbin_union_eq_pexp {s t : Finset ι} (hd : Disjoint s t) (k : ℤ) :
    pbin p (s ∪ t) k = pexp p s (fun c => pbin p t (k - c)) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [pexp, pwt]
  | insert a s ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.mp hd (Finset.mem_insert_self a s)
    have hd' : Disjoint s t := hd.mono_left (Finset.subset_insert a s)
    have hau : a ∉ s ∪ t := by simp [ha, hat]
    rw [Finset.insert_union, pbin_insert p _ hau, pexp_insert p s ha, ih hd', ih hd']
    have e : (fun c : ℤ => pbin p t (k - 1 - c)) = fun c : ℤ => pbin p t (k - (c + 1)) := by
      funext c
      congr 1
      ring
    rw [e]

end Pexp

/-- A function on the integers with bounded adjacent differences is Lipschitz. -/
theorem int_lipschitz (f : ℤ → ℝ) (D : ℝ) (hf : ∀ c, |f (c + 1) - f c| ≤ D) (a b : ℤ) :
    |f a - f b| ≤ D * |(a : ℝ) - b| := by
  have key : ∀ n : ℕ, ∀ b : ℤ, |f (b + n) - f b| ≤ D * n := by
    intro n
    induction n with
    | zero => intro b; simp
    | succ n ih =>
      intro b
      have e : b + ((n + 1 : ℕ) : ℤ) = (b + n) + 1 := by push_cast; ring
      rw [e]
      have h1 := hf (b + n)
      have h2 := ih b
      have h3 : f (b + n + 1) - f b = (f (b + n + 1) - f (b + n)) + (f (b + n) - f b) := by
        ring
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith
  have main : ∀ a b : ℤ, b ≤ a → |f a - f b| ≤ D * |(a : ℝ) - b| := by
    intro a b hab
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
    have ha : a = b + n := by omega
    have h := key n b
    rw [← ha] at h
    have e : |(a : ℝ) - b| = n := by
      rw [ha]
      push_cast
      simp
    rw [e]
    exact h
  rcases le_total b a with h | h
  · exact main a b h
  · rw [abs_sub_comm, abs_sub_comm (a : ℝ)]
    exact main b a h

variable {W K d : ℕ}

/-! ## The deficit bound -/

theorem sum_centred_eq (p : Fin W → ℝ) (S : Finset (Fin W)) (x : Fin W → Bool) :
    ∑ j ∈ S, ((if x j then (1 : ℝ) else 0) - p j) = (onesIn S x : ℝ) - ∑ j ∈ S, p j := by
  rw [Finset.sum_sub_distrib, Finset.sum_boole]
  rfl

/-- Resampling the exposed bits: the prior slice probability exceeds the residual mass by
at most the adjacent difference bound times `|H| + √v`. -/
theorem deficit_core {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (S : Finset (Fin W))
    (x : Fin W → Bool) {D : ℝ} (hD : ∀ c, |pbin p Sᶜ (c + 1) - pbin p Sᶜ c| ≤ D) :
    pbin p univ (K : ℤ) - pbin p Sᶜ ((K : ℤ) - (onesIn S x : ℤ)) ≤
      D * (|∑ j ∈ S, ((if x j then (1 : ℝ) else 0) - p j)|
        + Real.sqrt (∑ j ∈ S, p j * (1 - p j))) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hpS : ∀ j ∈ S, 0 ≤ p j ∧ p j ≤ 1 := fun j _ => hp j
  have hconv : pbin p univ (K : ℤ) = pexp p S (fun c => pbin p Sᶜ ((K : ℤ) - c)) := by
    rw [← pbin_union_eq_pexp p disjoint_compl_right, Finset.union_compl]
  rw [sum_centred_eq]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ j ∈ S, p j := ⟨_, rfl⟩
  obtain ⟨g0, hg0⟩ : ∃ g0 : ℝ, g0 = pbin p Sᶜ ((K : ℤ) - (onesIn S x : ℤ)) := ⟨_, rfl⟩
  rw [← hm, ← hg0]
  have hpt : ∀ c : ℤ, pbin p Sᶜ ((K : ℤ) - c)
      ≤ D * |(c : ℝ) - m| + (g0 + D * |(onesIn S x : ℝ) - m|) := by
    intro c
    have h1 := int_lipschitz (fun c => pbin p Sᶜ c) D hD ((K : ℤ) - c) ((K : ℤ) - (onesIn S x : ℤ))
    rw [← hg0] at h1
    have h2 : |(((K : ℤ) - c : ℤ) : ℝ) - (((K : ℤ) - (onesIn S x : ℤ) : ℤ) : ℝ)|
        ≤ |(c : ℝ) - m| + |(onesIn S x : ℝ) - m| := by
      have e : (((K : ℤ) - c : ℤ) : ℝ) - (((K : ℤ) - (onesIn S x : ℤ) : ℤ) : ℝ)
          = ((onesIn S x : ℝ) - m) - ((c : ℝ) - m) := by push_cast; ring
      rw [e]
      exact (abs_sub _ _).trans (by rw [add_comm])
    have h3 := mul_le_mul_of_nonneg_left h2 hD0
    have h4 := le_abs_self (pbin p Sᶜ ((K : ℤ) - c) - g0)
    linarith
  have h5 := pexp_mono p S hpS hpt
  rw [pexp_add, pexp_mul_left, pexp_const, ← hconv] at h5
  have h6 := pexp_abs_le_sqrt p S hpS (fun c => (c : ℝ) - m)
  rw [pexp_sq_sub, ← hm, sub_self] at h6
  have h7 : ∑ j ∈ S, p j * (1 - p j) + (0 : ℝ) ^ 2 = ∑ j ∈ S, p j * (1 - p j) := by ring
  rw [h7] at h6
  have h8 := mul_le_mul_of_nonneg_left h6 hD0
  linarith

theorem variance_nonneg {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (S : Finset (Fin W)) :
    0 ≤ ∑ j ∈ S, p j * (1 - p j) :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hp j).1 (sub_nonneg.mpr (hp j).2)

/-- The deficit bound from an adjacent difference bound `D` with `D √V ≤ 8 q`. -/
theorem deficit_aux {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hq : 0 < pbin p univ (K : ℤ)) (hV : 0 < ∑ j, p j * (1 - p j)) (S : Finset (Fin W))
    (x : Fin W → Bool) {D : ℝ} (hD : ∀ c, |pbin p Sᶜ (c + 1) - pbin p Sᶜ c| ≤ D)
    (hDV : D * Real.sqrt (∑ j, p j * (1 - p j)) ≤ 8 * pbin p univ (K : ℤ)) :
    1 - Zratio p K S x ≤
      8 * (|∑ j ∈ S, ((if x j then (1 : ℝ) else 0) - p j)|
        + Real.sqrt (∑ j ∈ S, p j * (1 - p j))) / Real.sqrt (∑ j, p j * (1 - p j)) := by
  have hcore := deficit_core (K := K) hp S x hD
  have hsV : 0 < Real.sqrt (∑ j, p j * (1 - p j)) := Real.sqrt_pos.mpr hV
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |∑ j ∈ S, ((if x j then (1 : ℝ) else 0) - p j)|
      + Real.sqrt (∑ j ∈ S, p j * (1 - p j)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [← hA] at hcore ⊢
  have hZ : 1 - Zratio p K S x
      = (pbin p univ (K : ℤ) - pbin p Sᶜ ((K : ℤ) - (onesIn S x : ℤ))) / pbin p univ (K : ℤ) := by
    unfold Zratio
    field_simp
  rw [hZ, le_div_iff₀ hsV, div_mul_eq_mul_div, div_le_iff₀ hq]
  have h1 := mul_le_mul_of_nonneg_right hcore hsV.le
  have h2 := mul_le_mul_of_nonneg_left hDV hA0
  linarith

theorem deficit_le {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K)
    (hKW : K ≤ W)
    (hV : 0 < ∑ j, p j * (1 - p j)) (S : Finset (Fin W)) (x : Fin W → Bool) :
    1 - Zratio p K S x ≤
      8 * (|∑ j ∈ S, ((if x j then (1:ℝ) else 0) - p j)| + Real.sqrt (∑ j ∈ S, p j * (1 - p j))) /
        Real.sqrt (∑ j, p j * (1 - p j)) := by
  have hq := pbin_univ_pos hKW hp hK
  have hZ0 := Zratio_nonneg (K := K) hp S x
  have hv0 := variance_nonneg hp S
  have hsl := slice_lower p Finset.univ (fun j _ => hp j) K hK
  have hsplit : ∑ j ∈ Sᶜ, p j * (1 - p j) + ∑ j ∈ S, p j * (1 - p j) = ∑ j, p j * (1 - p j) :=
    Finset.sum_compl_add_sum S _
  obtain ⟨V, hVd⟩ : ∃ V : ℝ, V = ∑ j, p j * (1 - p j) := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v : ℝ, v = ∑ j ∈ S, p j * (1 - p j) := ⟨_, rfl⟩
  have hsV : 0 < Real.sqrt (∑ j, p j * (1 - p j)) := Real.sqrt_pos.mpr hV
  by_cases hv : V / 2 < v
  · have h1 : Real.sqrt (∑ j, p j * (1 - p j)) ≤ 8 * Real.sqrt (∑ j ∈ S, p j * (1 - p j)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hv0, ← hVd, ← hvd]
      linarith
    rw [le_div_iff₀ hsV]
    nlinarith [mul_nonneg hZ0 hsV.le, abs_nonneg (∑ j ∈ S, ((if x j then (1:ℝ) else 0) - p j))]
  · push Not at hv
    have hpi := Real.pi_pos
    have hpi2 := Real.pi_lt_d2.le
    have he := Real.exp_one_lt_d9.le
    have he0 := Real.exp_pos 1
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.sqrt (2 * Real.pi * Real.exp 1 * (V + 1 / 12)) :=
      ⟨_, rfl⟩
    rw [← hVd] at hV hsl hsplit ⊢
    rw [← hB] at hsl
    have hC0 : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    have hB0 : 0 < B := by
      rw [hB]
      exact Real.sqrt_pos.mpr (mul_pos hC0 (by linarith))
    have hqB : 1 ≤ pbin p univ (K : ℤ) * B := (div_le_iff₀ hB0).mp hsl
    have hVB : Real.sqrt V * B = Real.sqrt (V * (2 * Real.pi * Real.exp 1 * (V + 1 / 12))) := by
      rw [hB, Real.sqrt_mul hV.le]
    have hsV' : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
    have hC : 2 * Real.pi * Real.exp 1 ≤ 25 := by
      have := mul_le_mul hpi2 he he0.le (by norm_num)
      linarith
    -- it suffices to bound `D √V B ≤ 8`
    have hsuff : ∀ D : ℝ, D * (Real.sqrt V * B) ≤ 8 →
        D * Real.sqrt V ≤ 8 * pbin p univ (K : ℤ) := by
      intro D hDle
      have h1 : 0 ≤ Real.sqrt V := hsV'.le
      nlinarith [mul_nonneg (mul_nonneg hq.le h1) hB0.le,
        mul_le_mul_of_nonneg_left hqB (mul_nonneg (show (0:ℝ) ≤ 8 by norm_num) le_rfl)]
    rcases le_total V (1 / 2) with hVs | hVl
    · rw [hVd]
      refine deficit_aux hp hq (by rw [← hVd]; exact hV) S x
        (fun c => pbin_adjacent_le_one p Sᶜ (fun j _ => hp j) c) ?_
      rw [← hVd]
      refine hsuff 1 ?_
      rw [one_mul, hVB]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have h1 : V * (V + 1 / 12) ≤ 1 / 2 * (1 / 2 + 1 / 12) :=
        mul_le_mul hVs (by linarith) (by linarith) (by norm_num)
      nlinarith [mul_le_mul hC h1 (by nlinarith) (by norm_num : (0:ℝ) ≤ 25)]
    · have hU : 0 < ∑ j ∈ Sᶜ, p j * (1 - p j) := by linarith
      rw [hVd]
      refine deficit_aux hp hq (by rw [← hVd]; exact hV) S x
        (fun c => pbin_adjacent_le p Sᶜ (fun j _ => hp j) hU c) ?_
      rw [← hVd]
      have hDle : Real.pi / (4 * ∑ j ∈ Sᶜ, p j * (1 - p j)) ≤ Real.pi / (2 * V) :=
        div_le_div_of_nonneg_left hpi.le (by linarith) (by linarith)
      have hmain : Real.pi / (2 * V) * (Real.sqrt V * B) ≤ 8 := by
        rw [hVB, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        have h2 : Real.sqrt (V * (2 * Real.pi * Real.exp 1 * (V + 1 / 12))) ≤ 16 * V / Real.pi := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [div_pow, le_div_iff₀ (by positivity)]
          have h3 : Real.pi ^ 3 ≤ 3.15 ^ 3 := pow_le_pow_left₀ hpi.le hpi2 3
          have h4 : Real.pi ^ 3 * Real.exp 1 ≤ 3.15 ^ 3 * 2.7182818286 :=
            mul_le_mul h3 he he0.le (by norm_num)
          have h5 : 2 * Real.pi * Real.exp 1 * Real.pi ^ 2 ≤ 200 := by
            have e : 2 * Real.pi * Real.exp 1 * Real.pi ^ 2 = 2 * (Real.pi ^ 3 * Real.exp 1) := by
              ring
            rw [e]
            norm_num at h4 ⊢
            linarith
          have h6 : V * (V + 1 / 12) ≤ 7 / 6 * V ^ 2 := by nlinarith
          have h7 := mul_le_mul h6 h5 (by positivity) (by positivity)
          nlinarith
        have h8 := mul_le_mul_of_nonneg_left h2 hpi.le
        have e : Real.pi * (16 * V / Real.pi) = 8 * (2 * V) := by
          field_simp
          ring
        linarith
      have h9 : Real.pi / (4 * ∑ j ∈ Sᶜ, p j * (1 - p j)) * Real.sqrt V
          ≤ Real.pi / (2 * V) * Real.sqrt V := mul_le_mul_of_nonneg_right hDle hsV'.le
      have h10 := hsuff _ hmain
      linarith

/-! ## Fresh answers are centred and orthogonal -/

section Fresh

variable (p : Fin W → ℝ)

/-- The product law of the coordinates other than `j`. -/
noncomputable def restLaw (p : Fin W → ℝ) (j : Fin W) (x : Fin W → Bool) : ℝ :=
  ∏ i ∈ univ.erase j, bern (p i) (x i)

theorem bernLaw_eq_mul (j : Fin W) (x : Fin W → Bool) :
    bernLaw p x = bern (p j) (x j) * restLaw p j x := by
  unfold bernLaw prodLaw restLaw
  exact (Finset.mul_prod_erase univ _ (mem_univ j)).symm

theorem restLaw_update (j : Fin W) (x : Fin W → Bool) (b : Bool) :
    restLaw p j (Function.update x j b) = restLaw p j x := by
  unfold restLaw
  exact Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem sum_flip (j : Fin W) (Φ : (Fin W → Bool) → ℝ)
    (hΦ : ∀ x b, Φ (Function.update x j b) = Φ x) (k : Bool → ℝ) :
    ∑ x, Φ x * k (x j) = (k true + k false) / 2 * ∑ x, Φ x := by
  have hinv : Function.Involutive (fun x : Fin W → Bool => Function.update x j (!x j)) := by
    intro x
    simp
  have h1 : ∑ x, Φ x * k (x j) = ∑ x, Φ x * k (!x j) := by
    refine (Equiv.sum_comp hinv.toPerm (fun x => Φ x * k (x j))).symm.trans
      (Finset.sum_congr rfl fun x _ => ?_)
    change Φ (Function.update x j (!x j)) * k (Function.update x j (!x j) j) = _
    rw [hΦ, Function.update_self]
  have h2 : ∑ x, Φ x * k (x j) + ∑ x, Φ x * k (!x j) = (k true + k false) * ∑ x, Φ x := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases Bool.eq_false_or_eq_true (x j) with h | h <;> rw [h] <;>
      simp only [Bool.not_true, Bool.not_false] <;> ring
  linarith

/-- Integrating out one coordinate of the product law. -/
theorem bern_flip_sum (j : Fin W) (ψ : (Fin W → Bool) → ℝ)
    (hψ : ∀ x b, ψ (Function.update x j b) = ψ x) (h : Bool → ℝ) :
    ∑ x, bernLaw p x * (ψ x * h (x j))
      = (p j * h true + (1 - p j) * h false) * ∑ x, bernLaw p x * ψ x := by
  have hΦ : ∀ x b, restLaw p j (Function.update x j b) * ψ (Function.update x j b)
      = restLaw p j x * ψ x := fun x b => by rw [restLaw_update, hψ]
  have h1 := sum_flip j (fun x => restLaw p j x * ψ x) hΦ (fun b => bern (p j) b * h b)
  have h2 := sum_flip j (fun x => restLaw p j x * ψ x) hΦ (fun b => bern (p j) b)
  have e1 : ∑ x, bernLaw p x * (ψ x * h (x j))
      = ∑ x, restLaw p j x * ψ x * (bern (p j) (x j) * h (x j)) :=
    Finset.sum_congr rfl fun x _ => by rw [bernLaw_eq_mul p j]; ring
  have e2 : ∑ x, bernLaw p x * ψ x = ∑ x, restLaw p j x * ψ x * bern (p j) (x j) :=
    Finset.sum_congr rfl fun x _ => by rw [bernLaw_eq_mul p j]; ring
  rw [e1, e2, h1, h2]
  simp only [bern, ↓reduceIte, Bool.false_eq_true]
  ring

theorem sum_mem_eq (s : Finset (Fin W)) (f : Fin W → ℝ) :
    ∑ j ∈ s, f j = ∑ j, if j ∈ s then f j else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

variable {O : Type*} (T : BatchAlg (Fin W) Bool O d)

theorem agree_update {r : ℕ} {j : Fin W} {x : Fin W → Bool} (hj : j ∈ T.firstAt r x)
    (b : Bool) : ∀ i ∈ T.askedBefore r x, Function.update x j b i = x i := by
  intro i hi
  have hne : i ≠ j := by
    rintro rfl
    exact (Finset.mem_sdiff.mp hj).2 hi
  rw [Function.update_of_ne hne]

theorem mem_firstAt_update (r : ℕ) (j : Fin W) (x : Fin W → Bool) (b : Bool) :
    j ∈ T.firstAt r (Function.update x j b) ↔ j ∈ T.firstAt r x := by
  constructor
  · intro h
    have h1 := T.firstAt_congr (agree_update T h (x j))
    rw [Function.update_idem, Function.update_eq_self] at h1
    rw [h1]
    exact h
  · intro h
    rw [T.firstAt_congr (agree_update T h b)]
    exact h

/-- Integrating out the fresh coordinates of batch `r`. -/
theorem fresh_sum (r : ℕ) (G : Fin W → (Fin W → Bool) → ℝ)
    (hG : ∀ j x b, j ∈ T.firstAt r x → G j (Function.update x j b) = G j x)
    (h : Fin W → Bool → ℝ) :
    ∑ x, bernLaw p x * ∑ j ∈ T.firstAt r x, G j x * h j (x j)
      = ∑ j, (p j * h j true + (1 - p j) * h j false)
          * ∑ x, bernLaw p x * (if j ∈ T.firstAt r x then G j x else 0) := by
  have e : ∀ x, bernLaw p x * ∑ j ∈ T.firstAt r x, G j x * h j (x j)
      = ∑ j, bernLaw p x * ((if j ∈ T.firstAt r x then G j x else 0) * h j (x j)) := by
    intro x
    rw [sum_mem_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ T.firstAt r x <;> simp [hj]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine bern_flip_sum p j _ (fun x b => ?_) (h j)
  simp only [mem_firstAt_update]
  by_cases hj : j ∈ T.firstAt r x
  · simp [hj, hG j x b hj]
  · simp [hj]

variable (r : ℕ) (φ : (Fin W → Bool) → ℝ)
  (hφ : ∀ x y, (∀ j ∈ T.askedBefore r x, y j = x j) → φ y = φ x)
include hφ

/-- Fresh answers are centred given the history. -/
theorem fresh_centred :
    ∑ x, bernLaw p x * (φ x * ∑ j ∈ T.firstAt r x, ((if x j then (1 : ℝ) else 0) - p j))
      = 0 := by
  have h1 := fresh_sum p T r (fun _ => φ) (fun j x b hj => hφ x _ (agree_update T hj b))
    (fun j b => (if b then (1 : ℝ) else 0) - p j)
  have e : ∀ x, bernLaw p x * (φ x * ∑ j ∈ T.firstAt r x, ((if x j then (1 : ℝ) else 0) - p j))
      = bernLaw p x * ∑ j ∈ T.firstAt r x, φ x * ((if x j then (1 : ℝ) else 0) - p j) :=
    fun x => by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => e x, h1]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Fresh answers are orthogonal to the centred sum of the earlier answers. -/
theorem fresh_orthogonal :
    ∑ x, bernLaw p x * (φ x * (∑ j ∈ T.askedBefore r x, ((if x j then (1 : ℝ) else 0) - p j))
        * ∑ j ∈ T.firstAt r x, ((if x j then (1 : ℝ) else 0) - p j)) = 0 := by
  have h1 := fresh_sum p T r
    (fun _ x => φ x * ∑ j ∈ T.askedBefore r x, ((if x j then (1 : ℝ) else 0) - p j))
    (fun j x b hj => by
      have hag := agree_update T hj b
      change φ (Function.update x j b) * _ = φ x * _
      rw [hφ x _ hag, T.askedBefore_congr hag]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [hag i hi])
    (fun j b => (if b then (1 : ℝ) else 0) - p j)
  have e : ∀ x, bernLaw p x *
        (φ x * (∑ j ∈ T.askedBefore r x, ((if x j then (1 : ℝ) else 0) - p j))
        * ∑ j ∈ T.firstAt r x, ((if x j then (1 : ℝ) else 0) - p j))
      = bernLaw p x * ∑ j ∈ T.firstAt r x,
          (φ x * ∑ j ∈ T.askedBefore r x, ((if x j then (1 : ℝ) else 0) - p j))
            * ((if x j then (1 : ℝ) else 0) - p j) :=
    fun x => by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => e x, h1]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- The conditional variance of the fresh centred sum is the sum of the variances. -/
theorem fresh_variance :
    ∑ x, bernLaw p x * (φ x * (∑ j ∈ T.firstAt r x, ((if x j then (1 : ℝ) else 0) - p j)) ^ 2)
      = ∑ x, bernLaw p x * (φ x * ∑ j ∈ T.firstAt r x, p j * (1 - p j)) := by
  -- diagonal terms
  have h1 := fresh_sum p T r (fun _ => φ) (fun j x b hj => hφ x _ (agree_update T hj b))
    (fun j b => ((if b then (1 : ℝ) else 0) - p j) ^ 2)
  -- off-diagonal terms
  have h2 := fresh_sum p T r
    (fun j x => φ x * ∑ i ∈ (T.firstAt r x).erase j, ((if x i then (1 : ℝ) else 0) - p i))
    (fun j x b hj => by
      have hag := agree_update T hj b
      change φ (Function.update x j b) * _ = φ x * _
      rw [hφ x _ hag, T.firstAt_congr hag]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    (fun j b => (if b then (1 : ℝ) else 0) - p j)
  have h2' : (∑ j, (p j * ((if true then (1 : ℝ) else 0) - p j)
        + (1 - p j) * ((if false then (1 : ℝ) else 0) - p j))
      * ∑ x, bernLaw p x * (if j ∈ T.firstAt r x then
          φ x * ∑ i ∈ (T.firstAt r x).erase j, ((if x i then (1 : ℝ) else 0) - p i) else 0))
      = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  rw [h2'] at h2
  have e : ∀ x, bernLaw p x *
        (φ x * (∑ j ∈ T.firstAt r x, ((if x j then (1 : ℝ) else 0) - p j)) ^ 2)
      = bernLaw p x * ∑ j ∈ T.firstAt r x, φ x * ((if x j then (1 : ℝ) else 0) - p j) ^ 2
        + bernLaw p x * ∑ j ∈ T.firstAt r x,
          (φ x * ∑ i ∈ (T.firstAt r x).erase j, ((if x i then (1 : ℝ) else 0) - p i))
            * ((if x j then (1 : ℝ) else 0) - p j) := by
    intro x
    have hsq : φ x * (∑ j ∈ T.firstAt r x, ((if x j then (1 : ℝ) else 0) - p j)) ^ 2
        = ∑ j ∈ T.firstAt r x, (φ x * ((if x j then (1 : ℝ) else 0) - p j) ^ 2
          + (φ x * ∑ i ∈ (T.firstAt r x).erase j, ((if x i then (1 : ℝ) else 0) - p i))
            * ((if x j then (1 : ℝ) else 0) - p j)) := by
      rw [sq, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.add_sum_erase _ (fun i => (if x i then (1 : ℝ) else 0) - p i) hj]
      ring
    rw [hsq, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, h2, add_zero, h1]
  have e2 : ∀ x, bernLaw p x * (φ x * ∑ j ∈ T.firstAt r x, p j * (1 - p j))
      = ∑ j, p j * (1 - p j) * (bernLaw p x * (if j ∈ T.firstAt r x then φ x else 0)) := by
    intro x
    rw [sum_mem_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ T.firstAt r x <;> simp [hj]
    ring
  rw [Finset.sum_congr rfl fun x _ => e2 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

end Fresh

/-! ## The loss from pruning -/

section Loss

/-- `H`: the sum of the centred answers on the set `S`. -/
noncomputable def cenSum (p : Fin W → ℝ) (S : Finset (Fin W)) (x : Fin W → Bool) : ℝ :=
  ∑ j ∈ S, ((if x j then (1 : ℝ) else 0) - p j)

/-- `v`: the sum of the variances on the set `S`. -/
noncomputable def varSum (p : Fin W → ℝ) (S : Finset (Fin W)) : ℝ := ∑ j ∈ S, p j * (1 - p j)

/-- Summation by parts. -/
theorem abel_sum (S F : ℕ → ℝ) (n : ℕ) :
    ∑ ρ ∈ range n, (S ρ - S (ρ + 1)) * F ρ
      = ∑ ρ ∈ range n, S (ρ + 1) * (F (ρ + 1) - F ρ) - S n * F n + S 0 * F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- Pruning happens only when `Z < 1/λ`, and then `Z ≤ (1-Z)² / (λ (1-1/λ)²)`. -/
theorem prune_pointwise {lam z B : ℝ} (hlam : 1 < lam) (hB : z < 1 → (1 - z) ^ 2 ≤ B) :
    z * (1 - min 1 (lam * z))
      ≤ 1 / (lam * (1 - 1 / lam) ^ 2) * (B * (1 - min 1 (lam * z))) := by
  by_cases h1 : 1 ≤ lam * z
  · rw [min_eq_left h1]
    simp
  · push Not at h1
    rw [min_eq_right h1.le]
    have hl0 : 0 < lam := by linarith
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / lam := ⟨_, rfl⟩
    have hlu : lam * u = 1 := by
      rw [hu]
      field_simp
    have hu0 : 0 < u := by
      rw [hu]
      positivity
    have hu1 : u < 1 := by nlinarith
    have hzu : z < u := by nlinarith
    have hB' := hB (by linarith)
    rw [← hu]
    have h1u : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = 1 / (lam * (1 - u) ^ 2) := ⟨_, rfl⟩
    have hc : c0 * (1 - u) ^ 2 = u := by
      rw [hc0, one_div, mul_inv, mul_assoc, inv_mul_cancel₀ h1u, mul_one, hu, one_div]
    rw [← hc0]
    have h2 : (1 - u) ^ 2 ≤ B := le_trans (by nlinarith) hB'
    have h3 : z ≤ c0 * B := by
      have h4 : z * (1 - u) ^ 2 ≤ c0 * B * (1 - u) ^ 2 := by
        have e : c0 * B * (1 - u) ^ 2 = u * B := by
          have e' : c0 * B * (1 - u) ^ 2 = c0 * (1 - u) ^ 2 * B := by ring
          rw [e', hc]
        rw [e]
        exact (mul_le_mul_of_nonneg_right hzu.le (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h2 hu0.le)
      exact le_of_mul_le_mul_right h4 (by positivity)
    have h5 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 1 - lam * z)
    linarith

theorem deficit_sq {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K)
    (hKW : K ≤ W) (hV : 0 < ∑ j, p j * (1 - p j)) (S : Finset (Fin W)) (x : Fin W → Bool)
    (hz : Zratio p K S x < 1) :
    (1 - Zratio p K S x) ^ 2
      ≤ 128 / (∑ j, p j * (1 - p j)) * (cenSum p S x ^ 2 + varSum p S) := by
  have h : 1 - Zratio p K S x ≤ 8 * (|cenSum p S x| + Real.sqrt (varSum p S))
      / Real.sqrt (∑ j, p j * (1 - p j)) := deficit_le hp hK hKW hV S x
  have hv0 : 0 ≤ varSum p S := variance_nonneg hp S
  have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - Zratio p K S x) h 2
  rw [div_pow, Real.sq_sqrt hV.le] at h2
  refine h2.trans ?_
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hV.le
  have h3 : Real.sqrt (varSum p S) ^ 2 = varSum p S := Real.sq_sqrt hv0
  have h4 := sq_abs (cenSum p S x)
  nlinarith [sq_nonneg (|cenSum p S x| - Real.sqrt (varSum p S))]

variable {O : Type*} (T : BatchAlg (Fin W) Bool O d) {lam : ℝ} {p : Fin W → ℝ}

theorem cenSum_succ (r : ℕ) (x : Fin W → Bool) :
    cenSum p (T.askedBefore (r + 1) x) x
      = cenSum p (T.askedBefore r x) x + cenSum p (T.firstAt r x) x := by
  unfold cenSum
  rw [T.askedBefore_succ_eq]
  exact Finset.sum_union Finset.disjoint_sdiff

theorem varSum_succ (r : ℕ) (x : Fin W → Bool) :
    varSum p (T.askedBefore (r + 1) x)
      = varSum p (T.askedBefore r x) + varSum p (T.firstAt r x) := by
  unfold varSum
  rw [T.askedBefore_succ_eq]
  exact Finset.sum_union Finset.disjoint_sdiff

theorem survTo_congr' {r : ℕ} {x y : Fin W → Bool}
    (h : ∀ j ∈ T.askedBefore r x, y j = x j) :
    survTo lam p K T r y = survTo lam p K T r x := by
  cases r with
  | zero => simp [survTo]
  | succ r =>
    exact survTo_congr T fun j hj => h j (by
      rw [T.askedBefore_succ]
      exact Finset.mem_union_left _ hj)

/-- The probability of stopping early, batch by batch. -/
theorem one_sub_survTo (k : ℕ) (x : Fin W → Bool) :
    1 - survTo lam p K T k x
      = ∑ ρ ∈ range k, survTo lam p K T ρ x * (1 - contProb lam p K T ρ x) := by
  induction k with
  | zero => simp [survTo]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, survTo_succ]
    ring

/-- The potential `H² + v` of the history before batch `ρ`. -/
noncomputable def potF (p : Fin W → ℝ) (T : BatchAlg (Fin W) Bool O d) (ρ : ℕ)
    (x : Fin W → Bool) : ℝ :=
  cenSum p (T.askedBefore ρ x) x ^ 2 + varSum p (T.askedBefore ρ x)

/-- The increment of the potential in batch `ρ`. -/
noncomputable def incF (p : Fin W → ℝ) (T : BatchAlg (Fin W) Bool O d) (ρ : ℕ)
    (x : Fin W → Bool) : ℝ :=
  2 * cenSum p (T.askedBefore ρ x) x * cenSum p (T.firstAt ρ x) x
    + cenSum p (T.firstAt ρ x) x ^ 2 + varSum p (T.firstAt ρ x)

/-- Change of measure at the stopping batch `ρ` and the squared deficit bound. -/
theorem prune_step1 (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K) (hKW : K ≤ W)
    (hV : 0 < ∑ j, p j * (1 - p j)) (hlam : 1 < lam) (ρ : ℕ) :
    ∑ x, sliceLaw p K x * (survTo lam p K T ρ x * (1 - contProb lam p K T ρ x))
      ≤ 1 / (lam * (1 - 1 / lam) ^ 2) * (128 / (∑ j, p j * (1 - p j))) *
        ∑ x, bernLaw p x * ((survTo lam p K T ρ x - survTo lam p K T (ρ + 1) x)
          * potF p T ρ x) := by
  have hcm := change_of_measure (K := K) (p := p) T ρ
    (fun x => survTo lam p K T ρ x * (1 - contProb lam p K T ρ x))
    (fun x y h => by
      rw [survTo_congr' T h, contProb_congr T h])
  rw [← hcm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hb := (isLaw_bernLaw p hp).1 x
  have hS := survTo_nonneg T (K := K) (zero_le_one.trans hlam.le) hp ρ x
  have hpt := prune_pointwise (z := Zratio p K (T.askedBefore ρ x) x)
    (B := 128 / (∑ j, p j * (1 - p j)) * potF p T ρ x) hlam
    (fun hz => deficit_sq hp hK hKW hV _ x hz)
  have hκ : contProb lam p K T ρ x = min 1 (lam * Zratio p K (T.askedBefore ρ x) x) := rfl
  rw [survTo_succ, hκ]
  have h1 := mul_le_mul_of_nonneg_left hpt hS
  have h2 := mul_le_mul_of_nonneg_left h1 hb
  linarith

/-- Summation by parts along the batches. -/
theorem prune_step2 (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hlam : 0 ≤ lam) (x : Fin W → Bool) :
    ∑ ρ ∈ range d, (survTo lam p K T ρ x - survTo lam p K T (ρ + 1) x) * potF p T ρ x
      ≤ ∑ ρ ∈ range d, survTo lam p K T (ρ + 1) x * incF p T ρ x := by
  have h := abel_sum (fun ρ => survTo lam p K T ρ x) (fun ρ => potF p T ρ x) d
  rw [h]
  have hF0 : potF p T 0 x = 0 := by
    simp [potF, cenSum, varSum, T.askedBefore_zero]
  have hSd : 0 ≤ survTo lam p K T d x * potF p T d x :=
    mul_nonneg (survTo_nonneg T hlam hp d x)
      (add_nonneg (sq_nonneg _) (variance_nonneg hp _))
  have hsum : ∑ ρ ∈ range d, survTo lam p K T (ρ + 1) x * (potF p T (ρ + 1) x - potF p T ρ x)
      = ∑ ρ ∈ range d, survTo lam p K T (ρ + 1) x * incF p T ρ x :=
    Finset.sum_congr rfl fun ρ _ => by
      unfold potF incF
      rw [cenSum_succ, varSum_succ]
      ring
  rw [hsum, hF0]
  linarith

/-- Orthogonality of the fresh centred answers of batch `ρ`. -/
theorem prune_step3 (ρ : ℕ) :
    ∑ x, bernLaw p x * (survTo lam p K T (ρ + 1) x * incF p T ρ x)
      = 2 * ∑ x, bernLaw p x * (survTo lam p K T (ρ + 1) x * varSum p (T.firstAt ρ x)) := by
  have hφ : ∀ x y, (∀ j ∈ T.askedBefore ρ x, y j = x j) →
      survTo lam p K T (ρ + 1) y = survTo lam p K T (ρ + 1) x := fun x y h => survTo_congr T h
  have ho : ∑ x, bernLaw p x * (survTo lam p K T (ρ + 1) x * cenSum p (T.askedBefore ρ x) x
      * cenSum p (T.firstAt ρ x) x) = 0 :=
    fresh_orthogonal p T ρ (survTo lam p K T (ρ + 1)) hφ
  have hv : ∑ x, bernLaw p x * (survTo lam p K T (ρ + 1) x * cenSum p (T.firstAt ρ x) x ^ 2)
      = ∑ x, bernLaw p x * (survTo lam p K T (ρ + 1) x * varSum p (T.firstAt ρ x)) :=
    fresh_variance p T ρ (survTo lam p K T (ρ + 1)) hφ
  have e : ∀ x, bernLaw p x * (survTo lam p K T (ρ + 1) x * incF p T ρ x)
      = 2 * (bernLaw p x * (survTo lam p K T (ρ + 1) x * cenSum p (T.askedBefore ρ x) x
          * cenSum p (T.firstAt ρ x) x))
        + bernLaw p x * (survTo lam p K T (ρ + 1) x * cenSum p (T.firstAt ρ x) x ^ 2)
        + bernLaw p x * (survTo lam p K T (ρ + 1) x * varSum p (T.firstAt ρ x)) := fun x => by
    unfold incF
    ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ho, hv]
  ring

/-- The loss of one tree, in terms of the variances of its surviving fresh queries. -/
theorem tree_prune_le (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K) (hKW : K ≤ W)
    (hV : 0 < ∑ j, p j * (1 - p j)) (hlam : 1 < lam) :
    ∑ x, sliceLaw p K x * (1 - survTo lam p K T d x)
      ≤ 1 / (lam * (1 - 1 / lam) ^ 2) * (128 / (∑ j, p j * (1 - p j))) *
        (2 * ∑ x, bernLaw p x *
          ∑ ρ ∈ range d, survTo lam p K T (ρ + 1) x * varSum p (T.firstAt ρ x)) := by
  have hl0 : 0 ≤ lam := by linarith
  obtain ⟨c, hcd⟩ : ∃ c : ℝ,
      c = 1 / (lam * (1 - 1 / lam) ^ 2) * (128 / (∑ j, p j * (1 - p j))) := ⟨_, rfl⟩
  have hc : 0 ≤ c := by
    rw [hcd]
    exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg hl0 (sq_nonneg _)))
      (div_nonneg (by norm_num) hV.le)
  have hstep1 := fun ρ => prune_step1 T hp hK hKW hV hlam ρ
  rw [← hcd] at hstep1 ⊢
  calc ∑ x, sliceLaw p K x * (1 - survTo lam p K T d x)
      = ∑ ρ ∈ range d, ∑ x, sliceLaw p K x
          * (survTo lam p K T ρ x * (1 - contProb lam p K T ρ x)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => by rw [one_sub_survTo, Finset.mul_sum]
    _ ≤ ∑ ρ ∈ range d, c * ∑ x, bernLaw p x
          * ((survTo lam p K T ρ x - survTo lam p K T (ρ + 1) x) * potF p T ρ x) :=
        Finset.sum_le_sum fun ρ _ => hstep1 ρ
    _ = c * ∑ x, bernLaw p x * ∑ ρ ∈ range d,
          (survTo lam p K T ρ x - survTo lam p K T (ρ + 1) x) * potF p T ρ x := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ ≤ c * ∑ x, bernLaw p x * ∑ ρ ∈ range d, survTo lam p K T (ρ + 1) x * incF p T ρ x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (prune_step2 T hp hl0 x) ((isLaw_bernLaw p hp).1 x)) hc
    _ = c * ∑ ρ ∈ range d, ∑ x, bernLaw p x * (survTo lam p K T (ρ + 1) x * incF p T ρ x) := by
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ = c * ∑ ρ ∈ range d, 2 * ∑ x, bernLaw p x
          * (survTo lam p K T (ρ + 1) x * varSum p (T.firstAt ρ x)) := by
        congr 1
        exact Finset.sum_congr rfl fun ρ _ => prune_step3 T ρ
    _ = c * (2 * ∑ x, bernLaw p x *
          ∑ ρ ∈ range d, survTo lam p K T (ρ + 1) x * varSum p (T.firstAt ρ x)) := by
        congr 1
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

/-- The pruned load of one tree under the product law. -/
noncomputable def treeLoad (lam : ℝ) (p : Fin W → ℝ) (K : ℕ) (T : BatchAlg (Fin W) Bool O d)
    (j : Fin W) : ℝ :=
  ∑ x, bernLaw p x *
    ∑ r ∈ range d, if j ∈ T.firstAt r x then survTo lam p K T (r + 1) x else 0

theorem sum_var_treeLoad :
    ∑ x, bernLaw p x * ∑ ρ ∈ range d, survTo lam p K T (ρ + 1) x * varSum p (T.firstAt ρ x)
      = ∑ j, p j * (1 - p j) * treeLoad lam p K T j := by
  unfold treeLoad
  have e : ∀ x, bernLaw p x *
        ∑ ρ ∈ range d, survTo lam p K T (ρ + 1) x * varSum p (T.firstAt ρ x)
      = ∑ j, p j * (1 - p j) * (bernLaw p x *
          ∑ r ∈ range d, if j ∈ T.firstAt r x then survTo lam p K T (r + 1) x else 0) := by
    intro x
    have e1 : ∀ ρ, survTo lam p K T (ρ + 1) x * varSum p (T.firstAt ρ x)
        = ∑ j, p j * (1 - p j)
            * (if j ∈ T.firstAt ρ x then survTo lam p K T (ρ + 1) x else 0) := by
      intro ρ
      unfold varSum
      rw [sum_mem_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ T.firstAt ρ x
      · simp only [hj, ↓reduceIte]
        ring
      · simp only [hj, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun ρ _ => e1 ρ, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]

theorem meanLoad_eq_treeLoad {σ : Type*} [Fintype σ] (𝒜 : RandAlg σ (Fin W) Bool O d)
    (j : Fin W) :
    meanLoad 𝒜 lam p K j = ∑ s, 𝒜.q s * treeLoad lam p K (𝒜.tree s) j := by
  unfold meanLoad prunedLoad prunedFirst treeLoad
  have e : ∀ x, bernLaw p x * ∑ r ∈ range d, ∑ s, 𝒜.q s *
        (if j ∈ (𝒜.tree s).firstAt r x then survTo lam p K (𝒜.tree s) (r + 1) x else 0)
      = ∑ s, 𝒜.q s * (bernLaw p x * ∑ r ∈ range d,
          if j ∈ (𝒜.tree s).firstAt r x then survTo lam p K (𝒜.tree s) (r + 1) x else 0) := by
    intro x
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]

/-- With zero variance there is no pruning on the support of the product law. -/
theorem survTo_eq_one_of_var_zero (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K)
    (hKW : K ≤ W) (hlam : 1 < lam) (hV : ∑ j, p j * (1 - p j) = 0) (x : Fin W → Bool)
    (hx : bernLaw p x ≠ 0) (k : ℕ) : survTo lam p K T k x = 1 := by
  have hq := pbin_univ_pos hKW hp hK
  have hvj : ∀ j, p j * (1 - p j) = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hp j).1 (sub_nonneg.mpr (hp j).2))).mp hV j (mem_univ j)
  have hxj : ∀ j, (if x j then (1 : ℝ) else 0) - p j = 0 := by
    intro j
    have hb : bern (p j) (x j) ≠ 0 := by
      unfold bernLaw prodLaw at hx
      exact Finset.prod_ne_zero_iff.mp hx j (mem_univ j)
    have et : bern (p j) true = p j := rfl
    have ef : bern (p j) false = 1 - p j := rfl
    rcases mul_eq_zero.mp (hvj j) with h | h
    · cases hb' : x j with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      | true =>
        rw [hb', et] at hb
        exact absurd h hb
    · cases hb' : x j with
      | false =>
        rw [hb', ef] at hb
        exact absurd h hb
      | true =>
        simp only [↓reduceIte]
        exact h
  have hZ : ∀ S : Finset (Fin W), 1 ≤ Zratio p K S x := by
    intro S
    have h := deficit_core (K := K) hp S x (D := 1)
      (fun c => pbin_adjacent_le_one p Sᶜ (fun j _ => hp j) c)
    rw [Finset.sum_eq_zero fun j _ => hxj j, Finset.sum_eq_zero fun j _ => hvj j, abs_zero,
      Real.sqrt_zero, add_zero, mul_zero] at h
    unfold Zratio
    rw [le_div_iff₀ hq]
    linarith
  unfold survTo
  exact Finset.prod_eq_one fun r _ =>
    min_eq_left (one_le_mul_of_one_le_of_one_le hlam.le (hZ _))

end Loss

section Main

variable {σ : Type*} [Fintype σ] {O : Type*} {p : Fin W → ℝ}

theorem prunedMiss_slice_le_of_pos (𝒜 : RandAlg σ (Fin W) Bool O d)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K) (hKW : K ≤ W) {lam : ℝ} (hlam : 1 < lam)
    {a : ℝ} (ha : ∀ j, 0 < p j → meanLoad 𝒜 lam p K j ≤ a)
    (hV : 0 < ∑ j, p j * (1 - p j)) :
    ∑ x, sliceLaw p K x * prunedMiss 𝒜 lam p K x ≤ 256 * a / (lam * (1 - 1 / lam) ^ 2) := by
  have hl0 : 0 < lam := by linarith
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = lam * (1 - 1 / lam) ^ 2 := ⟨_, rfl⟩
  have hc1pos : 0 < c1 := by
    have h1 : 0 < 1 - 1 / lam := by
      rw [sub_pos, div_lt_one hl0]
      exact hlam
    rw [hc1]
    positivity
  have htree : ∀ s, ∑ x, sliceLaw p K x * (1 - survTo lam p K (𝒜.tree s) d x)
      ≤ 1 / c1 * (128 / (∑ j, p j * (1 - p j))) *
        (2 * ∑ j, p j * (1 - p j) * treeLoad lam p K (𝒜.tree s) j) := by
    intro s
    rw [hc1, ← sum_var_treeLoad]
    exact tree_prune_le (𝒜.tree s) hp hK hKW hV hlam
  have hsum : ∑ j, p j * (1 - p j) * meanLoad 𝒜 lam p K j ≤ a * ∑ j, p j * (1 - p j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases (hp j).1.eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have h1 := mul_le_mul_of_nonneg_left (ha j h0)
        (mul_nonneg (hp j).1 (sub_nonneg.mpr (hp j).2))
      linarith
  have hmean : ∑ j, p j * (1 - p j) * meanLoad 𝒜 lam p K j
      = ∑ s, 𝒜.q s * ∑ j, p j * (1 - p j) * treeLoad lam p K (𝒜.tree s) j := by
    simp_rw [meanLoad_eq_treeLoad, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨V, hVd⟩ : ∃ V : ℝ, V = ∑ j, p j * (1 - p j) := ⟨_, rfl⟩
  rw [← hVd] at hV htree hsum
  rw [← hc1]
  have hC : 0 ≤ 1 / c1 * (128 / V) :=
    mul_nonneg (one_div_nonneg.mpr hc1pos.le) (div_nonneg (by norm_num) hV.le)
  calc ∑ x, sliceLaw p K x * prunedMiss 𝒜 lam p K x
      = ∑ s, 𝒜.q s * ∑ x, sliceLaw p K x * (1 - survTo lam p K (𝒜.tree s) d x) := by
        unfold prunedMiss
        rw [Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _, Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ s, 𝒜.q s * (1 / c1 * (128 / V) *
          (2 * ∑ j, p j * (1 - p j) * treeLoad lam p K (𝒜.tree s) j)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (htree s) (𝒜.q_nonneg s)
    _ = 1 / c1 * (128 / V) * (2 * ∑ j, p j * (1 - p j) * meanLoad 𝒜 lam p K j) := by
        rw [hmean, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ 1 / c1 * (128 / V) * (2 * (a * V)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ = 256 * a / c1 := by
        have hVne : V ≠ 0 := hV.ne'
        have hcne : c1 ≠ 0 := hc1pos.ne'
        field_simp
        ring

/-- **Loss from pruning.**  Under the slice law the pruned algorithm stops early with
probability at most `256 a / (λ (1 - 1/λ)²)`, when every live coordinate has pruned mean
load at most `a` under the product law. -/
theorem prunedMiss_slice_le (𝒜 : RandAlg σ (Fin W) Bool O d)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K) (hKW : K ≤ W) {lam : ℝ} (hlam : 1 < lam)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ j, 0 < p j → meanLoad 𝒜 lam p K j ≤ a) :
    ∑ x, sliceLaw p K x * prunedMiss 𝒜 lam p K x ≤ 256 * a / (lam * (1 - 1 / lam) ^ 2) := by
  rcases (variance_nonneg hp univ).eq_or_lt with hV | hV
  · have hrhs : 0 ≤ 256 * a / (lam * (1 - 1 / lam) ^ 2) :=
      div_nonneg (mul_nonneg (by norm_num) ha0) (mul_nonneg (by linarith) (sq_nonneg _))
    refine le_trans (le_of_eq ?_) hrhs
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : bernLaw p x = 0
    · unfold sliceLaw
      rw [hx]
      simp
    · have h0 : prunedMiss 𝒜 lam p K x = 0 := by
        unfold prunedMiss
        exact Finset.sum_eq_zero fun s _ => by
          rw [survTo_eq_one_of_var_zero (𝒜.tree s) hp hK hKW hlam hV.symm x hx d]
          simp
      rw [h0, mul_zero]
  · exact prunedMiss_slice_le_of_pos 𝒜 hp hK hKW hlam ha hV

end Main

end AdaptiveSearch
