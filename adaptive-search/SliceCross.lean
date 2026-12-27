module

public import Basic
public import SearchBound
public import SliceFourier
public import SimMoments

@[expose] public section

/-! # One crossing on the slice (paper, "The price of conditioning" and "Later stages")

The residual slice ratio `Z` is at most `5 √R` always and `O(1/√c)` when a fraction `c` of
the variance is still unseen; conditioning on the slice costs `𝔼 ln Z` in the transcript
divergence; and the finite simulation of Theorem 2 exposes more than half of the variance
only with probability `2 m κ`. -/

namespace AdaptiveSearch

open Finset

/-! ## Bounds on the residual slice ratio -/

section Ratio

variable {W K : ℕ} {p : Fin W → ℝ}

/-- X1: the global bound on the slice ratio. -/
theorem Zratio_le_global (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K) (hKW : K ≤ W)
    (S : Finset (Fin W)) (x : Fin W → Bool) :
    Zratio p K S x ≤ 5 * Real.sqrt ((W : ℝ) - K + 1) := by
  have hpos := pbin_univ_pos hKW hp hK
  have hlow := slice_lower_R hKW p hp hK
  have hK' : (K : ℝ) ≤ W := by exact_mod_cast hKW
  have hs : 0 < 5 * Real.sqrt ((W : ℝ) - K + 1) :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith))
  have hnum : pbin p Sᶜ ((K : ℤ) - (onesIn S x : ℤ)) ≤ 1 := pbin_le_one p _ (fun j _ => hp j) _
  unfold Zratio
  rw [div_le_iff₀ hpos]
  have h1 : 1 ≤ 5 * Real.sqrt ((W : ℝ) - K + 1) * pbin p univ (K : ℤ) := by
    have h := mul_le_mul_of_nonneg_left hlow hs.le
    rwa [mul_one_div_cancel hs.ne'] at h
  exact hnum.trans h1

/-- The real-number computation behind the residual bounds. -/
theorem ratio_core {N D V U c : ℝ} (hN0 : 0 ≤ N) (hN1 : N ≤ 1)
    (hNU : 0 < U → N ≤ Real.sqrt (Real.pi / (8 * U)))
    (hD : 1 / Real.sqrt (2 * Real.pi * Real.exp 1 * (V + 1 / 12)) ≤ D) (hV : 0 < V)
    (hc : 0 < c) (hU : c * V ≤ U) : N / D ≤ Real.sqrt (max 19.36 (7.3 / c)) := by
  have hπ0 := Real.pi_pos
  have he0 := Real.exp_pos 1
  have hpe : Real.pi * Real.exp 1 ≤ 8.54 := by
    have h : Real.pi * Real.exp 1 ≤ 3.1416 * 2.7182818286 :=
      mul_le_mul Real.pi_lt_d4.le Real.exp_one_lt_d9.le he0.le (by norm_num)
    norm_num at h
    linarith
  have hppe : Real.pi * (Real.pi * Real.exp 1) ≤ 26.83 := by
    have h : Real.pi * (Real.pi * Real.exp 1) ≤ 3.1416 * 8.54 :=
      mul_le_mul Real.pi_lt_d4.le hpe (mul_pos hπ0 he0).le (by norm_num)
    norm_num at h
    linarith
  have hA : 0 < 2 * Real.pi * Real.exp 1 * (V + 1 / 12) :=
    mul_pos (mul_pos (mul_pos two_pos hπ0) he0) (by linarith)
  have hsA := Real.sqrt_pos.2 hA
  have hD0 : 0 < D := lt_of_lt_of_le (one_div_pos.2 hsA) hD
  have hinv : 1 / D ≤ Real.sqrt (2 * Real.pi * Real.exp 1 * (V + 1 / 12)) := by
    rw [div_le_iff₀ hD0]
    have h := mul_le_mul_of_nonneg_left hD hsA.le
    rwa [mul_one_div_cancel hsA.ne'] at h
  have h1 : N / D ≤ N * Real.sqrt (2 * Real.pi * Real.exp 1 * (V + 1 / 12)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv hN0
  refine h1.trans (Real.le_sqrt_of_sq_le ?_)
  rw [mul_pow, Real.sq_sqrt hA.le]
  have hN2 : N ^ 2 ≤ 1 := by nlinarith
  rcases lt_or_ge V 1 with hV1 | hV1
  · refine le_trans ?_ (le_max_left _ _)
    have hA1 : 2 * Real.pi * Real.exp 1 * (V + 1 / 12) ≤ 19.36 := by
      have h := mul_le_mul_of_nonneg_left hpe (by linarith : (0 : ℝ) ≤ 2 * (V + 1 / 12))
      nlinarith
    calc N ^ 2 * (2 * Real.pi * Real.exp 1 * (V + 1 / 12))
        ≤ 1 * (2 * Real.pi * Real.exp 1 * (V + 1 / 12)) :=
          mul_le_mul_of_nonneg_right hN2 hA.le
      _ ≤ 19.36 := by linarith
  · refine le_trans ?_ (le_max_right _ _)
    have hcV : 0 < c * V := mul_pos hc hV
    have hU0 : 0 < U := lt_of_lt_of_le hcV hU
    have hNsq : N ^ 2 ≤ Real.pi / (8 * U) := by
      have h := pow_le_pow_left₀ hN0 (hNU hU0) 2
      rwa [Real.sq_sqrt (by positivity)] at h
    have hNsq' : N ^ 2 ≤ Real.pi / (8 * (c * V)) :=
      hNsq.trans (div_le_div_of_nonneg_left hπ0.le (by positivity) (by linarith))
    have hAV : Real.pi * (2 * Real.pi * Real.exp 1 * (V + 1 / 12)) ≤ 58.4 * V := by
      have h := mul_le_mul_of_nonneg_right hppe (by linarith : (0 : ℝ) ≤ 2 * (V + 1 / 12))
      nlinarith
    calc N ^ 2 * (2 * Real.pi * Real.exp 1 * (V + 1 / 12))
        ≤ Real.pi / (8 * (c * V)) * (2 * Real.pi * Real.exp 1 * (V + 1 / 12)) :=
          mul_le_mul_of_nonneg_right hNsq' hA.le
      _ = Real.pi * (2 * Real.pi * Real.exp 1 * (V + 1 / 12)) / (8 * (c * V)) := by ring
      _ ≤ 58.4 * V / (8 * (c * V)) := div_le_div_of_nonneg_right hAV (by positivity)
      _ = 7.3 / c := by
          field_simp
          norm_num

/-- The residual bound with an explicit constant: if a fraction `c` of the variance is
outside `S`, the slice ratio is at most `√(max 19.36 (7.3 / c))`. -/
theorem Zratio_le_core (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K)
    (hV : 0 < ∑ j, p j * (1 - p j)) {c : ℝ} (hc : 0 < c) (S : Finset (Fin W))
    (x : Fin W → Bool) (hres : c * ∑ j, p j * (1 - p j) ≤ ∑ j ∈ Sᶜ, p j * (1 - p j)) :
    Zratio p K S x ≤ Real.sqrt (max 19.36 (7.3 / c)) := by
  have hsl := slice_lower p univ (fun j _ => hp j) K hK
  exact ratio_core (pbin_nonneg p _ (fun j _ => hp j) _) (pbin_le_one p _ (fun j _ => hp j) _)
    (fun hU => pbin_atom_le p Sᶜ (fun j _ => hp j) hU _) hsl hV hc hres

/-- X2: the residual bound. -/
theorem Zratio_le_resid (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K) (hKW : K ≤ W)
    (hV : 0 < ∑ j, p j * (1 - p j)) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (S : Finset (Fin W))
    (x : Fin W → Bool) (hres : c * ∑ j, p j * (1 - p j) ≤ ∑ j ∈ Sᶜ, p j * (1 - p j)) :
    Zratio p K S x ≤ 4.4 / Real.sqrt c := by
  have _ := hKW
  refine (Zratio_le_core hp hK hV hc S x hres).trans ?_
  have h44 : (4.4 : ℝ) = Real.sqrt 19.36 := by
    rw [show (19.36 : ℝ) = 4.4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h44, ← Real.sqrt_div' _ hc.le]
  refine Real.sqrt_le_sqrt (max_le ?_ ?_)
  · rw [le_div_iff₀ hc]
    nlinarith
  · exact div_le_div_of_nonneg_right (by norm_num) hc.le

/-- The residual bound when at least half of the variance is unseen. -/
theorem Zratio_le_half (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K)
    (hV : 0 < ∑ j, p j * (1 - p j)) (S : Finset (Fin W)) (x : Fin W → Bool)
    (hres : (∑ j, p j * (1 - p j)) / 2 ≤ ∑ j ∈ Sᶜ, p j * (1 - p j)) :
    Zratio p K S x ≤ 4.4 := by
  have h := Zratio_le_core hp hK hV (c := 1 / 2) (by norm_num) S x (by linarith)
  refine h.trans ?_
  have h44 : (4.4 : ℝ) = Real.sqrt 19.36 := by
    rw [show (19.36 : ℝ) = 4.4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h44]
  exact Real.sqrt_le_sqrt (max_le le_rfl (by norm_num))

/-! ## The price of conditioning -/

/-- Cylinders of the slice law: the product cylinder times the slice ratio. -/
theorem cyl_sliceLaw (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (K : ℕ) (S : Finset (Fin W)) (x : Fin W → Bool) :
    cyl (sliceLaw p K) S x = cyl (bernLaw p) S x * Zratio p K S x := by
  have h1 : cyl (sliceLaw p K) S x =
      (∑ y : Fin W → Bool, if (∀ j ∈ S, y j = x j) ∧ wt y = K then bernLaw p y else 0) /
        pbin p univ (K : ℤ) := by
    unfold cyl
    rw [sum_div]
    refine sum_congr rfl fun y _ => ?_
    unfold sliceLaw
    by_cases hw : wt y = K
    · simp only [hw, and_true, ↓reduceIte]
      split_ifs <;> simp
    · simp [hw]
  have h2 : cyl (bernLaw p) S x = ∏ j ∈ S, bern (p j) (x j) :=
    cyl_prodLaw (P := fun j => bern (p j)) (fun j => isLaw_bern (hp j).1 (hp j).2) S x
  rw [h1, bernLaw_cyl_wt, h2]
  unfold Zratio onesIn
  ring

/-- X3: the price of conditioning on the slice. -/
theorem price_of_conditioning (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K) (hKW : K ≤ W)
    (R : Reveal (Fin W) Bool) (E : Finset (Fin W → Bool))
    (hEs : ∀ x ∈ E, wt x = K ∧ 0 < bernLaw p x) (hE : 0 < ∑ x ∈ E, sliceLaw p K x) :
    R.div (condLaw (sliceLaw p K) E) (bernLaw p) ≤
      Real.log (1 / ∑ x ∈ E, sliceLaw p K x) +
        ∑ x, condLaw (sliceLaw p K) E x * Real.log (Zratio p K (R.S x) x) := by
  have hpos := pbin_univ_pos hKW hp hK
  have hS := isLaw_sliceLaw (K := K) hp hpos
  have hμ := isLaw_condLaw hS.1 hE
  have hacS := absCont_condLaw hS.1 E
  have hP0 : ∀ x, 0 ≤ bernLaw p x := bernLaw_nonneg hp
  have key : ∀ x, condLaw (sliceLaw p K) E x *
        Real.log (cyl (condLaw (sliceLaw p K) E) (R.S x) x / cyl (bernLaw p) (R.S x) x) =
      condLaw (sliceLaw p K) E x *
          Real.log (cyl (condLaw (sliceLaw p K) E) (R.S x) x / cyl (sliceLaw p K) (R.S x) x) +
        condLaw (sliceLaw p K) E x * Real.log (Zratio p K (R.S x) x) := by
    intro x
    rcases (hμ.1 x).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have hxE := mem_of_condLaw_pos h0
      have hcμ : 0 < cyl (condLaw (sliceLaw p K) E) (R.S x) x :=
        lt_of_lt_of_le h0 (le_cyl hμ.1 _ _)
      have hcS : 0 < cyl (sliceLaw p K) (R.S x) x :=
        lt_of_lt_of_le (hacS x h0) (le_cyl hS.1 _ _)
      have hcP : 0 < cyl (bernLaw p) (R.S x) x :=
        lt_of_lt_of_le (hEs x hxE).2 (le_cyl hP0 _ _)
      have hcyl := cyl_sliceLaw hp K (R.S x) x
      have hZ : 0 < Zratio p K (R.S x) x := by
        rw [hcyl] at hcS
        exact (mul_pos_iff_of_pos_left hcP).1 hcS
      rw [← mul_add, hcyl, Real.log_div hcμ.ne' hcP.ne', Real.log_div hcμ.ne' (mul_pos hcP hZ).ne',
        Real.log_mul hcP.ne' hZ.ne']
      ring
  have hdiv : R.div (condLaw (sliceLaw p K) E) (bernLaw p) =
      R.div (condLaw (sliceLaw p K) E) (sliceLaw p K) +
        ∑ x, condLaw (sliceLaw p K) E x * Real.log (Zratio p K (R.S x) x) := by
    unfold Reveal.div
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => key x
  rw [hdiv]
  have h := R.div_le_klDiv hμ hS hacS
  rw [klDiv_condLaw hS.1 hE] at h
  linarith

end Ratio

/-! ## One crossing on the slice -/

section Crossing

variable {W K : ℕ}

theorem BatchAlg.askedBefore_subset_asked {ι A O : Type*} [DecidableEq ι] {d : ℕ}
    (T : BatchAlg ι A O d) {r : ℕ} (hr : r ≤ d) (x : ι → A) : T.askedBefore r x ⊆ T.asked x :=
  biUnion_subset_biUnion_of_subset_left _ (range_mono hr)

/-- The simulation of Theorem 2 exposes on average at most `m` times the weight exposed by
one run of the algorithm. -/
theorem sim_exposure_le {σ O : Type*} [Fintype σ] {k : ℕ} (ℬ : RandAlg σ (Fin W) Bool O k)
    (δ : ℕ → ℝ) (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) (m : ℕ) (hm : 1 ≤ m) (v : Fin W → ℝ) (hv : ∀ j, 0 ≤ v j)
    (x : Fin W → Bool) :
    ∑ ω : Fin m → σ × Fin (k + 1), simWeight ℬ.q m δ k ω * ∑ j ∈ (simReveal ℬ ω).S x, v j ≤
      m * ∑ j, v j * ℬ.load j x := by
  classical
  have hite0 : ∀ (s : σ) (j : Fin W), 0 ≤ (if j ∈ (ℬ.tree s).asked x then v j else 0) :=
    fun s j => by split_ifs; exacts [hv j, le_rfl]
  have h1 : ∀ ω : Fin m → σ × Fin (k + 1), ∑ j ∈ (simReveal ℬ ω).S x, v j ≤
      ∑ a, ∑ j, if j ∈ (ℬ.tree (ω a).1).asked x then v j else 0 := by
    intro ω
    have e : ∑ j ∈ (simReveal ℬ ω).S x, v j =
        ∑ j, if j ∈ (simReveal ℬ ω).S x then v j else 0 := by
      rw [sum_ite_mem, univ_inter]
    rw [e, sum_comm]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ (simReveal ℬ ω).S x
    · have hj' := hj
      rw [simReveal_S, mem_biUnion] at hj'
      obtain ⟨a, _, ha⟩ := hj'
      have hmem : j ∈ (ℬ.tree (ω a).1).asked x :=
        (ℬ.tree (ω a).1).askedBefore_subset_asked (Nat.lt_succ_iff.mp (ω a).2.2) x ha
      have h := single_le_sum (f := fun a => if j ∈ (ℬ.tree (ω a).1).asked x then v j else 0)
        (fun a _ => hite0 _ j) (mem_univ a)
      simp only [hmem, ↓reduceIte] at h
      simpa only [hj, ↓reduceIte] using h
    · simp only [hj, ↓reduceIte]
      exact sum_nonneg fun a _ => hite0 _ j
  have hU : ∑ y : σ × Fin (k + 1), ℬ.q y.1 * stopLaw m δ k y.2 * 1 = 1 := by
    have h := sum_copy (d := k) ℬ.q m δ (fun _ _ => 1)
    simp only [mul_one] at h ⊢
    rw [h, stopLaw_sum]
    simpa using ℬ.q_sum
  have hpi := pi_first_moment (m := m) (fun y : σ × Fin (k + 1) => ℬ.q y.1 * stopLaw m δ k y.2)
    (fun _ => 1) (fun y => ∑ j, if j ∈ (ℬ.tree y.1).asked x then v j else 0) hU hm
  have hc := sum_copy (d := k) ℬ.q m δ
    (fun s _ => ∑ j, if j ∈ (ℬ.tree s).asked x then v j else 0)
  simp only [prod_const_one, mul_one, one_mul] at hpi
  rw [hc] at hpi
  simp only [← sum_mul, stopLaw_sum, one_mul] at hpi
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h3 : ∑ s, ℬ.q s * ∑ j, (if j ∈ (ℬ.tree s).asked x then v j else 0) =
      ∑ j, v j * ℬ.load j x := by
    unfold RandAlg.load
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  calc ∑ ω : Fin m → σ × Fin (k + 1), simWeight ℬ.q m δ k ω * ∑ j ∈ (simReveal ℬ ω).S x, v j
      ≤ ∑ ω : Fin m → σ × Fin (k + 1), simWeight ℬ.q m δ k ω *
          ∑ a, ∑ j, if j ∈ (ℬ.tree (ω a).1).asked x then v j else 0 :=
        sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (h1 ω) (simWeight_nonneg ℬ.q m δ ℬ.q_nonneg hδ0 ω)
    _ = m * ∑ ω : Fin m → σ × Fin (k + 1), (∏ a, ℬ.q (ω a).1 * stopLaw m δ k (ω a).2) *
          (1 / (m : ℝ) * ∑ a, ∑ j, if j ∈ (ℬ.tree (ω a).1).asked x then v j else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        unfold simWeight
        field_simp
    _ = m * ∑ j, v j * ℬ.load j x := by rw [hpi, h3]

/-- The slice ratio is at most `4.4`, except when more than half of the variance has been
revealed, where the global bound is used. -/
theorem log_Zratio_le {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K)
    (hKW : K ≤ W) (hV : 0 < ∑ j, p j * (1 - p j)) (S : Finset (Fin W)) (x : Fin W → Bool) :
    Real.log (Zratio p K S x) ≤ Real.log 4.4 +
      if (∑ j, p j * (1 - p j)) / 2 < ∑ j ∈ S, p j * (1 - p j)
        then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0 := by
  have hK' : (K : ℝ) ≤ W := by exact_mod_cast hKW
  have hR1 : (1 : ℝ) ≤ (W : ℝ) - K + 1 := by linarith
  have hL : 0 ≤ Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 :=
    add_nonneg (Real.log_nonneg (by norm_num)) (div_nonneg (Real.log_nonneg hR1) (by norm_num))
  have h44 : 0 ≤ Real.log 4.4 := Real.log_nonneg (by norm_num)
  rcases (Zratio_nonneg (K := K) hp S x).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    split_ifs <;> linarith
  · split_ifs with h
    · have hg := Zratio_le_global hp hK hKW S x
      have hs : 0 < Real.sqrt ((W : ℝ) - K + 1) := Real.sqrt_pos.2 (by linarith)
      have h1 := Real.log_le_log h0 hg
      rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by linarith)] at h1
      linarith
    · have hsplit := sum_add_sum_compl S fun j => p j * (1 - p j)
      have h1 := Real.log_le_log h0 (Zratio_le_half hp hK hV S x (by linarith))
      linarith

/-- X4: one crossing on the slice, through the finite simulation of Theorem 2. -/
theorem slice_crossing {σ O : Type*} [Fintype σ] {k : ℕ} (ℬ : RandAlg σ (Fin W) Bool O k)
    (hk : 1 ≤ k) {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hK : ∑ j, p j = K)
    (hKW : K ≤ W) (hV : 0 < ∑ j, p j * (1 - p j))
    (E : Finset (Fin W → Bool)) (hEs : ∀ x ∈ E, wt x = K ∧ 0 < bernLaw p x)
    (hE : 0 < ∑ x ∈ E, sliceLaw p K x)
    (b : σ → (Fin W → Bool) → Prop) [∀ s x, Decidable (b s x)]
    (hb : ∀ s x y, (∀ i ∈ (ℬ.tree s).asked x, y i = x i) → (b s y ↔ b s x))
    (δ : ℕ → ℝ) (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) (hδ : ∀ ℓ, ℓ + 1 < k → 0 < δ ℓ) (m : ℕ) (hm : 1 ≤ m)
    {C κ : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ E, ∀ j, 0 < p j → p j < 1 → ∀ r < k,
      Real.exp (∑ ℓ ∈ Finset.range r, ℬ.firstProb j ℓ x / δ ℓ) *
        (1 / (m : ℝ) + ∑ ℓ ∈ Finset.range (r + 1), δ ℓ + ℬ.firstProb j r x) ≤ C)
    (hκ : ∀ x ∈ E, ∑ j, p j * (1 - p j) * ℬ.load j x ≤ κ * ∑ j, p j * (1 - p j)) :
    binaryKL (eventAcceptance (sliceLaw p K) (fun x => ∑ s, if b s x then ℬ.q s else 0) E)
        (testMean (bernLaw p) fun x => ∑ s, if b s x then ℬ.q s else 0) ≤
      C * (Real.log (1 / ∑ x ∈ E, sliceLaw p K x) +
        (Real.log 4.4 + 2 * m * κ * (Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2))) := by
  classical
  have hpos := pbin_univ_pos hKW hp hK
  have hS := isLaw_sliceLaw (K := K) hp hpos
  have hμ := isLaw_condLaw hS.1 hE
  have hP : ∀ j, IsLaw (bern (p j)) := fun j => isLaw_bern (hp j).1 (hp j).2
  have hν : IsLaw (bernLaw p) := isLaw_bernLaw p hp
  have hac : AbsCont (condLaw (sliceLaw p K) E) (bernLaw p) := fun x hx =>
    (hEs x (mem_of_condLaw_pos hx)).2
  have hK' : (K : ℝ) ≤ W := by exact_mod_cast hKW
  have hL : 0 ≤ Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 :=
    add_nonneg (Real.log_nonneg (by norm_num))
      (div_nonneg (Real.log_nonneg (by linarith)) (by norm_num))
  have hw0 := simWeight_nonneg (d := k) ℬ.q m δ ℬ.q_nonneg hδ0
  have hw1 := simWeight_sum (d := k) ℬ.q m δ ℬ.q_sum hδ0
  -- Theorem 2 and data processing
  have h1 := batchProfile_finite ℬ (P := fun j => bern (p j)) hP hμ hac hk δ hδ0 hδ m hm hC0
    fun x hx j hj r hr => hC x (mem_of_condLaw_pos hx) j (stochastic_live hj)
      (by simpa [bern] using hj true) r hr
  have h2 := Reveal.binaryKL_le_div_mix ℬ.q_nonneg ℬ.q_sum (fun s => (ℬ.tree s).toReveal) b hb
    hμ hν hac
  rw [sum_seed_swap ℬ.q (condLaw (sliceLaw p K) E) b, sum_seed_swap ℬ.q (bernLaw p) b,
    sum_condLaw_mul, ← RandAlg.transcriptDiv_eq] at h2
  refine h2.trans (h1.trans (mul_le_mul_of_nonneg_left ?_ hC0))
  -- the price of conditioning, pointwise in the simulation randomness
  have h3 : ∀ ω : Fin m → σ × Fin (k + 1),
      (simReveal ℬ ω).div (condLaw (sliceLaw p K) E) (bernLaw p) ≤
        Real.log (1 / ∑ x ∈ E, sliceLaw p K x) + Real.log 4.4 +
          ∑ x, condLaw (sliceLaw p K) E x *
            (if (∑ j, p j * (1 - p j)) / 2 < ∑ j ∈ (simReveal ℬ ω).S x, p j * (1 - p j)
              then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0) := by
    intro ω
    have hx3 := price_of_conditioning hp hK hKW (simReveal ℬ ω) E hEs hE
    have hle : ∑ x, condLaw (sliceLaw p K) E x *
          Real.log (Zratio p K ((simReveal ℬ ω).S x) x) ≤
        ∑ x, condLaw (sliceLaw p K) E x * (Real.log 4.4 +
          (if (∑ j, p j * (1 - p j)) / 2 < ∑ j ∈ (simReveal ℬ ω).S x, p j * (1 - p j)
            then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0)) :=
      sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (log_Zratio_le hp hK hKW hV _ x) (hμ.1 x)
    simp only [mul_add] at hle
    rw [sum_add_distrib, ← sum_mul, hμ.2, one_mul] at hle
    linarith
  -- Markov's inequality for the exposed variance
  have h6 : ∀ x, condLaw (sliceLaw p K) E x *
        ∑ ω : Fin m → σ × Fin (k + 1), simWeight ℬ.q m δ k ω *
          (if (∑ j, p j * (1 - p j)) / 2 < ∑ j ∈ (simReveal ℬ ω).S x, p j * (1 - p j)
            then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0) ≤
      condLaw (sliceLaw p K) E x *
        (2 * m * κ * (Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2)) := by
    intro x
    rcases (hμ.1 x).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ h0.le
      have hxE := mem_of_condLaw_pos h0
      have hexp := sim_exposure_le ℬ δ hδ0 m hm (fun j => p j * (1 - p j))
        (fun j => mul_nonneg (hp j).1 (sub_nonneg.2 (hp j).2)) x
      have hpt : ∀ ω : Fin m → σ × Fin (k + 1), simWeight ℬ.q m δ k ω *
            (if (∑ j, p j * (1 - p j)) / 2 < ∑ j ∈ (simReveal ℬ ω).S x, p j * (1 - p j)
              then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0) ≤
          (Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2) * (2 / ∑ j, p j * (1 - p j)) *
            (simWeight ℬ.q m δ k ω * ∑ j ∈ (simReveal ℬ ω).S x, p j * (1 - p j)) := by
        intro ω
        have he0 : 0 ≤ ∑ j ∈ (simReveal ℬ ω).S x, p j * (1 - p j) :=
          sum_nonneg fun j _ => mul_nonneg (hp j).1 (sub_nonneg.2 (hp j).2)
        have hin : (if (∑ j, p j * (1 - p j)) / 2 < ∑ j ∈ (simReveal ℬ ω).S x, p j * (1 - p j)
              then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0) ≤
            (Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2) * (2 / ∑ j, p j * (1 - p j)) *
              ∑ j ∈ (simReveal ℬ ω).S x, p j * (1 - p j) := by
          split_ifs with h
          · have h1' : 1 ≤ 2 / (∑ j, p j * (1 - p j)) *
                ∑ j ∈ (simReveal ℬ ω).S x, p j * (1 - p j) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hV]
              linarith
            have h2' := mul_le_mul_of_nonneg_left h1' hL
            rw [mul_one, ← mul_assoc] at h2'
            exact h2'
          · exact mul_nonneg (mul_nonneg hL (div_nonneg zero_le_two hV.le)) he0
        have h := mul_le_mul_of_nonneg_left hin (hw0 ω)
        refine h.trans_eq ?_
        ring
      have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hpt ω
      rw [← mul_sum] at hsum
      refine hsum.trans ?_
      have hκx := hκ x hxE
      have hfin : (2 / ∑ j, p j * (1 - p j)) *
          ∑ ω : Fin m → σ × Fin (k + 1), simWeight ℬ.q m δ k ω *
            ∑ j ∈ (simReveal ℬ ω).S x, p j * (1 - p j) ≤ 2 * m * κ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hV]
        have hmk : (m : ℝ) * ∑ j, p j * (1 - p j) * ℬ.load j x ≤
            m * (κ * ∑ j, p j * (1 - p j)) :=
          mul_le_mul_of_nonneg_left hκx (Nat.cast_nonneg m)
        linarith
      have h := mul_le_mul_of_nonneg_left hfin hL
      rw [← mul_assoc] at h
      refine h.trans_eq ?_
      ring
  calc ∑ ω : Fin m → σ × Fin (k + 1), simWeight ℬ.q m δ k ω *
        (simReveal ℬ ω).div (condLaw (sliceLaw p K) E) (bernLaw p)
      ≤ ∑ ω : Fin m → σ × Fin (k + 1), simWeight ℬ.q m δ k ω *
          (Real.log (1 / ∑ x ∈ E, sliceLaw p K x) + Real.log 4.4 +
            ∑ x, condLaw (sliceLaw p K) E x *
              (if (∑ j, p j * (1 - p j)) / 2 < ∑ j ∈ (simReveal ℬ ω).S x, p j * (1 - p j)
                then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0)) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h3 ω) (hw0 ω)
    _ = Real.log (1 / ∑ x ∈ E, sliceLaw p K x) + Real.log 4.4 +
          ∑ x, condLaw (sliceLaw p K) E x *
            ∑ ω : Fin m → σ × Fin (k + 1), simWeight ℬ.q m δ k ω *
              (if (∑ j, p j * (1 - p j)) / 2 < ∑ j ∈ (simReveal ℬ ω).S x, p j * (1 - p j)
                then Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2 else 0) := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul, mul_sum]
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun x _ => sum_congr rfl fun ω _ => ?_
        ring
    _ ≤ Real.log (1 / ∑ x ∈ E, sliceLaw p K x) + Real.log 4.4 +
          ∑ x, condLaw (sliceLaw p K) E x *
            (2 * m * κ * (Real.log 5 + Real.log ((W : ℝ) - K + 1) / 2)) :=
        add_le_add_right (sum_le_sum fun x _ => h6 x) _
    _ = _ := by
        rw [← sum_mul, hμ.2, one_mul]
        ring

end Crossing

end AdaptiveSearch
