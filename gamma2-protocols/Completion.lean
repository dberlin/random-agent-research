import TwoRound

/-!
# The joint completion of Theorem 3

Labels form a finite type `L` with a probability vector `p`. Bob's right factors `v_ℓ` lie in
mutually orthogonal blocks with `‖v_ℓ‖² ≤ P² p_ℓ`; `V = ∑ v_ℓ` and `v'_ℓ = v_ℓ - p_ℓ V`.

* `variance_eq`: `∑ p_ℓ d_ℓ² - (∑ p_ℓ d_ℓ)² = ∑ p_ℓ (d_ℓ - d̄)²` when `∑ p = 1`.
* `quad_le`: `dᵀ H d ≤ P² dᵀ C d`, where `H` is the Gram matrix of the `v'_ℓ` and
  `C = diag(p) - p pᵀ`.
* `completion_psd`: if `P² ≤ h - 1` then `C - H/(h-1)` is positive semidefinite.
* `zsum_zero`: vectors `z_ℓ` with Gram matrix `C - H/(h-1)` sum to zero.
* In the space `Unit ⊕ ((Fin h × κ) ⊕ ζ)` (root direction, tensor space, completion space),
  Alice's vectors `(e + √(h-1) ρ_j ⊗ u)/h` and Bob's family
  `p_ℓ e + ρ_j ⊗ v'_ℓ/√(h-1) + z_ℓ`:
  `bob_family_gram` (Gram matrix `diag(p)`), `bob_family_sum` (sum `e`), `alice_family_orth`,
  `alice_family_sum`, and `family_leaf` (the leaf entry `B_ℓ/h`).
-/

namespace Gamma2Protocols

open Finset

section Bilinear

variable {κ : Type*} [Fintype κ] {L : Type*} [Fintype L]

lemma ip_sum_left (f : L → κ → ℝ) (v : κ → ℝ) : ip (∑ ℓ, f ℓ) v = ∑ ℓ, ip (f ℓ) v := by
  simp only [ip, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma ip_sum_right (u : κ → ℝ) (f : L → κ → ℝ) : ip u (∑ ℓ, f ℓ) = ∑ ℓ, ip u (f ℓ) := by
  rw [ip_comm, ip_sum_left]; simp_rw [ip_comm]

lemma ip_smul_left (c : ℝ) (u v : κ → ℝ) : ip (c • u) v = c * ip u v := by
  simp [ip, Finset.mul_sum, mul_assoc]

lemma ip_smul_right (c : ℝ) (u v : κ → ℝ) : ip u (c • v) = c * ip u v := by
  rw [ip_comm, ip_smul_left, ip_comm]

lemma ip_sub_left (u u' v : κ → ℝ) : ip (u - u') v = ip u v - ip u' v := by
  simp [ip, sub_mul, Finset.sum_sub_distrib]

lemma nsq_eq_zero {u : κ → ℝ} (h : nsq u = 0) : u = 0 := by
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (u k))).mp h k
    (Finset.mem_univ k)
  simpa using this

/-- The quadratic form of a Gram matrix is the squared norm of the combination. -/
lemma gram_quad (w : L → κ → ℝ) (d : L → ℝ) :
    ∑ ℓ, ∑ m, d ℓ * d m * ip (w ℓ) (w m) = nsq (∑ ℓ, d ℓ • w ℓ) := by
  rw [← ip_self, ip_sum_left]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  rw [ip_smul_left, ip_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [ip_smul_right]; ring

end Bilinear

section Quadratic

variable {κ : Type*} [Fintype κ] {L : Type*} [Fintype L] [DecidableEq L]

theorem variance_eq (p d : L → ℝ) (hp1 : ∑ ℓ, p ℓ = 1) :
    ∑ ℓ, p ℓ * d ℓ ^ 2 - (∑ ℓ, p ℓ * d ℓ) ^ 2 = ∑ ℓ, p ℓ * (d ℓ - ∑ m, p m * d m) ^ 2 := by
  set D := ∑ m, p m * d m
  have : ∀ ℓ, p ℓ * (d ℓ - D) ^ 2 = p ℓ * d ℓ ^ 2 - 2 * D * (p ℓ * d ℓ) + D ^ 2 * p ℓ := by
    intro ℓ; ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1]
  ring

/-- `v'_ℓ = v_ℓ - p_ℓ V` with `V = ∑ v`. -/
def centered (p : L → ℝ) (v : L → κ → ℝ) (ℓ : L) : κ → ℝ := v ℓ - p ℓ • ∑ m, v m

lemma centered_sum (p : L → ℝ) (hp1 : ∑ ℓ, p ℓ = 1) (v : L → κ → ℝ) :
    ∑ ℓ, centered p v ℓ = 0 := by
  simp only [centered, Finset.sum_sub_distrib, ← Finset.sum_smul, hp1, one_smul, sub_self]

/-- `∑ d_ℓ v'_ℓ = ∑ (d_ℓ - d̄) v_ℓ`. -/
lemma centered_comb (p : L → ℝ) (hp1 : ∑ ℓ, p ℓ = 1) (v : L → κ → ℝ) (d : L → ℝ) :
    ∑ ℓ, d ℓ • centered p v ℓ = ∑ ℓ, (d ℓ - ∑ m, p m * d m) • v ℓ := by
  simp only [centered, smul_sub, Finset.sum_sub_distrib, sub_smul, smul_smul]
  congr 1
  rw [← Finset.smul_sum, ← Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- **The key inequality** `dᵀ H d ≤ P² dᵀ C d` for orthogonal blocks with `‖v_ℓ‖² ≤ P² p_ℓ`. -/
theorem quad_le (p : L → ℝ) (hp : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∑ ℓ, p ℓ = 1) (v : L → κ → ℝ)
    (P : ℝ) (horth : ∀ ℓ m, ℓ ≠ m → ip (v ℓ) (v m) = 0) (hnorm : ∀ ℓ, nsq (v ℓ) ≤ P ^ 2 * p ℓ)
    (d : L → ℝ) :
    ∑ ℓ, ∑ m, d ℓ * d m * ip (centered p v ℓ) (centered p v m) ≤
      P ^ 2 * (∑ ℓ, p ℓ * d ℓ ^ 2 - (∑ ℓ, p ℓ * d ℓ) ^ 2) := by
  rw [gram_quad, centered_comb p hp1, variance_eq p d hp1, ← gram_quad]
  set D := ∑ m, p m * d m
  have hdiag : ∀ ℓ, ∑ m, (d ℓ - D) * (d m - D) * ip (v ℓ) (v m) = (d ℓ - D) ^ 2 * nsq (v ℓ) := by
    intro ℓ
    rw [Finset.sum_eq_single ℓ (fun m _ hm => by rw [horth ℓ m (Ne.symm hm), mul_zero])
      (fun h => absurd (Finset.mem_univ ℓ) h), ip_self]; ring
  simp_rw [hdiag]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun ℓ _ => ?_)
  calc (d ℓ - D) ^ 2 * nsq (v ℓ) ≤ (d ℓ - D) ^ 2 * (P ^ 2 * p ℓ) :=
        mul_le_mul_of_nonneg_left (hnorm ℓ) (sq_nonneg _)
    _ = P ^ 2 * (p ℓ * (d ℓ - D) ^ 2) := by ring

/-- **Positivity of the completion** `C - H/(h-1)` when `P² ≤ h - 1`. -/
theorem completion_psd (p : L → ℝ) (hp : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∑ ℓ, p ℓ = 1) (v : L → κ → ℝ)
    (P hm : ℝ) (hP : P ^ 2 ≤ hm) (horth : ∀ ℓ m, ℓ ≠ m → ip (v ℓ) (v m) = 0)
    (hnorm : ∀ ℓ, nsq (v ℓ) ≤ P ^ 2 * p ℓ) (d : L → ℝ) :
    0 ≤ ∑ ℓ, ∑ m, d ℓ * d m * ((if ℓ = m then p ℓ else 0) - p ℓ * p m -
      ip (centered p v ℓ) (centered p v m) / hm) := by
  have hq := quad_le p hp hp1 v P horth hnorm d
  have hvar : 0 ≤ ∑ ℓ, p ℓ * d ℓ ^ 2 - (∑ ℓ, p ℓ * d ℓ) ^ 2 := by
    rw [variance_eq p d hp1]
    exact Finset.sum_nonneg (fun ℓ _ => mul_nonneg (hp ℓ) (sq_nonneg _))
  have hC : ∑ ℓ, ∑ m, d ℓ * d m * ((if ℓ = m then p ℓ else 0) - p ℓ * p m) =
      ∑ ℓ, p ℓ * d ℓ ^ 2 - (∑ ℓ, p ℓ * d ℓ) ^ 2 := by
    have : ∀ ℓ, ∑ m, d ℓ * d m * ((if ℓ = m then p ℓ else 0) - p ℓ * p m) =
        p ℓ * d ℓ ^ 2 - (p ℓ * d ℓ) * ∑ m, p m * d m := by
      intro ℓ
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl (fun m _ => by ring)
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  have hP0 : 0 ≤ P ^ 2 := sq_nonneg P
  rcases (hP0.trans hP).lt_or_eq with hpos | hzero
  · have e : ∀ ℓ m, d ℓ * d m * ((if ℓ = m then p ℓ else 0) - p ℓ * p m -
        ip (centered p v ℓ) (centered p v m) / hm) =
        d ℓ * d m * ((if ℓ = m then p ℓ else 0) - p ℓ * p m) -
          (d ℓ * d m * ip (centered p v ℓ) (centered p v m)) / hm := by
      intro ℓ m; ring
    simp_rw [e, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [hC, sub_nonneg, div_le_iff₀ hpos]
    calc _ ≤ P ^ 2 * (∑ ℓ, p ℓ * d ℓ ^ 2 - (∑ ℓ, p ℓ * d ℓ) ^ 2) := hq
      _ ≤ hm * (∑ ℓ, p ℓ * d ℓ ^ 2 - (∑ ℓ, p ℓ * d ℓ) ^ 2) :=
          mul_le_mul_of_nonneg_right hP hvar
      _ = _ := by ring
  · subst hzero
    simp only [div_zero, sub_zero]
    rw [hC]; exact hvar

/-- Vectors with Gram matrix `C - H/(h-1)` sum to zero. -/
theorem zsum_zero {ζ : Type*} [Fintype ζ] (p : L → ℝ) (hp1 : ∑ ℓ, p ℓ = 1) (v : L → κ → ℝ)
    (hm : ℝ) (z : L → ζ → ℝ)
    (hz : ∀ ℓ m, ip (z ℓ) (z m) = (if ℓ = m then p ℓ else 0) - p ℓ * p m -
      ip (centered p v ℓ) (centered p v m) / hm) :
    ∑ ℓ, z ℓ = 0 := by
  apply nsq_eq_zero
  have h1 := gram_quad z (fun _ => 1)
  simp only [one_smul, one_mul] at h1
  rw [← h1]
  simp_rw [hz]
  have hH : ∑ ℓ, ∑ m, ip (centered p v ℓ) (centered p v m) = 0 := by
    have := gram_quad (centered p v) (fun _ => 1)
    simp only [one_smul, one_mul] at this
    rw [this, centered_sum p hp1]; simp [nsq]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_div,
    hH, zero_div, sub_zero, ← Finset.mul_sum, hp1, ← Finset.sum_mul]
  ring

end Quadratic

section Family

variable {h : ℕ} {κ : Type} [Fintype κ] {ζ : Type} [Fintype ζ] {L : Type} [Fintype L]
  [DecidableEq L]

/-- The protocol space of Theorem 3: root direction, tensor space, completion space. -/
abbrev Sq (h : ℕ) (κ ζ : Type) := Unit ⊕ ((Fin h × κ) ⊕ ζ)

/-- The vector `s e + T + Z`. -/
def mkc (s : ℝ) (T : Fin h → κ → ℝ) (Z : ζ → ℝ) : Sq h κ ζ → ℝ :=
  Sum.elim (fun _ => s) (Sum.elim (fun q => T q.1 q.2) Z)

lemma ip_mkc (s r : ℝ) (T R : Fin h → κ → ℝ) (Z Z' : ζ → ℝ) :
    ip (mkc s T Z) (mkc r R Z') = s * r + ∑ i, ∑ k, T i k * R i k + ip Z Z' := by
  simp only [ip, mkc, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]
  ring

/-- Alice's vectors `(e + √(h-1) ρ_j ⊗ u)/h`. -/
noncomputable def aliceF (h : ℕ) (u : κ → ℝ) (j : Fin h) : Sq h κ ζ → ℝ :=
  mkc (1 / h) (fun i k => Real.sqrt (h - 1) / h * simplex h j i * u k) 0

/-- Bob's family `p_ℓ e + ρ_j ⊗ v'_ℓ/√(h-1) + z_ℓ`. -/
noncomputable def bobF (h : ℕ) (p : L → ℝ) (w : L → κ → ℝ) (z : L → ζ → ℝ) (j : Fin h)
    (ℓ : L) : Sq h κ ζ → ℝ :=
  mkc (p ℓ) (fun i k => 1 / Real.sqrt (h - 1) * simplex h j i * w ℓ k) (z ℓ)

theorem alice_family_orth (hh : 2 ≤ h) (u : κ → ℝ) (hu : nsq u = 1) {j l : Fin h}
    (hjl : j ≠ l) : ip (aliceF (ζ := ζ) h u j) (aliceF h u l) = 0 := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  rw [aliceF, aliceF, ip_mkc, sum_tensor, simplex_ne hh hjl, ip_self, hu]
  have hs : Real.sqrt ((h:ℝ) - 1) ^ 2 = h - 1 := Real.sq_sqrt (by linarith)
  have : (h:ℝ) - 1 ≠ 0 := by linarith
  have : (h:ℝ) ≠ 0 := by linarith
  rw [show Real.sqrt ((h:ℝ) - 1) / h * (Real.sqrt (h - 1) / h) =
    Real.sqrt ((h:ℝ) - 1) ^ 2 / h ^ 2 by ring, hs]
  simp [ip]
  field_simp; ring

theorem alice_family_sum (hh : 2 ≤ h) (u : κ → ℝ) :
    ∑ j, aliceF (ζ := ζ) h u j = mkc 1 (fun _ _ => 0) 0 := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  funext q
  rw [Finset.sum_apply]
  rcases q with _ | ⟨i, k⟩ | c
  · simp only [aliceF, mkc, Sum.elim_inl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have : (h:ℝ) ≠ 0 := by linarith
    field_simp
  · simp only [aliceF, mkc, Sum.elim_inr, Sum.elim_inl]
    rw [show ∑ j : Fin h, Real.sqrt (h - 1) / h * simplex h j i * u k =
        Real.sqrt (h - 1) / h * u k * ∑ j, simplex h j i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring),
      simplex_sum hh, mul_zero]
  · simp [aliceF, mkc]

/-- **Bob's family is one orthogonal decomposition**: its Gram matrix is `diag(p)`. -/
theorem bob_family_gram (hh : 2 ≤ h) (p : L → ℝ) (w : L → κ → ℝ) (z : L → ζ → ℝ)
    (hz : ∀ ℓ m, ip (z ℓ) (z m) = (if ℓ = m then p ℓ else 0) - p ℓ * p m -
      ip (w ℓ) (w m) / (h - 1)) (j : Fin h) (ℓ m : L) :
    ip (bobF h p w z j ℓ) (bobF h p w z j m) = if ℓ = m then p ℓ else 0 := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  rw [bobF, bobF, ip_mkc, sum_tensor, simplex_self hh, hz]
  have hs : Real.sqrt ((h:ℝ) - 1) ^ 2 = h - 1 := Real.sq_sqrt (by linarith)
  have hs0 : Real.sqrt ((h:ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [show 1 / Real.sqrt ((h:ℝ) - 1) * (1 / Real.sqrt (h - 1)) * 1 =
    1 / Real.sqrt ((h:ℝ) - 1) ^ 2 by field_simp, hs]
  ring

/-- Bob's family sums to the root vector. -/
theorem bob_family_sum (p : L → ℝ) (hp1 : ∑ ℓ, p ℓ = 1) (w : L → κ → ℝ) (hw : ∑ ℓ, w ℓ = 0)
    (z : L → ζ → ℝ) (hzs : ∑ ℓ, z ℓ = 0) (j : Fin h) :
    ∑ ℓ, bobF h p w z j ℓ = mkc 1 (fun _ _ => 0) 0 := by
  funext q
  rw [Finset.sum_apply]
  rcases q with _ | ⟨i, k⟩ | c
  · simp [bobF, mkc, hp1]
  · simp only [bobF, mkc, Sum.elim_inr, Sum.elim_inl]
    have := congrFun hw k
    simp only [Finset.sum_apply, Pi.zero_apply] at this
    rw [← Finset.mul_sum, this, mul_zero]
  · have := congrFun hzs c
    simp only [Finset.sum_apply, Pi.zero_apply] at this
    simp [bobF, mkc, this]

/-- **The leaf entry of Theorem 3**: `⟨a_j(x), b_{j,ℓ}(y)⟩ = (p_ℓ + ⟨u_x, v'_ℓ(y)⟩)/h`; with
`⟨u_x, v_ℓ(y)⟩ = B_ℓ(x,y)` and `∑_ℓ B_ℓ = 1` this is `B_ℓ(x,y)/h`. -/
theorem family_leaf (hh : 2 ≤ h) (p : L → ℝ) (w : L → κ → ℝ) (z : L → ζ → ℝ) (u : κ → ℝ)
    (j : Fin h) (ℓ : L) :
    ip (aliceF (ζ := ζ) h u j) (bobF h p w z j ℓ) = (p ℓ + ip u (w ℓ)) / h := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  rw [aliceF, bobF, ip_mkc, sum_tensor, simplex_self hh]
  have hs0 : Real.sqrt ((h:ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have : (h:ℝ) ≠ 0 := by linarith
  simp only [ip, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  field_simp

theorem family_leaf_value (hh : 2 ≤ h) (p : L → ℝ) (hp1 : ∑ ℓ, p ℓ = 1) (v : L → κ → ℝ)
    (z : L → ζ → ℝ) (u : κ → ℝ) (B : L → ℝ) (hB : ∀ ℓ, ip u (v ℓ) = B ℓ)
    (hB1 : ∑ ℓ, B ℓ = 1) (j : Fin h) (ℓ : L) :
    ip (aliceF (ζ := ζ) h u j) (bobF h p (centered p v) z j ℓ) = B ℓ / h := by
  rw [family_leaf hh]
  have : ip u (centered p v ℓ) = B ℓ - p ℓ := by
    rw [centered]
    rw [ip_comm, ip_sub_left, ip_smul_left, ip_sum_left]
    simp_rw [ip_comm _ u, hB, hB1, mul_one]
  rw [this]; ring

end Family

end Gamma2Protocols
