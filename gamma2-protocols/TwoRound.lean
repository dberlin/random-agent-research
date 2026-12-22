import Tree

/-!
# The simplex and the two-round protocol of Theorem 2

* `simplex h j` is the vector `ρ_j = √(h/(h-1)) (e_j - 𝟙/h)` in `ℝ^h`. `simplex_ip`, `simplex_sum`,
  `simplex_self`, `simplex_ne`: the vectors sum to zero, have norm one and pairwise inner products
  `-1/(h-1)`.
* The protocol space is `Sp h κ = Unit ⊕ Unit ⊕ (Fin h × κ)`: a coordinate for the root vector `e`,
  one for the auxiliary unit vector `e'`, and the tensor space `ℝ^h ⊗ ℝ^κ`. `mk s s' T` is the vector
  `s e + s' e' + T`, and `ip_mk` computes inner products.
* `aliceVec h u j = (e + √(h-1) ρ_j ⊗ u)/h` (Alice's `h`-way message) and
  `bobVec h λ v j σ = (e + σ (λ ρ_j ⊗ v + √(1-λ²) e'))/2`, `σ = ±1` (Bob's bit).
  `alice_sum`, `alice_orth`, `bob_sum`, `bob_orth`: the splits are orthogonal decompositions of `e`.
* `leaf_entry`: `⟨aliceVec, bobVec⟩ = (1 + σ √(h-1) λ ⟨u,v⟩)/(2h)`; `leaf_entry_sign`: with
  `λ = g/√(h-1)` and `⟨u,v⟩ = S/g` the entry is `1/h` if `σ = S` and `0` if `σ = -S`.
* `Fact.balance`, `unit_vectors`: a factorization of `S` with constant bounds `α, β` gives unit
  vectors `u_x, v_y` with `⟨u_x, v_y⟩ = S(x,y)/√(αβ)` (padding in two new directions).
-/

namespace Gamma2Protocols

open Finset

/-! ### The simplex -/

/-- The simplex vector `ρ_j = √(h/(h-1)) (e_j - 𝟙/h)`. -/
noncomputable def simplex (h : ℕ) (j i : Fin h) : ℝ :=
  Real.sqrt (h / (h - 1)) * ((if i = j then 1 else 0) - 1 / h)

section Simplex

variable {h : ℕ}

lemma sqrt_ratio_sq (hh : 2 ≤ h) : Real.sqrt ((h:ℝ) / (h - 1)) ^ 2 = h / (h - 1) := by
  have : (2:ℝ) ≤ h := by exact_mod_cast hh
  rw [Real.sq_sqrt]; apply div_nonneg <;> linarith

theorem simplex_ip (hh : 2 ≤ h) (j l : Fin h) :
    ∑ i, simplex h j i * simplex h l i = h / (h - 1) * ((if j = l then 1 else 0) - 1 / h) := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hne : (h:ℝ) ≠ 0 := by linarith
  have e1 : ∀ i : Fin h, simplex h j i * simplex h l i = h / (h - 1) *
      ((if i = j then (if i = l then 1 else 0) else 0) - (if i = j then 1 else 0) / h -
        (if i = l then 1 else 0) / h + 1 / h ^ 2) := by
    intro i
    simp only [simplex]
    rw [show ∀ A B C : ℝ, A * B * (A * C) = A ^ 2 * (B * C) from fun A B C => by ring,
      sqrt_ratio_sq hh]
    congr 1
    by_cases hj : i = j <;> by_cases hl : i = l <;> simp [hj, hl] <;> field_simp <;> ring
  simp_rw [e1]
  rw [← Finset.mul_sum]
  congr 1
  have hA : ∑ i : Fin h, (if i = j then (if i = l then (1:ℝ) else 0) else 0) =
      if j = l then 1 else 0 := by simp [Finset.sum_ite_eq']
  have hB : ∀ m : Fin h, ∑ i : Fin h, (if i = m then (1:ℝ) else 0) / h = 1 / h := by
    intro m; rw [← Finset.sum_div]; simp
  have hC : ∑ _i : Fin h, (1:ℝ) / h ^ 2 = 1 / h := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hA, hB, hB, hC]
  ring

theorem simplex_self (hh : 2 ≤ h) (j : Fin h) : ∑ i, simplex h j i * simplex h j i = 1 := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  rw [simplex_ip hh, if_pos rfl]
  have : (h:ℝ) - 1 ≠ 0 := by linarith
  field_simp

theorem simplex_ne (hh : 2 ≤ h) {j l : Fin h} (hjl : j ≠ l) :
    ∑ i, simplex h j i * simplex h l i = -1 / (h - 1) := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  rw [simplex_ip hh, if_neg hjl]
  have : (h:ℝ) - 1 ≠ 0 := by linarith
  have : (h:ℝ) ≠ 0 := by linarith
  field_simp
  ring

theorem simplex_sum (hh : 2 ≤ h) (i : Fin h) : ∑ j, simplex h j i = 0 := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  simp only [simplex, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (h:ℝ) ≠ 0 := by linarith
  field_simp; ring

end Simplex

/-! ### Tensor coordinates -/

lemma sum_tensor {h : ℕ} {κ : Type} [Fintype κ] (A B : ℝ) (ρ ρ' : Fin h → ℝ) (u v : κ → ℝ) :
    ∑ i, ∑ k, (A * ρ i * u k) * (B * ρ' i * v k) =
      A * B * (∑ i, ρ i * ρ' i) * ip u v := by
  rw [ip, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- The protocol space: root direction, auxiliary direction, tensor space. -/
abbrev Sp (h : ℕ) (κ : Type) := Unit ⊕ Unit ⊕ (Fin h × κ)

/-- The vector `s e + s' e' + T`. -/
def mk {h : ℕ} {κ : Type} (s s' : ℝ) (T : Fin h → κ → ℝ) : Sp h κ → ℝ :=
  Sum.elim (fun _ => s) (Sum.elim (fun _ => s') (fun p => T p.1 p.2))

section Protocol

variable {h : ℕ} {κ : Type} [Fintype κ]

lemma ip_mk (s s' r r' : ℝ) (T R : Fin h → κ → ℝ) :
    ip (mk s s' T) (mk r r' R) = s * r + s' * r' + ∑ i, ∑ k, T i k * R i k := by
  simp only [ip, mk, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]
  ring

/-- The root vector `e`. -/
def eVec : Sp h κ → ℝ := mk 1 0 (fun _ _ => 0)

/-- Alice's vectors `(e + √(h-1) ρ_j ⊗ u)/h`. -/
noncomputable def aliceVec (h : ℕ) (u : κ → ℝ) (j : Fin h) : Sp h κ → ℝ :=
  mk (1 / h) 0 (fun i k => Real.sqrt (h - 1) / h * simplex h j i * u k)

/-- Bob's vectors `(e + σ (λ ρ_j ⊗ v + √(1-λ²) e'))/2`. -/
noncomputable def bobVec (h : ℕ) (lam : ℝ) (v : κ → ℝ) (j : Fin h) (σ : ℝ) : Sp h κ → ℝ :=
  mk (1 / 2) (σ / 2 * Real.sqrt (1 - lam ^ 2)) (fun i k => σ / 2 * lam * simplex h j i * v k)

/-- Alice's vectors sum to the root vector. -/
theorem alice_sum (hh : 2 ≤ h) (u : κ → ℝ) : ∑ j, aliceVec h u j = eVec := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  funext p
  rw [Finset.sum_apply]
  rcases p with _ | _ | ⟨i, k⟩
  · simp only [aliceVec, eVec, mk, Sum.elim_inl, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : (h:ℝ) ≠ 0 := by linarith
    field_simp
  · simp [aliceVec, eVec, mk]
  · simp only [aliceVec, eVec, mk, Sum.elim_inr]
    rw [show ∑ j : Fin h, Real.sqrt (h - 1) / h * simplex h j i * u k =
        Real.sqrt (h - 1) / h * u k * ∑ j, simplex h j i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring),
      simplex_sum hh, mul_zero]

/-- Alice's vectors are pairwise orthogonal (for a unit `u`). -/
theorem alice_orth (hh : 2 ≤ h) (u : κ → ℝ) (hu : nsq u = 1) {j l : Fin h} (hjl : j ≠ l) :
    ip (aliceVec h u j) (aliceVec h u l) = 0 := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  rw [aliceVec, aliceVec, ip_mk, sum_tensor, simplex_ne hh hjl, ip_self, hu]
  have hs : Real.sqrt ((h:ℝ) - 1) ^ 2 = h - 1 := Real.sq_sqrt (by linarith)
  have : (h:ℝ) - 1 ≠ 0 := by linarith
  have : (h:ℝ) ≠ 0 := by linarith
  rw [show Real.sqrt ((h:ℝ) - 1) / h * (Real.sqrt (h - 1) / h) =
    Real.sqrt ((h:ℝ) - 1) ^ 2 / h ^ 2 by ring, hs]
  field_simp; ring

/-- Bob's two vectors sum to the root vector. -/
theorem bob_sum (lam : ℝ) (v : κ → ℝ) (j : Fin h) :
    bobVec h lam v j 1 + bobVec h lam v j (-1) = eVec := by
  funext p
  rcases p with _ | _ | ⟨i, k⟩ <;> simp [bobVec, eVec, mk] <;> ring

/-- Bob's two vectors are orthogonal (for a unit `v` and `0 ≤ λ ≤ 1`). -/
theorem bob_orth (hh : 2 ≤ h) (lam : ℝ) (hlam : lam ^ 2 ≤ 1) (v : κ → ℝ) (hv : nsq v = 1)
    (j : Fin h) : ip (bobVec h lam v j 1) (bobVec h lam v j (-1)) = 0 := by
  rw [bobVec, bobVec, ip_mk, sum_tensor, simplex_self hh, ip_self, hv]
  have hs : Real.sqrt (1 - lam ^ 2) ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by linarith)
  nlinarith [hs]

/-- **The leaf entry** of the two-round protocol. -/
theorem leaf_entry (hh : 2 ≤ h) (lam σ : ℝ) (u v : κ → ℝ) (j : Fin h) :
    ip (aliceVec h u j) (bobVec h lam v j σ) =
      (1 + σ * (Real.sqrt (h - 1) * lam) * ip u v) / (2 * h) := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  rw [aliceVec, bobVec, ip_mk, sum_tensor, simplex_self hh]
  have : (h:ℝ) ≠ 0 := by linarith
  field_simp; ring

/-- **The leaf entry with the choices of Theorem 2**: `λ = g/√(h-1)` and `⟨u, v⟩ = S/g` give
`(1 + σ S)/(2h)`; for signs this is `1/h` if `σ = S` and `0` otherwise. -/
theorem leaf_entry_sign (hh : 2 ≤ h) (g S σ : ℝ) (hg : 0 < g) (u v : κ → ℝ)
    (huv : ip u v = S / g) (j : Fin h) :
    ip (aliceVec h u j) (bobVec h (g / Real.sqrt (h - 1)) v j σ) = (1 + σ * S) / (2 * h) := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hs : 0 < Real.sqrt ((h:ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  rw [leaf_entry hh, huv]
  congr 1
  field_simp

theorem leaf_entry_pm (hh : 2 ≤ h) (g S σ : ℝ) (hg : 0 < g) (hS : S = 1 ∨ S = -1)
    (hσ : σ = 1 ∨ σ = -1) (u v : κ → ℝ) (huv : ip u v = S / g) (j : Fin h) :
    ip (aliceVec h u j) (bobVec h (g / Real.sqrt (h - 1)) v j σ) =
      if σ = S then 1 / (h:ℝ) else 0 := by
  rw [leaf_entry_sign hh g S σ hg u v huv]
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  have : (h:ℝ) ≠ 0 := by linarith
  rcases hS with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num <;> field_simp <;> ring

/-- The auxiliary parameter is at most one exactly when `g² ≤ h - 1`. -/
lemma lam_sq_le (hh : 2 ≤ h) (g : ℝ) (hg : g ^ 2 ≤ h - 1) :
    (g / Real.sqrt (h - 1)) ^ 2 ≤ 1 := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  rw [div_pow, Real.sq_sqrt (by linarith), div_le_one (by linarith)]; exact hg

end Protocol

/-! ### Unit vectors from a factorization -/

section Units

variable {X Y : Type*}

/-- Balancing: constant bounds `α, β > 0` can be replaced by `√(αβ)` on both sides. -/
lemma Fact.balance {T : X → Y → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : Fact T (fun _ => α) (fun _ => β)) :
    Fact T (fun _ => Real.sqrt (α * β)) (fun _ => Real.sqrt (α * β)) := by
  set a := Real.sqrt α with ha_def
  set b := Real.sqrt β with hb_def
  have ha0 : 0 < a := Real.sqrt_pos.mpr hα
  have hb0 : 0 < b := Real.sqrt_pos.mpr hβ
  have ha : a ^ 2 = α := Real.sq_sqrt hα.le
  have hb : b ^ 2 = β := Real.sq_sqrt hβ.le
  have hab : Real.sqrt (α * β) = a * b := by
    rw [← ha, ← hb, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hθ : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb0 ha0)
  have h2 := h.rescale hθ
  rw [Real.sq_sqrt (div_pos hb0 ha0).le] at h2
  refine h2.mono (fun _ => le_of_eq ?_) (fun _ => le_of_eq ?_)
  · rw [hab, ← ha]; field_simp
  · rw [hab, ← hb]; field_simp

/-- Padding in two new orthogonal directions. -/
noncomputable def padL {ι : Type} [Fintype ι] (U : ι → ℝ) : ι ⊕ Fin 2 → ℝ :=
  Sum.elim U (fun i => if i = 0 then Real.sqrt (1 - nsq U) else 0)

noncomputable def padR {ι : Type} [Fintype ι] (V : ι → ℝ) : ι ⊕ Fin 2 → ℝ :=
  Sum.elim V (fun i => if i = 1 then Real.sqrt (1 - nsq V) else 0)

lemma nsq_padL {ι : Type} [Fintype ι] (U : ι → ℝ) (hU : nsq U ≤ 1) : nsq (padL U) = 1 := by
  simp only [nsq, padL, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two]
  simp only [nsq] at hU
  simp [Real.sq_sqrt (show 0 ≤ 1 - ∑ k, U k ^ 2 by linarith)]

lemma nsq_padR {ι : Type} [Fintype ι] (V : ι → ℝ) (hV : nsq V ≤ 1) : nsq (padR V) = 1 := by
  simp only [nsq, padR, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two]
  simp only [nsq] at hV
  simp [Real.sq_sqrt (show 0 ≤ 1 - ∑ k, V k ^ 2 by linarith)]

lemma ip_pad {ι : Type} [Fintype ι] (U V : ι → ℝ) : ip (padL U) (padR V) = ip U V := by
  simp [ip, padL, padR, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- **Unit vectors from a factorization.** If `S` factors with constant bounds `α, β > 0`, then
with `g = √(αβ)` there are unit vectors `u_x, v_y` with `⟨u_x, v_y⟩ = S(x,y)/g`. -/
theorem unit_vectors {S : X → Y → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : Fact S (fun _ => α) (fun _ => β)) :
    ∃ (ι : Type) (_ : Fintype ι) (u : X → ι → ℝ) (v : Y → ι → ℝ),
      (∀ x, nsq (u x) = 1) ∧ (∀ y, nsq (v y) = 1) ∧
        ∀ x y, ip (u x) (v y) = S x y / Real.sqrt (α * β) := by
  obtain ⟨ι, hι, U, V, hT, hU, hV⟩ := h.balance hα hβ
  set g := Real.sqrt (α * β) with hg
  have gpos : 0 < g := Real.sqrt_pos.mpr (mul_pos hα hβ)
  have sg : 0 < Real.sqrt g := Real.sqrt_pos.mpr gpos
  let U' : X → ι → ℝ := fun x i => U x i / Real.sqrt g
  let V' : Y → ι → ℝ := fun y i => V y i / Real.sqrt g
  have hn : ∀ (W : ι → ℝ), ∑ i, W i ^ 2 ≤ g → nsq (fun i => W i / Real.sqrt g) ≤ 1 := by
    intro W hW
    simp only [nsq, div_pow, Real.sq_sqrt gpos.le, ← Finset.sum_div]
    rw [div_le_one gpos]; exact hW
  refine ⟨ι ⊕ Fin 2, inferInstance, fun x => padL (U' x), fun y => padR (V' y),
    fun x => nsq_padL _ (hn _ (hU x)), fun y => nsq_padR _ (hn _ (hV y)), fun x y => ?_⟩
  rw [ip_pad, hT]
  simp only [ip, U', V', Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  field_simp
  rw [Real.sq_sqrt gpos.le]
  ring

end Units

end Gamma2Protocols
