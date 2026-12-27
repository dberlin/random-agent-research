module

public import Thm7_ShortCube

/-! # The common estimate before the polynomial parameter choice -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7

open Finset
open scoped BigOperators Classical

noncomputable section

variable {b B d : ℕ}

theorem cap_of_dim (F : Finset (Fin B × Fin b)) (X : Addr b B) {i : Fin B} {u : ℕ}
    (h : u ≤ (univ.filter fun j => (i,j) ∈ F).card) (a : Word b) :
    rowLaw F X i a ≤ ((2 : ℝ)^u)⁻¹ := by
  unfold rowLaw
  split
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  · positivity

/-- Average a consistent restriction with a variable good-cube estimate. -/
theorem average_sketch {G : Type*} [AddCommGroup G] (u : Addr b B → G)
    (v : (Word b → Bool) → G) (w : G) (C : Circuit b B d)
    (f : Addr b B → Finset (Fin B × Fin b)) (h : FreeConsistent f) :
    term u v C w ≤ 𝔼 X, sketchCubeCorr u v w C (f X) X := by
  have key (Y : Word b → Bool) :
      (𝔼 X : Addr b B, sk u v w C Y X) =
        𝔼 X : Addr b B, 𝔼 X' ∈ cubeOf (f X) X, sk u v w C Y X' :=
    expect_classes (fun X => cubeOf (f X) X) (fun X => self_mem_cubeOf _ X) (cubeOf_class h) _
  rw [term_eq, expect_comm]
  simp only [key]
  rw [expect_comm]
  exact (abs_expect_le _ _).trans (expect_le_expect fun X _ => abs_expect_le _ _)

set_option maxHeartbeats 800000 in
theorem short_core {G : Type*} [AddCommGroup G] (u' : Addr b B → G) (v' : (Word b → Bool) → G)
    (w : G) (C : Circuit b B d) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q) {n : ℕ}
    (hs : Short C n) (p : SelPar) (u v t nd : ℕ) (hok : ShortOK p n u) (huv : u ≤ v)
    (hdef : (nd : ℝ) + t / ((v + 1 - u : ℕ) : ℝ) ≤ (B : ℝ) / 2)
    (hB : 0 < B) {R θ D H : ℝ} (hR : 0 < R) (hlog : 2 ≤ Real.log R) (ht : 4 ≤ θ) (hD0 : 0 ≤ D)
    (hD : 8 * D ≤ θ * B) (hscale : 4 * θ * R^4 * B ≤ 2^b)
    (hcap : ((2 : ℝ)^p.u₀)⁻¹ ≤ R * (B / (2 : ℝ)^b)) (hR1 : 1 ≤ R)
    (hH : 3 * (p.d₀ * ((n : ℝ)+1) * B + 2 * ((heavy C p.T).card / (p.Q+1 : ℕ))) ≤ H)
    (hbud : (p.d₀ : ℝ) * p.u₀ * B * Real.log 2 +
      (1 + 2 * ((n : ℝ)+1) * p.T) * (p.d₀ * p.u₀ * (B : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ) +
      H * Real.log 2 + C.outputCost + Real.log (q + 2) + p.u₀ * (B : ℝ) * Real.log 2 ≤ D) :
    term u' v' C w ≤
      Real.exp ((C.outWires 0 : ℝ) / p.d₀) * ((3 + Real.exp (-1)) / 4)^t +
      2^B * (Real.exp v * ((1 + Real.exp (-1)) / 2)^b)^nd +
      Real.exp (H * Real.log 2 + (2 - Real.log R) * (B/4) + 2 * B) := by
  let bad := fun φ X => t ≤ (marks (wireKills C) (price7 C p.d₀) φ X).card
  let few := fun φ : Addr b B => nd ≤ (Good5.lowRows v φ).card
  let E := Real.exp (H * Real.log 2 + (2 - Real.log R) * (B/4))
  have hE : 0 < E := Real.exp_pos _
  have hp (φ : Addr b B) : term u' v' C w ≤
      (𝔼 X, if bad φ X then (1 : ℝ) else 0) + (if few φ then 1 else 0) +
        E * (Real.exp B * Real.exp B) := by
    obtain ⟨f, hf, hdep⟩ := choose_short C p n u v hs hok φ
    have hsub (X) : f X ⊆ flagBits φ := (hf X).flag
    have hcons : FreeConsistent f := fun X Y h => hdep X Y fun i j hij =>
      h i j (fun he => hij (hsub X he))
    have hcap' (X) (i) (hi : i ∈ freeRows (f X)) (a) :
        rowLaw (flagBits φ) X i a ≤ R * (B / (2 : ℝ)^b) := by
      refine (cap_of_dim _ X ?_ a).trans hcap
      rw [← (hf X).dim i hi]
      exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, hsub X (mem_filter.mp hj).2⟩
    have hp := penalty_average _ _ hsub hdep hB hR hcap'
    refine (average_sketch u' v' w C f hcons).trans ?_
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hE.le))
    rw [mul_expect, ← expect_const (univ_nonempty (α := Addr b B)) (if few φ then (1 : ℝ) else 0),
      ← expect_add_distrib, ← expect_add_distrib]
    refine expect_le_expect fun X _ => ?_
    by_cases hm : bad φ X ∨ few φ
    · have h1 := sketchCubeCorr_le_one u' v' w C (f X) X
      have h2 := mul_pos hE (penalty_pos (flagBits φ) (f X) X hR.le)
      split_ifs <;> first | linarith only [h1, h2] | tauto
    · rw [not_or] at hm
      simp only [hm.1, hm.2, ↓reduceIte, add_zero, zero_add]
      have hrows := kept_many C p u v φ X huv hdef (not_le.mp hm.1) (not_le.mp hm.2)
      refine short_cube u' v' w hC q hq hs (hf X) hok.hd
        (by linarith only [hrows, (hf X).rows]) hR hlog ht hD0 hD hscale ?_ hH hbud
      intro i hi a
      refine ((cap_of_dim _ X ((hf X).dim i hi).ge a).trans hcap).trans ?_
      have h0 : 0 ≤ R * ((B : ℝ) / 2^b) := by positivity
      exact le_trans (by linarith only [h0] : R * ((B : ℝ) / 2^b) ≤ 2 * (R * (B / (2 : ℝ)^b)))
        (le_mul_of_one_le_left (by positivity) hR1)
  refine (le_expect univ_nonempty (fun φ _ => hp φ)).trans ?_
  rw [expect_add_distrib, expect_add_distrib, expect_const univ_nonempty]
  have hm : (𝔼 φ, 𝔼 X, if bad φ X then (1 : ℝ) else 0) ≤
      Real.exp ((C.outWires 0 : ℝ) / p.d₀) * ((3 + Real.exp (-1)) / 4)^t := by
    have h := marks_tail (wireKills C) (price7 C p.d₀) (price7_nonneg _ _) t
    rw [sum_price7] at h
    have he : (𝔼 φ, 𝔼 X, if bad φ X then (1 : ℝ) else 0) =
        𝔼 z : Addr b B × Addr b B, if bad z.1 z.2 then (1 : ℝ) else 0 := by
      rw [← univ_product_univ, expect_product]
    rw [he, Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_prod, Nat.cast_mul, ← sq]
    exact h
  have hf : (𝔼 φ, if few φ then (1 : ℝ) else 0) ≤
      2^B * (Real.exp v * ((1 + Real.exp (-1)) / 2)^b)^nd := by
    rw [Fintype.expect_eq_sum_div_card, sum_boole]
    exact flag_tail (b := b) (B := B) v nd
  refine add_le_add (add_le_add hm hf) (le_of_eq ?_)
  rw [Real.exp_add, two_mul, Real.exp_add (B : ℝ)]

end

end SelectiveLookup.Thm7
