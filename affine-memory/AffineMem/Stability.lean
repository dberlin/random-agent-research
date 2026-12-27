module

public import AffineMem.EntRV

/-! # A quantitative converse to the equality constraint (9)

Let `Z_0,…,Z_r` be random elements of a finite binary space with sum zero, `r ≥ 2`, and let a label
with `2^n` values be nearly uniform and nearly determine them.  If the entropies nearly satisfy
`∑ H(Z_i) = (r+1)/r · H(Z)`, then all `Z_i` are nearly uniform on cosets of one common subspace `H`,
and comparing sizes gives `|H|^r = 2^n`, so `r ∣ n`.  The tolerance is explicit: `1 / (2^22 r^5)`.

The proof replaces the graph counting of Section 5 by an `L¹` argument.  Near independence shows
that translating the law of `Z_i` by the difference of two typical values of `Z_j` changes it
little; the shifts changing every `Z_i` by at most `1/2` in `L¹` then change it by much less, so
they form a subgroup. -/

@[expose] public section

namespace AffineMemory

open Finset Module

/-! ## Translations -/

section Shift

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `L¹` change of a law under translation by `g`. -/
def shiftD (P : G → ℝ) (g : G) : ℝ := ∑ x, |P (x + g) - P x|

theorem shiftD_nonneg (P : G → ℝ) (g : G) : 0 ≤ shiftD P g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem shiftD_zero (P : G → ℝ) : shiftD P 0 = 0 := by simp [shiftD]

theorem shiftD_add_le (P : G → ℝ) (g g' : G) : shiftD P (g + g') ≤ shiftD P g + shiftD P g' := by
  have h : shiftD P g' = ∑ x, |P (x + g + g') - P (x + g)| :=
    (Equiv.sum_comp (Equiv.addRight g) (fun x => |P (x + g') - P x|)).symm
  rw [h]
  unfold shiftD
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← add_assoc, add_comm |P (x + g) - P x|]
  exact abs_sub_le _ _ _

end Shift

/-! ## Three nearly independent variables -/

section Triple

variable {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
theorem kl_triple {R : Ω → ℝ} (hR : IsLaw R) (X Y S : Ω → G) :
    finiteKL (pushLaw (fun ω => (X ω, Y ω, S ω)) R)
      (fun p => pushLaw X R p.1 * pushLaw Y R p.2.1 * pushLaw S R p.2.2) =
      Hr R X + Hr R Y + Hr R S - Hr R (fun ω => (X ω, Y ω, S ω)) := by
  classical
  have hR' := pushLaw_isLaw (fun ω => (X ω, Y ω, S ω)) hR
  let f : Fin 3 → G × G × G → G := ![fun p => p.1, fun p => p.2.1, fun p => p.2.2]
  let P : Fin 3 → G → ℝ := ![pushLaw X R, pushLaw Y R, pushLaw S R]
  have hm : ∀ b, pushLaw (f b) (pushLaw (fun ω => (X ω, Y ω, S ω)) R) = P b := by
    intro b
    fin_cases b <;> exact ent_pushLaw_comp _ _ _
  have h := finiteKL_pushProduct (univ : Finset (Fin 3)) f hR'.nonneg P
    (fun b z => by rw [← hm b]; exact pushLaw_nonneg _ hR'.nonneg z)
    (fun p hp => Finset.prod_pos fun b _ => lt_of_lt_of_le hp (by
      rw [← hm b]; exact le_pushLaw (f b) hR'.nonneg p))
  have e : (fun x => ∏ b ∈ (univ : Finset (Fin 3)), P b (f b x)) =
      fun p : G × G × G => pushLaw X R p.1 * pushLaw Y R p.2.1 * pushLaw S R p.2.2 := by
    funext p
    rw [Fin.prod_univ_three]
    rfl
  rw [e] at h
  have e2 : ∑ b, (finiteKL (pushLaw (f b) (pushLaw (fun ω => (X ω, Y ω, S ω)) R)) (P b) +
      entropyBits (pushLaw (f b) (pushLaw (fun ω => (X ω, Y ω, S ω)) R))) =
      Hr R X + Hr R Y + Hr R S := by
    simp only [hm, finiteKL_self, zero_add]
    rw [Fin.sum_univ_three]
    rfl
  rw [e2] at h
  unfold Hr at h ⊢
  linarith

omit [AddCommGroup G] in
theorem l1_triple {R : Ω → ℝ} (hR : IsLaw R) (X Y S : Ω → G) {η : ℝ}
    (h : Hr R X + Hr R Y + Hr R S - Hr R (fun ω => (X ω, Y ω, S ω)) ≤ η) :
    l1 (pushLaw (fun ω => (X ω, Y ω, S ω)) R)
      (fun p => pushLaw X R p.1 * pushLaw Y R p.2.1 * pushLaw S R p.2.2) ≤ 2 * √η := by
  have hX := pushLaw_isLaw X hR
  have hY := pushLaw_isLaw Y hR
  have hS := pushLaw_isLaw S hR
  refine l1_le_of_kl (pushLaw_isLaw _ hR) ⟨fun p => mul_nonneg (mul_nonneg (hX.nonneg _)
    (hY.nonneg _)) (hS.nonneg _), ?_⟩ ?_ (by rw [kl_triple hR]; exact h)
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hS.sum_one, hY.sum_one, mul_one, hX.sum_one]
  · intro p hp
    obtain ⟨ω, rfl, hω⟩ := ent_pos_of_pushLaw_pos _ hR.nonneg hp
    exact mul_pos (mul_pos (lt_of_lt_of_le hω (le_pushLaw X hR.nonneg ω))
      (lt_of_lt_of_le hω (le_pushLaw Y hR.nonneg ω)))
      (lt_of_lt_of_le hω (le_pushLaw S hR.nonneg ω))

/-- If `(X,Y,S)` and `(Z,Y,S)` are nearly independent triples, `Z = X+Y+S`, then the law of `Z` is
nearly invariant under differences of typical values of `Y`. -/
theorem triple_shift (h2 : ∀ g : G, g + g = 0) {R : Ω → ℝ} (hR : IsLaw R) (X Y S Z : Ω → G)
    (hZ : ∀ ω, R ω ≠ 0 → Z ω = X ω + Y ω + S ω) {η : ℝ}
    (h1 : Hr R X + Hr R Y + Hr R S - Hr R (fun ω => (X ω, Y ω, S ω)) ≤ η)
    (h3 : Hr R Z + Hr R Y + Hr R S - Hr R (fun ω => (Z ω, Y ω, S ω)) ≤ η) :
    ∑ y, ∑ y', pushLaw Y R y * pushLaw Y R y' * shiftD (pushLaw Z R) (y + y') ≤ 8 * √η := by
  classical
  have hY := pushLaw_isLaw Y hR
  have hS := pushLaw_isLaw S hR
  have b1 := l1_triple hR X Y S h1
  have b2 := l1_triple hR Z Y S h3
  let σ : G × G × G → G × G × G := fun p => (p.1 + p.2.1 + p.2.2, p.2.1, p.2.2)
  have hσ : Function.Injective σ := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [σ, Prod.mk.injEq] at h
    obtain ⟨h, rfl, rfl⟩ := h
    simpa using h
  have hσσ : ∀ p, σ (σ p) = p := by
    rintro ⟨a, b, c⟩
    simp only [σ, Prod.mk.injEq, and_true]
    calc a + b + c + b + c = a + (b + b) + (c + c) := by abel
      _ = a := by rw [h2, h2, add_zero, add_zero]
  have e1 : pushLaw (fun ω => (Z ω, Y ω, S ω)) R =
      pushLaw σ (pushLaw (fun ω => (X ω, Y ω, S ω)) R) := by
    rw [ent_pushLaw_comp]
    exact pushLaw_congr fun ω hω => by simp only [σ, hZ ω hω]
  have b3 := (l1_pushLaw_le σ _ _).trans b1
  rw [← e1] at b3
  have b4 := l1_triangle
    (pushLaw σ fun p : G × G × G => pushLaw X R p.1 * pushLaw Y R p.2.1 * pushLaw S R p.2.2)
    (pushLaw (fun ω => (Z ω, Y ω, S ω)) R)
    (fun p => pushLaw Z R p.1 * pushLaw Y R p.2.1 * pushLaw S R p.2.2)
  rw [l1_comm] at b3
  let T : G → G → ℝ := fun s y => ∑ x, |pushLaw X R (x + y + s) - pushLaw Z R x|
  have e2 : l1 (pushLaw σ fun p : G × G × G =>
      pushLaw X R p.1 * pushLaw Y R p.2.1 * pushLaw S R p.2.2)
      (fun p => pushLaw Z R p.1 * pushLaw Y R p.2.1 * pushLaw S R p.2.2) =
      ∑ s, pushLaw S R s * ∑ y, pushLaw Y R y * T s y := by
    unfold l1
    have : ∀ p : G × G × G, |pushLaw σ (fun p : G × G × G =>
        pushLaw X R p.1 * pushLaw Y R p.2.1 * pushLaw S R p.2.2) p -
        pushLaw Z R p.1 * pushLaw Y R p.2.1 * pushLaw S R p.2.2| =
        pushLaw S R p.2.2 * (pushLaw Y R p.2.1 *
          |pushLaw X R (p.1 + p.2.1 + p.2.2) - pushLaw Z R p.1|) := by
      intro p
      have := ent_pushLaw_injective_apply hσ (fun p : G × G × G =>
        pushLaw X R p.1 * pushLaw Y R p.2.1 * pushLaw S R p.2.2) (σ p)
      rw [hσσ] at this
      rw [this]
      simp only [σ]
      rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (hY.nonneg _),
        abs_of_nonneg (hS.nonneg _)]
      ring
    simp only [this]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    simp only [T, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [e2] at b4
  have b5 : ∑ s, pushLaw S R s * ∑ y, pushLaw Y R y * T s y ≤ 4 * √η := by
    refine b4.trans ?_
    linarith
  obtain ⟨s, hs⟩ : ∃ s, ∑ y, pushLaw Y R y * T s y ≤ 4 * √η := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s1, hs1⟩ := exists_pos_of_isLaw hS
    have : ∑ s, pushLaw S R s * (4 * √η) < ∑ s, pushLaw S R s * ∑ y, pushLaw Y R y * T s y :=
      Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hcon s).le (hS.nonneg s))
        ⟨s1, mem_univ _, mul_lt_mul_of_pos_left (hcon s1) hs1⟩
    rw [← Finset.sum_mul, hS.sum_one, one_mul] at this
    linarith
  have key : ∀ y y', shiftD (pushLaw Z R) (y + y') ≤ T s y + T s y' := by
    intro y y'
    have e : T s y' = ∑ x, |pushLaw X R (x + y + s) - pushLaw Z R (x + (y + y'))| := by
      simp only [T]
      rw [← Equiv.sum_comp (Equiv.addRight (y + y'))]
      refine sum_congr rfl fun x _ => ?_
      simp only [Equiv.coe_addRight]
      have : x + (y + y') + y' + s = x + y + s := by
        calc x + (y + y') + y' + s = x + y + s + (y' + y') := by abel
          _ = _ := by rw [h2, add_zero]
      rw [this]
    rw [e]
    simp only [T]
    unfold shiftD
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have := abs_sub_le (pushLaw Z R (x + (y + y'))) (pushLaw X R (x + y + s)) (pushLaw Z R x)
    rw [abs_sub_comm (pushLaw Z R (x + (y + y'))) (pushLaw X R (x + y + s))] at this
    linarith
  calc ∑ y, ∑ y', pushLaw Y R y * pushLaw Y R y' * shiftD (pushLaw Z R) (y + y')
      ≤ ∑ y, ∑ y', pushLaw Y R y * pushLaw Y R y' * (T s y + T s y') :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ =>
          mul_le_mul_of_nonneg_left (key y y') (mul_nonneg (hY.nonneg _) (hY.nonneg _))
    _ = 2 * ∑ y, pushLaw Y R y * T s y := by
        have a1 : ∀ y, ∑ y', pushLaw Y R y * pushLaw Y R y' * (T s y + T s y') =
            pushLaw Y R y * T s y + pushLaw Y R y * ∑ y', pushLaw Y R y' * T s y' := by
          intro y
          have : ∀ y', pushLaw Y R y * pushLaw Y R y' * (T s y + T s y') =
              pushLaw Y R y' * (pushLaw Y R y * T s y) +
                pushLaw Y R y * (pushLaw Y R y' * T s y') := fun y' => by ring
          simp only [this]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hY.sum_one, one_mul, ← Finset.mul_sum]
        simp only [a1]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hY.sum_one]
        ring
    _ ≤ 8 * √η := by linarith

end Triple

/-! ## The common subgroup -/

section Subgroup

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

omit [Fintype G] in
theorem bin_add_self (g : G) : g + g = 0 := by
  rw [← two_smul (ZMod 2) g]
  have : (2 : ZMod 2) = 0 := by decide
  rw [this, zero_smul]

/-- One small shift forces another: the gap step. -/
theorem shift_gap {P Q : G → ℝ} (hQ : IsLaw Q) {t κ : ℝ} (hκ : 0 < κ) (ht : 4 * t < κ)
    (h : ∑ y, ∑ y', Q y * Q y' * shiftD P (y + y') ≤ t) {g : G} (hg : shiftD Q g ≤ 1 / 2) :
    shiftD P g ≤ 2 * κ := by
  by_contra hcon
  push Not at hcon
  let φ : G → ℝ := fun x => min (shiftD P x / κ) 1
  have φ0 : ∀ x, 0 ≤ φ x := fun x => le_min (div_nonneg (shiftD_nonneg _ _) hκ.le) zero_le_one
  have φ1 : ∀ x, φ x ≤ 1 := fun x => min_le_right _ _
  have φ2 : ∀ x, φ x ≤ shiftD P x / κ := fun x => min_le_left _ _
  have hφ : ∀ x, 1 ≤ φ x + φ (x + g) := by
    intro x
    have h1 := shiftD_add_le P x (x + g)
    have e : x + (x + g) = g := by rw [← add_assoc, bin_add_self, zero_add]
    rw [e] at h1
    rcases le_or_gt κ (shiftD P x) with h3 | h3
    · have : φ x = 1 := min_eq_right ((one_le_div hκ).2 h3)
      linarith [φ0 (x + g)]
    · have : φ (x + g) = 1 := min_eq_right ((one_le_div hκ).2 (by linarith))
      linarith [φ0 x]
  let W : ℝ := ∑ y, ∑ y', Q y * Q y' * φ (y + y')
  have hW : W ≤ t / κ := by
    rw [le_div_iff₀ hκ]
    refine le_trans ?_ h
    simp only [W, Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => ?_
    have := (le_div_iff₀ hκ).1 (φ2 (y + y'))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this (mul_nonneg (hQ.nonneg _) (hQ.nonneg _))
  have hone : (1 : ℝ) = ∑ y, ∑ y', Q y * Q y' := by
    simp only [← Finset.mul_sum, hQ.sum_one, mul_one]
  have hin : ∀ y, ∑ y', Q y' * φ (y + y' + g) ≤ ∑ y', Q y' * φ (y + y') + shiftD Q g := by
    intro y
    have e : ∑ y', Q y' * φ (y + y' + g) = ∑ y', Q (y' + g) * φ (y + y') := by
      rw [← Equiv.sum_comp (Equiv.addRight g)]
      refine sum_congr rfl fun x _ => ?_
      simp only [Equiv.coe_addRight]
      rw [← add_assoc y x g, add_assoc (y + x) g g, bin_add_self, add_zero]
    rw [e]
    unfold shiftD
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := le_abs_self (Q (x + g) - Q x)
    have h2 := mul_le_mul_of_nonneg_right h1 (φ0 (y + x))
    have h3 := mul_le_mul_of_nonneg_left (φ1 (y + x)) (abs_nonneg (Q (x + g) - Q x))
    nlinarith
  have hsum : (1 : ℝ) ≤ 2 * W + 1 / 2 := by
    calc (1 : ℝ) = ∑ y, ∑ y', Q y * Q y' := hone
      _ ≤ ∑ y, ∑ y', (Q y * Q y' * φ (y + y') + Q y * (Q y' * φ (y + y' + g))) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => ?_
          have := mul_le_mul_of_nonneg_left (hφ (y + y')) (mul_nonneg (hQ.nonneg y) (hQ.nonneg y'))
          linarith
      _ = W + ∑ y, Q y * ∑ y', Q y' * φ (y + y' + g) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, W]
      _ ≤ W + ∑ y, Q y * (∑ y', Q y' * φ (y + y') + shiftD Q g) := by
          gcongr with y _
          · exact hQ.nonneg y
          · exact hin y
      _ = 2 * W + shiftD Q g := by
          have e : ∑ y, Q y * ∑ y', Q y' * φ (y + y') = W := by
            simp only [W, Finset.mul_sum, mul_assoc]
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hQ.sum_one, e]
          ring
      _ ≤ 2 * W + 1 / 2 := by linarith
  have : t / κ < 1 / 4 := by rw [div_lt_iff₀ hκ]; linarith
  linarith

open Classical in
/-- A law nearly invariant under `H` and nearly supported on a coset is nearly uniform on it. -/
theorem l1_unif_coset {P : G → ℝ} (hP : IsLaw P) (H : Submodule (ZMod 2) G) (x0 : G) {κ t : ℝ}
    (hH : ∀ g ∈ H, shiftD P g ≤ κ) (hc : ∑ x with x + x0 ∉ H, P x ≤ t) :
    l1 P (unifOn {x | x + x0 ∈ H}) ≤ κ + 2 * t := by
  have hcard : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  let c : ℝ := (Fintype.card H : ℝ)
  let Av : G → ℝ := fun x => c⁻¹ * ∑ h : H, P (x + h)
  let m : ℝ := ∑ x with x + x0 ∈ H, P x
  have hm : m + ∑ x with x + x0 ∉ H, P x = 1 := by
    rw [← hP.sum_one]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hAv0 : ∀ x, 0 ≤ Av x := fun x =>
    mul_nonneg (inv_nonneg.2 hcard.le) (Finset.sum_nonneg fun _ _ => hP.nonneg _)
  have hAvs : ∑ x, Av x = 1 := by
    simp only [Av, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ h : H, ∑ x, P (x + h) = 1 := fun h => by
      rw [← hP.sum_one]; exact Equiv.sum_comp (Equiv.addRight (h : G)) P
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hcard.ne'
  have hreg : ∀ x, x + x0 ∈ H → ∑ h : H, P (x + h) = m := by
    intro x hx
    simp only [m]
    refine Finset.sum_bij (fun h _ => x + (h : G)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro h _
      simp only [mem_filter, mem_univ, true_and]
      have : x + (h : G) + x0 = (x + x0) + h := by abel
      rw [this]; exact H.add_mem hx h.2
    · intro h _ h' _ he
      exact Subtype.ext (add_left_cancel he)
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      refine ⟨⟨x + z, ?_⟩, mem_univ _, ?_⟩
      · have : x + z = (x + x0) + (z + x0) := by
          calc x + z = x + z + (x0 + x0) := by rw [bin_add_self, add_zero]
            _ = _ := by abel
        rw [this]; exact H.add_mem hx hz
      · change x + (x + z) = z
        rw [← add_assoc, bin_add_self, zero_add]
  have hncard : (({x | x + x0 ∈ H} : Set G).ncard : ℝ) = c := by
    have : ({x | x + x0 ∈ H} : Set G) = (Equiv.addRight x0) ⁻¹' (H : Set G) := rfl
    rw [this, Set.ncard_preimage_of_injective_subset_range (Equiv.injective _) (by
      rw [(Equiv.addRight x0).surjective.range_eq]; exact Set.subset_univ _)]
    simp only [c]
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rfl
  have h1 : l1 P Av ≤ κ := by
    have e : ∀ x, |P x - Av x| ≤ c⁻¹ * ∑ h : H, |P (x + h) - P x| := by
      intro x
      have : P x - Av x = -(c⁻¹ * ∑ h : H, (P (x + h) - P x)) := by
        simp only [Av]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
        ring
      rw [this, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hcard)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hcard.le)
    refine (Finset.sum_le_sum fun x _ => e x).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    calc c⁻¹ * ∑ h : H, ∑ x, |P (x + h) - P x| ≤ c⁻¹ * ∑ _h : H, κ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => hH h h.2) (inv_nonneg.2 hcard.le)
      _ = κ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard.ne', one_mul]
  have hnm : (univ.filter fun x => x + x0 ∈ H).card = Fintype.card H := by
    have := grp_card_filter_mem ({x | x + x0 ∈ H} : Set G)
    simp only [Set.mem_ofPred_eq] at this
    rw [this]; simp only [c] at hncard; exact_mod_cast hncard
  have hin : ∑ x with x + x0 ∈ H, |Av x - unifOn {x | x + x0 ∈ H} x| = 1 - m := by
    have : ∀ x ∈ univ.filter (fun x => x + x0 ∈ H),
        |Av x - unifOn {x | x + x0 ∈ H} x| = c⁻¹ * (1 - m) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      unfold unifOn
      rw [ite_eq_left (show x ∈ ({x | x + x0 ∈ H} : Set G) from hx), hncard]
      simp only [Av]
      rw [hreg x hx]
      have h0 : 0 ≤ 1 - m := by
        rw [← hm]; simpa using Finset.sum_nonneg fun x _ => hP.nonneg x
      rw [show c⁻¹ * m - c⁻¹ = -(c⁻¹ * (1 - m)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (inv_nonneg.2 hcard.le) h0)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hnm, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hcard.ne', one_mul]
  have hAvin : ∑ x with x + x0 ∈ H, Av x = m := by
    have : ∀ x ∈ univ.filter (fun x => x + x0 ∈ H), Av x = c⁻¹ * m := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      simp only [Av]; rw [hreg x hx]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hnm, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hcard.ne', one_mul]
  have hout : ∑ x with x + x0 ∉ H, |Av x - unifOn {x | x + x0 ∈ H} x| = 1 - m := by
    have : ∀ x ∈ univ.filter (fun x => x + x0 ∉ H),
        |Av x - unifOn {x | x + x0 ∈ H} x| = Av x := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      unfold unifOn
      rw [ite_eq_right (show x ∉ ({x | x + x0 ∈ H} : Set G) from hx), sub_zero,
        abs_of_nonneg (hAv0 x)]
    rw [Finset.sum_congr rfl this]
    have := Finset.sum_filter_add_sum_filter_not univ (fun x => x + x0 ∈ H) Av
    rw [hAvs, hAvin] at this
    linarith
  have h2 : l1 Av (unifOn {x | x + x0 ∈ H}) ≤ 2 * t := by
    unfold l1
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => x + x0 ∈ H), hin, hout]
    linarith
  linarith [l1_triangle P Av (unifOn {x | x + x0 ∈ H})]

/-- Laws which are pairwise nearly invariant under each other's differences are all nearly
uniform on cosets of one subspace. -/
theorem subgroup_close {ι : Type*} [Nontrivial ι] {P : ι → G → ℝ} (hP : ∀ i, IsLaw (P i)) {t κ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 8) (ht : 4 * t < κ)
    (h : ∀ i j, i ≠ j → ∑ y, ∑ y', P j y * P j y' * shiftD (P i) (y + y') ≤ t) :
    ∃ H : Submodule (ZMod 2) G, ∀ i, ∃ x0, l1 (P i) (unifOn {x | x + x0 ∈ H}) ≤ 2 * κ + 4 * t := by
  classical
  have gap : ∀ i j, i ≠ j → ∀ g, shiftD (P j) g ≤ 1 / 2 → shiftD (P i) g ≤ 2 * κ :=
    fun i j hij g hg => shift_gap (hP j) hκ ht (h i j hij) hg
  have small : ∀ g, (∀ i, shiftD (P i) g ≤ 1 / 2) → ∀ i, shiftD (P i) g ≤ 2 * κ := by
    intro g hg i
    obtain ⟨j, hj⟩ := exists_ne i
    exact gap i j hj.symm g (hg j)
  let H : Submodule (ZMod 2) G :=
    { carrier := {g | ∀ i, shiftD (P i) g ≤ 1 / 2}
      zero_mem' := fun i => by rw [shiftD_zero]; norm_num
      add_mem' := by
        intro g g' hg hg' i
        have := shiftD_add_le (P i) g g'
        linarith [small g hg i, small g' hg' i]
      smul_mem' := by
        intro c g hg
        have : c = 0 ∨ c = 1 := by revert c; decide
        rcases this with rfl | rfl
        · intro i; rw [zero_smul, shiftD_zero]; norm_num
        · rwa [one_smul] }
  have hHj : ∀ j g, shiftD (P j) g ≤ 1 / 2 → g ∈ H := by
    intro j g hg i
    by_cases hij : i = j
    · rw [hij]; exact hg
    · linarith [gap i j hij g hg]
  refine ⟨H, fun i => ?_⟩
  obtain ⟨j, hj⟩ := exists_ne i
  have hij := h j i hj
  obtain ⟨y0, hy0⟩ : ∃ y0, ∑ y', P i y' * shiftD (P j) (y0 + y') ≤ t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s1, hs1⟩ := exists_pos_of_isLaw (hP i)
    have : ∑ s, P i s * t < ∑ s, P i s * ∑ y', P i y' * shiftD (P j) (s + y') :=
      Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hcon s).le ((hP i).nonneg s))
        ⟨s1, mem_univ _, mul_lt_mul_of_pos_left (hcon s1) hs1⟩
    rw [← Finset.sum_mul, (hP i).sum_one, one_mul] at this
    simp only [Finset.mul_sum, ← mul_assoc] at this
    linarith
  refine ⟨y0, ?_⟩
  have hout : ∑ x with x + y0 ∉ H, P i x ≤ 2 * t := by
    have h1 : ∑ x with x + y0 ∉ H, P i x ≤
        ∑ x with x + y0 ∉ H, 2 * (P i x * shiftD (P j) (y0 + x)) := by
      refine Finset.sum_le_sum fun x hx => ?_
      simp only [mem_filter, mem_univ, true_and] at hx
      have h3 : 1 / 2 < shiftD (P j) (y0 + x) := by
        by_contra hc
        push Not at hc
        rw [add_comm] at hc
        exact hx (hHj j _ hc)
      nlinarith [mul_le_mul_of_nonneg_left h3.le ((hP i).nonneg x)]
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ x with x + y0 ∉ H, P i x * shiftD (P j) (y0 + x) ≤
        ∑ x, P i x * shiftD (P j) (y0 + x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
        mul_nonneg ((hP i).nonneg x) (shiftD_nonneg _ _)
    linarith
  have := l1_unif_coset (hP i) H y0 (fun g hg => small g hg i) hout
  linarith

end Subgroup

end AffineMemory
