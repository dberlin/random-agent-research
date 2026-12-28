module

public import PachPlusPermBound
public import PachPlusCell

/-! # Permutation moments and transposition estimates for the uncentered cell -/

@[expose] public section
namespace PachSelection.PlusPerm
open Finset Equiv Matrix WithLp Real PlusCell
open scoped BigOperators
noncomputable section

section Linear
variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem label_mean (z : I → ℝ) (i : I) :
    (𝔼 σ : Perm I, z (σ i)) = 𝔼 j, z j := by
  let _ : Nonempty I := ⟨i⟩
  calc
    _ = 𝔼 j : I, 𝔼 σ : Perm I, z (σ j) := by
      refine (Fintype.expect_const (ι := I) _).symm.trans (expect_congr rfl fun j _ => ?_)
      exact Fintype.expect_equiv (Equiv.mulRight (swap i j)) _ _ (fun σ => by simp)
    _ = _ := by
      rw [expect_comm]
      exact (expect_congr rfl (g := fun _ => 𝔼 j, z j) (fun σ _ =>
        Fintype.expect_equiv σ _ _ (fun _ => rfl))).trans (Fintype.expect_const _)

/-- The mean is the constant-coefficient combination, not generally zero. -/
theorem linear_mean [Module ℚ≥0 E] (z : I → ℝ) (B : I → E) :
    (𝔼 σ : Perm I, ∑ j, z (σ j) • B j) = (𝔼 j, z j) • ∑ j, B j := by
  rw [expect_sum_comm, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← label_mean z j, expect, expect, ← sum_smul, smul_assoc]

private theorem linear_swap_eq (z : I → ℝ) (B : I → E) (p q : I) :
    (∑ j, z (swap p q j) • B j) - ∑ j, z j • B j = (z q - z p) • (B p - B q) := by
  by_cases hpq : p = q
  · subst q; simp
  rw [← sum_sub_distrib]
  have h (j) : z (swap p q j) • B j - z j • B j =
      (if j = p then (z q - z p) • B p else 0) +
      (if j = q then (z p - z q) • B q else 0) := by
    by_cases hj : j = p
    · subst j; simp [hpq, sub_smul]
    by_cases hq : j = q
    · subst j; simp [hj, sub_smul]
    simp [swap_apply_of_ne_of_ne hj hq, hj, hq]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [smul_sub, ← neg_sub (z q) (z p), neg_smul, sub_eq_add_neg ((z q - z p) • B p)]

private theorem linear_swap {z : I → ℝ} {B : I → E} {u v : ℝ}
    (hu : 0 ≤ u) (hz : ∀ p q, |z p - z q| ≤ u) (hB : ∀ j, ‖B j‖ ≤ v) :
    SwapBound (fun σ : Perm I => ∑ j, z (σ j) • B j) (2*u*v) := by
  intro σ p q
  rw [swap_mul_eq_mul_swap, show (∑ j, z ((σ * swap (σ⁻¹ p) (σ⁻¹ q)) j) • B j) -
      ∑ j, z (σ j) • B j = _ from linear_swap_eq (fun j => z (σ j)) B (σ⁻¹ p) (σ⁻¹ q),
    norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul (hz _ _) ((norm_sub_le _ _).trans (add_le_add (hB _) (hB _)))
    (norm_nonneg _) hu).trans_eq ?_
  ring

private theorem linear_mean_norm [Module ℚ≥0 E] {z : I → ℝ} {B : I → E} {a v : ℝ}
    (hz : (∑ j, z j) ∈ Set.Icc 0 a) (hB : ∀ j, ‖B j‖ ≤ v) (hv : 0 ≤ v) :
    ‖𝔼 σ : Perm I, ∑ j, z (σ j) • B j‖ ≤ a*v := by
  rw [linear_mean, norm_smul, Real.norm_eq_abs]
  have h : 0 ≤ 𝔼 j, z j := by rw [Fintype.expect_eq_sum_div_card]; exact div_nonneg hz.1 (by positivity)
  rw [abs_of_nonneg h]
  have hs : ‖∑ j, B j‖ ≤ Fintype.card I * v := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hB j)).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left hs h).trans ?_
  rw [← mul_assoc, mul_comm _ (Fintype.card I : ℝ), Fintype.card_mul_expect]
  exact mul_le_mul_of_nonneg_right hz.2 hv

end Linear

variable {k : ℕ} {i : Fin (k+1)} {z : ShiftSpace i}

abbrev Others (i : Fin (k+1)) := {j // j ≠ i}

theorem card_others (i : Fin (k+1)) : Fintype.card (Others i) = k := by
  change Fintype.card {j : Fin (k+1) // ¬ j = i} = k
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  omega

def permute (z : ShiftSpace i) (σ : Perm (Others i)) : ShiftSpace i := toLp 2 (fun j => z (σ j))

def radius (k : ℕ) := scale k * cutoff k / ((k : ℝ) + 1)

theorem radius_pos (hk : 1 ≤ k) : 0 < radius k := by
  obtain ⟨hL, _, hb⟩ := parameters hk
  have hL' := zero_lt_one.trans_le hL
  unfold radius; positivity

theorem range_bound (hk : 1 ≤ k) (hz : z ∈ cell i (scale k) (cutoff k)) :
    ∀ p q, |z p - z q| ≤ radius k := by
  obtain ⟨hL, _, hb⟩ := parameters hk
  intro p q
  simpa only [lightPad_other, radius] using (bounds hb.le hL hz).2.1 p q

/-- One coordinate of `z S`, with arbitrary own row of `S`. -/
def coord (s : LightShifts (k+1)) (j : Fin (k+1)) (z : ShiftSpace i) (σ : Perm (Others i)) :=
  (lightPad i (permute z σ) ᵥ* lightShift s) j

/-- Only the other shifts have to be in their cells. -/
theorem shift_moments (hk : 1 ≤ k) (hz : z ∈ cell i (scale k) (cutoff k))
    {s : LightShifts (k+1)} (hs : ∀ l, l ≠ i → s l ∈ cell l (scale k) (cutoff k))
    (j : Fin (k+1)) :
    |𝔼 σ, coord s j z σ| ≤ scale k ^ 2 * cutoff k / ((k : ℝ) + 1)^2 ∧
    SwapBound (coord s j z) (2 * radius k ^ 2) := by
  let S := fun l : Others i => lightShift s l j
  have he : coord s j z = fun σ => ∑ l, z (σ l) • S l := by
    funext σ
    change (∑ l, lightPad i (permute z σ) l * lightShift s l j) = _
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, lightPad_self, zero_mul, zero_add]
    exact sum_congr rfl fun l _ => by rw [lightPad_other]; rfl
  obtain ⟨hL, _, hb⟩ := parameters hk
  have hS (l : Others i) : ‖S l‖ ≤ radius k := by
    change ‖-lightPad l.val (s l) j‖ ≤ _
    rw [norm_neg, Real.norm_eq_abs]
    exact ((bounds hb.le hL (hs l l.property)).1 j).1
  rw [he, ← Real.norm_eq_abs]
  have hu := (radius_pos hk).le
  refine ⟨(linear_mean_norm (z := z.ofLp) hz.2 hS hu).trans_eq ?_, ?_⟩
  · unfold radius; field_simp
  · rw [show 2 * radius k ^ 2 = 2 * radius k * radius k by ring]
    exact linear_swap (z := z.ofLp) hu (range_bound hk hz) hS

variable {D : Matrix (Fin (k+1)) (Fin (k+1)) ℝ}

def rows (D : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (z : ShiftSpace i) (σ : Perm (Others i)) :=
  lightRows D i (permute z σ)

/-- All matrix estimates omit the own row. No invertibility hypothesis. -/
theorem row_moments (hk : 1 ≤ k) (hz : z ∈ cell i (scale k) (cutoff k))
    (hD : ∀ l, l ≠ i → ‖toLp 2 (D l)‖ = 1) :
    ‖𝔼 σ, rows D z σ‖ ≤ scale k / ((k : ℝ) + 1) ∧
    SwapBound (rows D z) (2 * radius k) ∧
    SwapBound (fun σ => ‖rows D z σ‖) (2 * radius k) ∧
    (𝔼 σ, ‖rows D z σ - 𝔼 τ, rows D z τ‖^2) ≤ 2 * k * radius k ^ 2 := by
  let B := fun l : Others i => toLp 2 (D l)
  have hB (l : Others i) : ‖B l‖ ≤ 1 := (hD l l.property).le
  have he : rows D z = fun σ => ∑ l, z (σ l) • B l := by
    funext σ; exact lightRows_apply D i (permute z σ)
  have hswap : SwapBound (rows D z) (2 * radius k) := by
    rw [he]
    simpa only [mul_one] using linear_swap (z := z.ofLp) (radius_pos hk).le (range_bound hk hz) hB
  refine ⟨?_, hswap, ?_, (squared_deviation hswap).trans_eq ?_⟩
  · rw [he]
    simpa only [mul_one] using linear_mean_norm (z := z.ofLp) hz.2 hB zero_le_one
  · intro σ p q
    rw [Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans (hswap σ p q)
  · rw [card_others]; ring

/-- For a single remaining position the centered vector vanishes pointwise. -/
theorem row_deviation_one (hk : k = 1) (D : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (z : ShiftSpace i) (σ : Perm (Others i)) : rows D z σ - (𝔼 τ, rows D z τ) = 0 := by
  let _ : Subsingleton (Others i) := Fintype.card_le_one_iff_subsingleton.mp (by rw [card_others, hk])
  rw [show (𝔼 τ, rows D z τ) = 𝔼 _τ : Perm (Others i), rows D z σ from
    expect_congr rfl fun τ _ => by rw [Perm.subsingleton_eq_refl τ, Perm.subsingleton_eq_refl σ],
    Fintype.expect_const, sub_self]

/-- The mean of the norm (distinct from the norm of the mean). -/
theorem mean_row_norm (hk : 1 ≤ k) (hz : z ∈ cell i (scale k) (cutoff k))
    (hD : ∀ l, l ≠ i → ‖toLp 2 (D l)‖ = 1) :
    (𝔼 σ, ‖rows D z σ‖) ≤ 3 * scale k * cutoff k / √((k : ℝ) + 1) := by
  obtain ⟨hm, _, _, hv⟩ := row_moments hk hz hD
  let d := (k : ℝ) + 1
  let m := 𝔼 τ, rows D z τ
  let r := fun σ => ‖rows D z σ - m‖
  have hc : (𝔼 σ, r σ)^2 ≤ 2 * k * radius k ^ 2 := by
    have hh := expect_mul_sq_le_sq_mul_sq univ r (fun _ => 1)
    simp only [mul_one, one_pow, Fintype.expect_const] at hh
    exact hh.trans hv
  have hd : 1 ≤ d := by unfold d; simp
  have hd0 := zero_lt_one.trans_le hd
  have hu := radius_pos hk
  have hdev : (𝔼 σ, r σ) ≤ 2 * radius k * √d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hd0.le]
    refine hc.trans ?_
    unfold d
    nlinarith [sq_nonneg (radius k), mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (radius k))]
  have hm' : ‖m‖ ≤ radius k * √d := by
    refine hm.trans (le_trans ?_ (le_mul_of_one_le_right hu.le (Real.one_le_sqrt.mpr hd)))
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (parameters hk).2.2.le
      (parameters hk).1) hd0.le
  have hnorm (σ) : ‖rows D z σ‖ ≤ r σ + ‖m‖ := by
    simpa only [sub_add_cancel] using norm_add_le (rows D z σ - m) m
  refine (expect_le_expect (fun σ _ => hnorm σ)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]
  refine (add_le_add hdev hm').trans_eq ?_
  change 2 * (scale k * cutoff k / d) * √d + scale k * cutoff k / d * √d =
    3 * scale k * cutoff k / √d
  have hp : 0 < √d := by positivity
  field_simp
  rw [Real.sq_sqrt hd0.le]
  ring

#check shift_moments
#check row_moments
#print axioms linear_mean
#print axioms shift_moments
#print axioms row_moments
#print axioms row_deviation_one
#print axioms mean_row_norm

end
end PachSelection.PlusPerm
