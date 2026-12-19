module

public import ResidualCore
public import Sampling

@[expose] public section
namespace Noise
noncomputable section
open Finset Residual
open scoped Classical

variable {X : Type}

/-- Normalize the finite mixture only for the existence argument. The state
keeps the original integer mass, including when the mixture vanishes. -/
private theorem compresses_of_sampling {H : Family X} {p u m : ℕ}
    (hp : H.card ≤ 2 ^ p) (hu : 0 < u) (hm : 16 * (p + 1) * u ^ 2 ≤ m) :
    Compresses H u m := by
  rintro W Y ⟨I, iI, w, z, hw, hW, hY⟩
  by_cases h : W = 0
  · subst W
    have hw0 : ∀ i, w i = 0 := by
      have hz : (∑ i, w i) = 0 := by simpa using hW
      exact fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp hz i (mem_univ i)
    refine ⟨fun _ => none, ?_⟩
    intro a _
    rw [← hY]
    simp [sample, hw0]
  have hpos : (0 : ℝ) < W := by exact_mod_cast Nat.pos_of_ne_zero h
  have : Nonempty I := by
    obtain ⟨i, _, _⟩ := exists_ne_zero_of_sum_ne_zero (hW.trans_ne hpos.ne')
    exact ⟨i⟩
  have hsum : (∑ i, (W : ℝ)⁻¹ * w i) = 1 := by
    rw [← mul_sum, hW, inv_mul_cancel₀ hpos.ne']
  have hcard : Fintype.card ↥H ≤ 2 ^ p := by rw [Fintype.card_coe]; exact hp
  obtain ⟨draw, hdraw⟩ := simultaneous_sampling (fun i => (W : ℝ)⁻¹ * w i)
    (fun i => mul_nonneg (by positivity) (hw i)) hsum
    (fun a : ↥H => fun i => value a.val (z i)) (fun a i => value_bound a.val (z i)) hcard hu hm
  refine ⟨fun j => z (draw j), ?_⟩
  intro a ha
  have hd := hdraw ⟨a, ha⟩
  simp only [mul_assoc, ← mul_sum, hY] at hd
  let avg := (∑ j, value a (z (draw j))) / m
  have hscaled : (u : ℝ) * |avg - (W : ℝ)⁻¹ * Y a| ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < u)).mp hd
  change (u : ℝ) * |(W : ℝ) * avg - Y a| ≤ W
  rw [show (W : ℝ) * avg - Y a = (W : ℝ) * (avg - (W : ℝ)⁻¹ * Y a) by
    rw [mul_sub, mul_inv_cancel_left₀ hpos.ne'], abs_mul, abs_of_pos hpos, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hscaled hpos.le).trans_eq (mul_one _)

/-- Bits per squared unit of the integer ratio `K / g`. -/
def residualCost (n p : ℕ) : ℕ :=
  p + (2 * n + 4) + (n + 2) * (16 * (p + 1) * (128 * (n + 1) ^ 2) ^ 2)

/-- Deterministic relative-error merge summaries for any nonempty finite
family. No lower bound on the optimum or restriction on the input order is needed. -/
theorem residualBlock [Fintype X] (H : Family X) {n p K g : ℕ}
    (hH : H.Nonempty) (hp : H.card ≤ 2 ^ p) (hx : Fintype.card X ≤ 2 ^ n)
    (hg : 1 ≤ g) (hgK : g ≤ K) :
    Nonempty (Block H n K g (residualCost n p * (K / g) ^ 2)) := by
  let q := K / g
  let u := 128 * (n + 1) ^ 2 * q
  let m := 16 * (p + 1) * u ^ 2
  have hq : 0 < q := Nat.div_pos hgK hg
  have hu : 0 < u := by unfold u; positivity
  have hm : 0 < m := by unfold m; positivity
  have hu_eq : u = allowance n (n + 1) * 32 * q := by unfold u allowance; ring
  have he : 2 * allowance n (n + 1) ≤ u := by
    rw [hu_eq]
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hq)
  have hgap : allowance n (n + 1) * (2 * K + g) < u * g := by
    have hfloor : K < (q + 1) * g := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hg
    rw [add_mul, one_mul] at hfloor
    have hqg : g ≤ q * g := Nat.le_mul_of_pos_left _ hq
    have hratio : 2 * K + g < 32 * (q * g) := by omega
    rw [hu_eq, mul_assoc, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hratio (by unfold allowance; positivity)
  have hbits : p + (2 * n + 4) + (n + 2) * m ≤ residualCost n p * q ^ 2 := by
    calc
      _ ≤ (p + (2 * n + 4)) * q ^ 2 + (n + 2) * m :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq)) _
      _ = _ := by unfold residualCost m u; ring
  exact assemble hH hp hx hu hm he hgap (compresses_of_sampling hp hu le_rfl) hbits

end
end Noise
