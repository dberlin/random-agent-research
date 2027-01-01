module

public import PromiseAdaptiveRatio

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Weighted ProductLaw FractionalPacking ParityReset
open WeightedRounding (tensor)
variable {I : Type} [Fintype I] {w : I → ℕ} {D j : ℕ} {p : Cube I → ℝ}


variable {b : I → ℕ} {H : ℝ} {h : ℕ → ℝ}

def correction (w : I → ℕ) (p : Cube I → ℝ) (δ h : ℕ → ℝ) (j : ℕ) :=
  h j*(2:ℝ)^j*occupancy w p j*√(δ j)

lemma order_le (N j d : ℕ) (δ : ℝ) :
    (keep N j d δ:ℝ) ≤ 16*d*√δ + (10+(N-j:ℕ)) := by
  unfold keep
  split
  · rw [Nat.cast_zero]; positivity
  simp only [Nat.cast_add,Nat.cast_ofNat]
  linarith only [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 16*d*√δ)]

lemma Ratios.summand (r : Ratios w b p H h) (D : ℕ) (δ : ℕ → ℝ) (hj : j ∈ bands w p) :
    (orders D w p δ j:ℝ) * (↑(peak w p b j) + ↑(peak w p b j)) ≤
    64*correction w p δ h j + 4*H*reserve (Nat.log 2 D) j := by
  let N := Nat.log 2 D
  let d := occupancy w p j
  have u := r.peak_bound hj
  have nn := (r.band j hj).1
  calc
    _ ≤ (16*d*√(δ j)+(10+(N-j:ℕ))) * (h j*(2*2^j) + h j*(2*2^j)) :=
      mul_le_mul (order_le _ _ _ _) (add_le_add u u) (by positivity) (by positivity)
    _ = 64*correction w p δ h j + 4*h j*reserve N j := by unfold correction reserve d; ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (r.band j hj).2 (by norm_num))
        (by unfold reserve; positivity)

lemma reserve_bound (hw : ∀ i, 0 < w i) (hp : Budget w bit D p) :
    ∑ j ∈ bands w p, reserve (Nat.log 2 D) j ≤ 22*D := by
  by_cases e : (bands w p).Nonempty
  · obtain ⟨j,hj⟩ := e
    obtain ⟨i,hi,_⟩ := mem_image.mp hj
    have dp : 0 < D := (hw i).trans_le (weight_le hp hi)
    apply (reserve_cost (fun _ h => fit hp h)).trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 dp.ne') (by norm_num)
  rw [not_nonempty_iff_eq_empty.mp e,sum_empty]
  positivity

theorem bill_profile (hw : ∀ i, 0 < w i) (hp : Budget w bit D p) (r : Ratios w b p H h) (δ : ℕ → ℝ) :
    (bill D w p δ b:ℝ) ≤ 89*(H*D) + 64*∑ j ∈ bands w p, correction w p δ h j := by
  rw [bill,Nat.cast_add,Nat.cast_sum]
  have s := sum_le_sum (s:=bands w p) fun j hj => r.summand D δ hj
  rw [sum_add_distrib,← mul_sum,← mul_sum] at s
  simp only [Nat.cast_mul,Nat.cast_add]
  have nn := r.nonneg
  have t := mul_le_mul_of_nonneg_left (reserve_bound hw hp) (by positivity : 0 ≤ 4*H)
  linarith only [s,t,r.base hp]

lemma correction_le (hw : ∀ i, 0 < w i) (hp : Budget w bit D p) (r : Ratios w b p H h) (δ : ℕ → ℝ) :
    ∑ j ∈ bands w p, correction w p δ h j ≤ D * ∑ j ∈ bands w p, h j * √(δ j) := by
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have o : (2:ℝ)^j*occupancy w p j ≤ D := by exact_mod_cast occupied_cost hw hp j
  have v := mul_le_mul_of_nonneg_right o (mul_nonneg (r.band j hj).1 (Real.sqrt_nonneg (δ j)))
  unfold correction
  linarith only [v]

end PartialComposition.Adaptive
