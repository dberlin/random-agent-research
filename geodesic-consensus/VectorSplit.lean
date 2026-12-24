module

public import ExchangeTail
public import Settings
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
namespace GeodesicConsensus.VectorSplit
open Finset Real Split
open scoped Classical
noncomputable section

variable {I T : Type} [Fintype I] [Fintype T] {k : ℕ}

def halfGap (k : ℕ) (x : Word I) (v : I → ℝ) : ℝ :=
  (picked x v / k - ((∑ i, v i) - picked x v) / (Fintype.card I - (k:ℝ))) / 2

def variation (ν : T → ℝ) (g : T → I → ℝ) (k : ℕ) (x : Word I) : ℝ :=
  ∑ t, ν t * |halfGap k x (g t)|

abbrev smaller (I : Type) [Fintype I] (k : ℕ) : ℝ := (min k (Fintype.card I - k) : ℕ)

lemma parameters (hk : 0 < k) (lt : k < Fintype.card I) :
    0 < smaller I k ∧ 0 < (Fintype.card I:ℝ)-k ∧
    smaller I k * Fintype.card I ≤ 2 * (k * ((Fintype.card I:ℝ)-k)) := by
  have ha : (0:ℝ) < k := by positivity
  have hb : 0 < (Fintype.card I:ℝ)-k := sub_pos.mpr (by exact_mod_cast lt)
  have l : smaller I k ≤ k := Nat.cast_le.mpr (min_le_left _ _)
  have r := Nat.cast_le (α := ℝ) |>.mpr (min_le_right k (Fintype.card I - k))
  rw [Nat.cast_sub lt.le] at r
  refine ⟨Nat.cast_pos.mpr (by omega),hb,?_⟩
  change smaller I k ≤ _ at r
  linarith only [mul_le_mul_of_nonneg_right l hb.le,mul_le_mul_of_nonneg_right r ha.le]

private lemma scalar (hk : 0 < k) (lt : k < Fintype.card I) (v : I → ℝ) :
    (∑ x ∈ layer I k, halfGap k x v ^ 2) ≤
      (layer I k).card * (∑ i, v i ^ 2) / (smaller I k * Fintype.card I) := by
  let q : ℝ := Fintype.card I
  let h := smaller I k
  let B : ℝ := k * (q-k)
  let c := q / (2*B)
  let m := (∑ i, v i) / q
  let w := fun i => v i - m
  obtain ⟨hp,bp,scale⟩ := parameters hk lt
  have q2 : 2 ≤ q := by unfold q; exact_mod_cast (show 2 ≤ Fintype.card I by omega)
  have qp : 0 < q := by linarith
  have qm : 0 < q-1 := by linarith
  have Bp : 0 < B := mul_pos (by positivity) bp
  have total : ∑ i, v i = q*m := (mul_div_cancel₀ _ qp.ne').symm
  have zero : ∑ i, w i = 0 := by
    unfold w
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,total]
    exact sub_self _
  have norm : (∑ i, w i ^ 2) ≤ ∑ i, v i ^ 2 := by
    have e (i : I) : w i ^ 2 = v i ^ 2 - 2*m*v i + m^2 := by unfold w; ring
    simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,total]
    change _ - _ + q*m^2 ≤ _
    linarith [mul_nonneg qp.le (sq_nonneg m)]
  have rep (x : Word I) (hx : x ∈ layer I k) : halfGap k x v ^ 2 = c^2 * picked x w ^ 2 := by
    have pop : ∑ i, Split.bit x i = (k:ℝ) := by
      have e := mem_layer.mp hx
      unfold ones at e
      unfold Split.bit
      exact_mod_cast e
    have wv : picked x w = picked x v - k*m := by
      simp only [picked,w,mul_sub,sum_sub_distrib,← sum_mul,pop]
    rw [← mul_pow,wv,halfGap,total]
    change ((picked x v / k - (q*m - picked x v) / (q-k)) / 2)^2 = _
    have b : 0 < q-k := bp
    unfold c B; field_simp; ring
  have price : c^2 * (h*B) ≤ q-1 := by
    have e : c^2 * (h*B) = q*(h*q)/(4*B) := by unfold c; field_simp; ring
    rw [e,div_le_iff₀ (by positivity : 0 < 4*B)]
    have sc : h*q ≤ 2*B := scale
    linarith only [mul_le_mul_of_nonneg_left sc qp.le,mul_le_mul_of_nonneg_right q2 Bp.le]
  have id : q*(q-1) * (∑ x ∈ layer I k, picked x w ^ 2) = (layer I k).card * B * ∑ i, w i ^ 2 := by
    unfold B
    rw [← mul_assoc ((layer I k).card : ℝ)]
    exact centered_square k w zero
  rw [sum_congr rfl rep,← mul_sum,le_div_iff₀ (mul_pos hp qp)]
  apply le_of_mul_le_mul_left _ qm
  calc
    _ = c^2*(h*B) * ((layer I k).card * (∑ i, w i ^ 2)) := by
      have y := congrArg (fun a : ℝ => c^2*h*a) id
      change (q-1) * (c^2 * _ * (h*q)) = _
      linarith only [y]
    _ ≤ _ := by
      have nc := Nat.cast_nonneg (α := ℝ) (layer I k).card
      exact mul_le_mul price (mul_le_mul_of_nonneg_left norm nc)
        (mul_nonneg nc (sum_nonneg fun i _ => sq_nonneg (w i))) qm.le

/-- No cardinality factor for the alphabet. Each site's squared density is
integrated before taking the split average. -/
theorem mean (hk : 0 < k) (lt : k < Fintype.card I) (ν : T → ℝ) (g : T → I → ℝ)
    (nn : ∀ t, 0 ≤ ν t) (unit : ∑ t, ν t = 1) {L : ℝ} (pos : 0 < L)
    (bill : ∀ i, ∑ t, ν t * g t i ^ 2 ≤ L) :
    layerMean k (variation ν g k) ≤ √L / √(smaller I k) := by
  have hp := (parameters hk lt).1
  have qp : (0:ℝ) < Fintype.card I := by exact_mod_cast (show 0 < Fintype.card I by omega)
  let a := √L / √(smaller I k)
  have ap : 0 < a := by unfold a; positivity
  have sq : a^2 = L / smaller I k := by unfold a; rw [div_pow,sq_sqrt pos.le,sq_sqrt hp.le]
  let U := layer I k
  have N : (0:ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr (layer_nonempty lt.le))
  have energy : (∑ x ∈ U, ∑ t, ν t * halfGap k x (g t) ^ 2) ≤ U.card * a^2 := by
    rw [sum_comm,sq]
    calc
      _ ≤ ∑ t, ν t * (U.card * (∑ i, g t i ^ 2) / (smaller I k * Fintype.card I)) := by
        refine sum_le_sum fun t _ => ?_
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (scalar hk lt _) (nn t)
      _ = U.card * (∑ i, ∑ t, ν t * g t i ^ 2) / (smaller I k * Fintype.card I) := by
        conv_rhs => rw [sum_comm,mul_sum,sum_div]
        refine sum_congr rfl fun t _ => ?_
        rw [← mul_sum]; ring
      _ ≤ U.card * (∑ _i : I, L) / (smaller I k * Fintype.card I) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => bill i) N.le) (mul_pos hp qp).le
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; field_simp
  have pt (x : Word I) : 2*a*variation ν g k x ≤ (∑ t, ν t * halfGap k x (g t)^2) + a^2 := by
    have s := sum_le_sum (s := univ) fun t _ => mul_le_mul_of_nonneg_left
      (show 2*a*|halfGap k x (g t)| ≤ halfGap k x (g t)^2 + a^2 by
        nlinarith [sq_nonneg (|halfGap k x (g t)|-a),sq_abs (halfGap k x (g t))]) (nn t)
    simp only [mul_add,sum_add_distrib,← sum_mul,unit,one_mul,mul_left_comm (ν _) (2*a),← mul_sum] at s
    exact s
  have h := sum_le_sum (s := U) fun x _ => pt x
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  change (∑ x ∈ U, variation ν g k x) / U.card ≤ a
  rw [div_le_iff₀ N]; apply le_of_mul_le_mul_left _ ap; linarith only [h,energy]

end
end GeodesicConsensus.VectorSplit
