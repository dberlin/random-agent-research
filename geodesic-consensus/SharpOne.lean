module

public import SharpSum
public import OneLayer

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Real Equiv
open scoped Real Classical
noncomputable section

private lemma half_price {i j k l q : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 < k) (hl : 0 < l) (hq : 0 < q) (e : i+j = q) :
    2 * √(i*j*k*l / (2*π*q)) / (k*l) ≤ √(q/(2*π)) * (√(k*l))⁻¹ := by
  have h : 4*(i*j) ≤ q^2 := by rw [← e]; nlinarith [sq_nonneg (i-j)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,sq_sqrt (by positivity),mul_pow (√(q/(2*π))),inv_pow,
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  nlinarith only [h]

variable {I : Type} [Fintype I] [DecidableEq I] {S : Word I}

/-- Charge a single turn without imposing any hypothesis on its binary labels. -/
theorem half_turn (t : Turn S) :
    layerMean (ones S) t.charge ≤
      √((t.q:ℝ)/(2*π)) * (√((t.k:ℝ)*(t.q-t.k:ℕ)))⁻¹ +
        2*(1/(t.k:ℝ) + 1/((t.q-t.k:ℕ):ℝ)) := by
  rw [mean_price]
  have h (y : Word I) (hy : y ∈ layer I (ones t.Y)) : t.atom y ≤
      √((t.q:ℝ)/(2*π)) * (√((t.k:ℝ)*(t.q-t.k:ℕ)))⁻¹ +
        2*(1/(t.k:ℝ) + 1/((t.q-t.k:ℕ):ℝ)) := by
    obtain ⟨σ,eq⟩ := permuted_word (mem_layer.mp hy).symm
    have sz := t.size (σ := σ) (y := y) (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have kp : 0 < t.k := t.left
    have lt : t.k < t.q := t.right
    have qp : 0 < t.q := kp.trans lt
    have room : (t.red y).card ≤ t.q := (card_le_univ _).trans_eq sz
    have bound := Split.sharp_mean (t.red y) t.k kp (by rw [sz]; exact lt)
    rw [Split.mean_variation _ _ (by rw [sz]; exact qp)] at bound
    simp only [sz] at bound
    refine bound.trans (add_le_add ?_ le_rfl)
    exact half_price (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast Nat.sub_pos_of_lt lt) (by positivity)
      (by exact_mod_cast Nat.add_sub_of_le room)
  have pos : (0:ℝ) < (layer I (ones t.Y)).card := by
    exact_mod_cast card_pos.mpr (show (layer I (ones t.Y)).Nonempty from ⟨t.Y,mem_layer.mpr rfl⟩)
  rw [layerMean,div_le_iff₀ pos,mul_comm _ ((layer I (ones t.Y)).card:ℝ)]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

/-- Theorem 3's first leading coefficient on the actual middle layer.
The additive term is explicit and no large-dimension threshold is needed. -/
theorem one_mean {f : Word I → Bool} {r : ℕ} (band : Band f r 0)
    (size : Fintype.card I = 2*r) :
    layerMean r (fun s => (deficit f s : ℝ)) ≤
      √(π/2) * √((r:ℝ)+1) + 4*(1 + log r) := by
  obtain ⟨S,t,wt,_,sizes,bill⟩ := paired_bill band size
  have charged : layerMean r (fun s => (deficit f s : ℝ)) ≤
      ∑ i, layerMean (ones S) (t i).charge := by
    conv_lhs => rw [← wt]
    unfold layerMean
    rw [← sum_div,sum_comm (s := univ)]
    exact div_le_div_of_nonneg_right (sum_le_sum bill) (by positivity)
  let A := √(((r+1:ℕ):ℝ)/(2*π))
  have factor : A*π = √(π/2) * √((r:ℝ)+1) := by
    unfold A
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
    push_cast; field_simp
  refine charged.trans ?_
  calc
    _ ≤ ∑ i ∈ range r, (A * (√(((i+1:ℕ):ℝ)*(r-i:ℕ)))⁻¹ +
          2*(1/((i+1:ℕ):ℝ) + 1/((r-i:ℕ):ℝ))) := by
      rw [Finset.sum_range]
      refine sum_le_sum fun i _ => ?_
      obtain ⟨q,l⟩ := sizes i
      have right : (t i).k < (t i).q := (t i).right
      have k : (t i).k = i.val+1 := by omega
      have b := half_turn (t i).toTurn
      rw [l,k,q] at b
      exact b
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← factor]
      exact add_le_add (mul_le_mul_of_nonneg_left (Split.sharp_sum r) (sqrt_nonneg _))
        (Split.rounding_sum r)

end
end GeodesicConsensus.Reference
