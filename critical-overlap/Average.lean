module
public import Packing

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real
open scoped Classical

variable {n : ℕ} (p : Source n) (m : Mask n)

theorem Transmits.causal {f : Bits n → Bits n} (hf : Transmits f) : Causal f := by
  intro t x y h i hi
  have he := hf i x y (fun j hj => h j (lt_trans (show j.val < i.val from hj) hi))
  rw [h i hi] at he
  cases hy : y i <;> simp [hy] at he <;> exact he

lemma load_exp (x : Bits n) (t : Time n) : load m (mass p) x t = exp (score p m x t) := by
  have hc : cell (mass p) (stamp t) (stamp t x) = prefixMass p x t := by
    rw [cell_eq_prob]; simp_rw [stamp_eq]; exact prob_prefix p t x
  have hp : 0 < prefixMass p x t := prod_pos fun i _ => p.pos i _
  rw [load,hc,score,exp_add,exp_log hp,exp_nat_mul,
    exp_log (by norm_num : (0:ℝ)<2),mul_comm]; rfl

lemma peak_bound (x : Bits n) : (∑ t : Time n, load m (mass p) x t) ≤
    (n+1:ℝ) * exp (peak p m x) := by
  have ht : ∀ t : Time n, load m (mass p) x t ≤ exp (peak p m x) := fun t => by
    rw [load_exp]; exact exp_le_exp.mpr (score_le_peak p m x t)
  simpa [Time] using sum_le_sum (s := univ) (fun t _ => ht t)

variable {I : Type} [Fintype I] (f : I → Bits n → Bits n)

def Collision : Prop := ∀ (a : Mask n) (x y : Bits n),
  (2:ℝ)^a.card * (∑ i : I, if observe a (f i) x = observe a (f i) y then (1:ℝ) else 0) ≤
    (Fintype.card I : ℝ) * ∑ t : Time n, if stamp t x = stamp t y then factor a t else 0

lemma average_cell (h : Collision f) (x : Bits n) :
    (∑ i, cell (mass p) (observe m (f i)) (observe m (f i) x) * (2:ℝ)^m.card) ≤
      (Fintype.card I : ℝ) * ((n+1:ℝ) * exp (peak p m x)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (peak_bound p m x) (Nat.cast_nonneg _))
  simp only [load,cell,sum_filter,mul_sum,sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Time n)))]
  apply sum_le_sum; intro y _
  have hxy := mul_le_mul_of_nonneg_left (h m y x) (mass_pos p y).le
  simp only [mul_sum, mul_ite, ite_mul, mul_zero, zero_mul, mul_one] at hxy ⊢
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hxy

/-- One common averaging distribution over the causal flip tables works for
all reveal masks. This is an upper bound on the average, not on every table. -/
theorem entropy_average (h : Collision f) :
    ∑ i, divergence p m (f i) ≤ (Fintype.card I : ℝ) * (expect p (peak p m) + log (n+1:ℝ)) := by
  have hpoint (x : Bits n) :
      ∑ i, log (cell (mass p) (observe m (f i)) (observe m (f i) x) * (2:ℝ)^m.card) ≤
        (Fintype.card I : ℝ) * (peak p m x + log (n+1:ℝ)) := by
    let B := (n+1:ℝ) * exp (peak p m x)
    let a := fun i => cell (mass p) (observe m (f i)) (observe m (f i) x) * (2:ℝ)^m.card
    have hB : 0 < B := by unfold B; positivity
    have hp (i : I) : 0 < a i := mul_pos (realized_pos p _ _) (by positivity)
    have hg (i : I) : log (a i) ≤ a i / B - 1 + log B := by
      have hi := log_le_sub_one_of_pos (div_pos (hp i) hB)
      rw [log_div (hp i).ne' hB.ne'] at hi; linarith
    have hsum : (∑ i, a i) / B ≤ Fintype.card I := (div_le_iff₀ hB).mpr (average_cell p m f h x)
    have he : log B = peak p m x + log (n+1:ℝ) := by
      unfold B; rw [log_mul (by positivity) (by positivity), log_exp, add_comm]
    apply (sum_le_sum (s := univ) fun i _ => hg i).trans
    simp only [div_eq_mul_inv] at hsum ⊢
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,he]
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
    linarith
  unfold divergence expect
  rw [sum_comm]
  calc
    _ ≤ ∑ x, mass p x * ((Fintype.card I : ℝ) * (peak p m x + log (n+1:ℝ))) := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hpoint x) (mass_pos p x).le
    _ = _ := by
      simp_rw [mul_left_comm (mass p _) (Fintype.card I : ℝ)]
      rw [← mul_sum]
      simp only [mul_add, sum_add_distrib, ← sum_mul, mass_sum, one_mul]

lemma energy_feasible {w : Bits n → ℝ} (hw : feasible p m w) :
    energy m w ≤ (n+1:ℝ) * ∑ x, w x := by
  rw [energy, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h : (∑ t : Time n, load m w x t) ≤ (n+1:ℝ) := by
    simpa [Time] using sum_le_sum (s := univ) fun t _ => hw.2.2 x t
  rw [mul_comm (n+1:ℝ)]; exact mul_le_mul_of_nonneg_left h (hw.1 x)

lemma energy_scale (w : Bits n → ℝ) (a : ℝ) :
    energy m (fun x => a*w x) = a^2 * energy m w := by
  have he (x : Bits n) (t : Time n) :
      load m (fun y => a*w y) x t = a * load m w x t := by
    simp only [load,cell,← mul_sum,mul_left_comm]
  unfold energy
  simp_rw [he, ← mul_sum]
  rw [mul_sum]; refine sum_congr rfl fun _ _ => ?_; ring

end
end CriticalOverlap
