module

public import PlackettHessian

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Real Filter MeasureTheory Set
open scoped Topology
variable {κ : Type} [Fintype κ] [DecidableEq κ] {P : Matrix κ κ ℝ}

lemma line_decay (hp : P.PosDef) (x : κ → ℝ) (i : κ) (hi : x i = 0) (a b : ℝ) :
    Tendsto (fun s => (a+s*b)*bell P (line x i s)) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨c,hc,low⟩ := coercive hp
  let g (s : ℝ) := exp (-(c/2)*s^2)
  have h : Tendsto g (cocompact ℝ) (𝓝 0) := by
    simpa only [rpow_zero,one_mul,g] using
      tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (half_pos hc) 0
  have h' : Tendsto (fun s => |s| * g s) (cocompact ℝ) (𝓝 0) := by
    simpa only [rpow_one,g] using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (half_pos hc) 1
  have ht : Tendsto (fun s => |a| * g s + |b| * (|s| * g s)) (cocompact ℝ) (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (h.const_mul |a|).add (h'.const_mul |b|)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun s => abs_nonneg _) (fun s => ?_) ht
  have he : s^2 ≤ energy (line x i s) := by
    rw [energy_eq]
    simpa [line,hi] using (Finset.single_le_sum (f:=fun j => (line x i s j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hg : bell P (line x i s) ≤ g s := (tail_bound low.self_of_nhds _).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left he (by linarith)))
  rw [Function.comp_apply,abs_mul,abs_of_pos (show 0 < bell P (line x i s) from exp_pos _)]
  refine (mul_le_mul (abs_add_le a (s*b)) hg (exp_pos _).le (by positivity)).trans_eq ?_
  rw [abs_mul]; ring

lemma gradient_decay (hp : P.PosDef) (x : κ → ℝ) (i j : κ) (hi : x i = 0) :
    Tendsto (fun s => gradient P j (line x i s)) (cocompact ℝ) (𝓝 0) := by
  simpa only [gradient,component,neg_mul,neg_zero] using
    (line_decay hp x i hi ((P *ᵥ x) j) (P j i)).neg

lemma bell_decay (hp : P.PosDef) (x : κ → ℝ) (i : κ) (hi : x i = 0) :
    Tendsto (fun s => bell P (line x i s)) (cocompact ℝ) (𝓝 0) := by
  simpa only [mul_zero,add_zero,one_mul] using line_decay hp x i hi 1 0

def gate (b : Bool) (s : ℝ) : ℝ := if b then (if 0 < s then 1 else 0) else 1

def boundary (b : Bool) : ℝ := if b then 1 else 0

lemma flux (b : Bool) {F D : ℝ → ℝ} (diff : ∀ s, HasDerivAt F (D s) s)
    (decay : Tendsto F (cocompact ℝ) (𝓝 0)) (int : Integrable (fun s => gate b s * D s)) :
    (∫ s, gate b s * D s) = -boundary b * F 0 := by
  rw [cocompact_eq_atBot_atTop,tendsto_sup] at decay
  cases b with
  | false =>
    simp only [gate,Bool.false_eq_true,ite_false,one_mul,boundary] at int ⊢
    rw [integral_of_hasDerivAt_of_tendsto diff int decay.1 decay.2]
    ring
  | true =>
    have e : (fun s => gate true s * D s) = (Ioi (0:ℝ)).indicator D := by
      ext s; simp [gate,Set.indicator,ite_mul]
    rw [e,integrable_indicator_iff measurableSet_Ioi] at int
    rw [e,integral_indicator measurableSet_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => diff s) int decay.2]
    simp [boundary]

end PachSelection.Orthant.Flux
