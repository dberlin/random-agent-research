module

public import QueryRegister

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open Finset
open scoped Classical
variable {I Y B : Type} [Fintype I] [Fintype Y] [Fintype B]
  {μ : Cube I → ℝ} {δ : ℝ} (T : Transfer I Y μ δ)

/-- Squared state distance costs at most `(t+1)^2 δ`. Only oracle calls
    increase the bound; in particular there is no gate or space cutoff. -/
theorem progress (hμ : ∀ x, 0 ≤ μ x) (total : ∑ x, μ x = 1) (hd : 0 ≤ δ)
    {ψ : State I B} {t : ℕ} (reach : Reach I B t ψ) :
    energy T.row (diff T ψ) ≤ ((t:ℝ)+1)^2 * δ := by
  induction reach with
  | start a =>
    have e (y : Y) (j : Basis I B) : diff T (fun _ => basisState a) y j = 0 := by
      unfold diff shadow send
      rw [← sum_mul,← Complex.ofReal_sum,T.constant,Complex.ofReal_one,one_mul,sub_self]
    simpa only [energy,mass,e,map_zero,sum_const_zero,mul_zero,Nat.cast_zero,zero_add,one_pow,one_mul]
      using hd
  | gate _ _ unit ih =>
    unfold Unitary at unit
    simpa only [energy,gate_diff,unit] using ih
  | @query t ψ h ih =>
    let r := (t:ℝ)+1
    have rp : 0 < r := by unfold r; positivity
    have step := (next_energy T ψ r).trans (add_le_add
      (mul_le_mul_of_nonneg_left ih (by positivity))
      (mul_le_mul_of_nonneg_left (jump_energy T hμ total hd h) (by positivity)))
    apply le_of_mul_le_mul_left _ rp
    refine step.trans_eq ?_
    rw [Nat.cast_succ]
    unfold r
    ring

omit [Fintype B] in
private lemma single (ψ : State I B) (j : Basis I B) :
    4 * norm T.row (fun y => ψ (T.word y) j) ≤
      20 * norm T.row (fun y => diff T ψ y j) + 5 * norm μ (fun x => ψ x j) := by
  refine le_trans (b:=20 * norm T.row (fun y => diff T ψ y j) +
    5 * norm T.row (fun y => shadow T ψ y j)) ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (T.complex_contract _) (by norm_num)))
  simp only [norm,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have h := complex_add (-(diff T ψ y j)) (shadow T ψ y j) (1/4)
  rw [show -diff T ψ y j + shadow T ψ y j = ψ (T.word y) j by unfold diff; ring,
    Complex.normSq_neg] at h
  linarith only [mul_le_mul_of_nonneg_left h (T.nonneg y)]

private lemma success_sum {X : Type} [Fintype X] (ρ : X → ℝ) (ψ : X → Basis I B → ℂ)
    (color : Basis I B → Bool) (b : Bool) :
    ∑ x, ρ x * probability color (ψ x) b =
      ∑ j ∈ univ.filter (fun j => color j = b), norm ρ (fun x => ψ x j) := by
  simp only [probability,← sum_filter,mul_sum,norm]
  exact sum_comm

lemma success (ψ : State I B) (color : Basis I B → Bool) (b : Bool) :
    4 * (∑ y, T.row y * probability color (ψ (T.word y)) b) ≤
      20 * energy T.row (diff T ψ) + 5 * (∑ x, μ x * probability color (ψ x) b) := by
  rw [success_sum T.row (fun y => ψ (T.word y)),success_sum μ ψ,energy_columns]
  let s := univ.filter fun j => color j = b
  have h := sum_le_sum (s:=s) fun j _ => single T ψ j
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun j _ _ =>
    sum_nonneg fun y _ => mul_nonneg (T.nonneg y) (Complex.normSq_nonneg _)

end PartialComposition.Quantum.Comparison
