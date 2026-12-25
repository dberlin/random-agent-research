module
public import WeightedTests
public import WeightedEnergy
public import WeightedSignal
public import WeightedDegree

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset Port
namespace Delay
variable {I : Type} [Fintype I] (A : Mirror I) (r : I → ℕ) (hr : ∀ i, 0 < r i)
    (t : I → ℝ) (iso : ∀ u v, dot (A u) (A v) = dot u v) (ht : ∀ i, |t i| ≤ 1)

include iso ht in
theorem response_bound (s : Bool) (v : I → ℝ) (j : ℕ) :
    response A r hr t s v j ^ 2 ≤ price r v * (1 - scalar A r hr t j ^ 2) := by
  rw [← eq_sub_of_add_eq' (conservation A r hr t iso j)]
  exact sq_sum_window_le r (fun i k => checkPort s (t i) (v i) (emitted A r hr t i k))
    (fun i k => mass (t i) (emitted A r hr t i k)) (fun i => 2*(v i)^2) j
    (fun i _ => energy_nonneg (ht i) _ _ _ _) (fun _ => by positivity)
    (fun i _ => testLink_sq s (ht i) _ _ _ _ _)

include iso ht in
theorem output_margin {W : ℝ} {T : ℕ} (hW : 0 < W) (hT : 0 < T) (time : 25*W ≤ T)
    (s : Bool) (v : I → ℝ) (eig : A (test s t v) = sgn s • test s t v)
    (hv : price r v ≤ if s then 1/20 else 80*W^2) :
    3/5 ≤ sgn s * (2*(mean T (scalar A r hr t))^2-1) := by
  have bound (j : ℕ) := (response_bound A r hr t iso ht s v j).trans
    (mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr
      ((sq_le_one_iff_abs_le_one _).mpr (scalar_bound A r hr t iso ht j))))
  have step := signal A r hr t iso s v eig
  cases s
  · simp only [sgn, Bool.false_eq_true, ite_false, neg_one_mul] at step bound ⊢
    refine le_neg.mpr (mean_negative_margin (b:=response A r hr t false v) hW time
      (response_zero A r hr t false v) (fun j => (bound j).trans ?_) (fun j => ?_))
    · nlinarith [sq_nonneg (W * scalar A r hr t j)]
    · linarith only [step j]
  · simp only [sgn, ite_true, one_mul] at step bound ⊢
    apply mean_positive_margin hT
    intro j
    have fixed : scalar A r hr t j + response A r hr t true v j = 1 := by
      induction j with
      | zero => rw [response_zero, add_zero]; rfl
      | succ j ih => exact (step j).trans ih
    rw [← eq_sub_of_add_eq' fixed]
    linarith only [bound j]
end Delay

open Delay

/-- A weighted difference identity on the actual input set suffices. In particular
there is no extra degree charge for delays larger than the averaging time. -/
theorem Difference.polynomial {N : ℕ} {Ω : Type} {t : Ω → Fin N → ℝ}
    {g : Promise Ω} {w : Fin N → ℕ} {W : ℝ}
    (h : Difference t g (fun i => (w i : ℝ)) W) (pos : ∀ i, 0 < w i)
    (nn : 0 ≤ W) (unit : ∀ x i, |t x i| ≤ 1) :
    ∃ (d : ℕ) (p : Ω → ℝ), (d : ℝ) ≤ 50*W ∧ Budget w (fun i x => t x i) d p ∧
      (∀ x, |p x| ≤ 1) ∧ ∀ x b, g x = some b → 3/5 ≤ sgn b * p x := by
  obtain ⟨I,inst,π,U,V,hu,hv,eq⟩ := scalarize h
  obtain ⟨B,T,le,hB,hT,time,cost⟩ := cutoff nn
  let r (i : I) := w (π i)
  let a (x : Ω) (i : I) := t x (π i)
  have hr (i) : 0 < r i := pos (π i)
  obtain ⟨A,iso,valid⟩ := tests r a g U V hB (fun x hx => (hu x hx).trans le)
    (fun y hy => (hv y hy).trans le) eq
  refine ⟨2*(T-1), fun x => 2*(mean T (scalar A r hr (a x)))^2-1, cost,
    output_degree A r hr a (fun i => Budget.var (π i)) T, ?_, ?_⟩
  · intro x
    have hm := (sq_le_one_iff_abs_le_one _).mpr (abs_mean_le_one hT
      (scalar_bound A r hr (a x) iso (fun i => unit x (π i))))
    exact abs_le.mpr ⟨by linarith [sq_nonneg (mean T (scalar A r hr (a x)))], by linarith⟩
  · intro x b hx
    obtain ⟨v,eig,hv⟩ := valid x b hx
    exact output_margin A r hr (a x) iso (fun i => unit x (π i)) hB hT time b v eig hv

theorem Budget.toDeg {I J Ω : Type} {w : I → ℕ} {t : I → Ω → ℝ} {x : J → Ω → ℝ}
    {d : ℕ} {p : Ω → ℝ} (h : Budget w t d p) (ht : ∀ i, Deg x (w i) (t i)) : Deg x d p := by
  induction h with
  | const => exact Deg.const _
  | var i => exact ht i
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ le ih => exact ih.mono le

#check response_bound
#print axioms response_bound
#check output_margin
#print axioms output_margin
#check Difference.polynomial
#print axioms Difference.polynomial
#check Budget.toDeg
#print axioms Budget.toDeg
end PartialComposition.Weighted
