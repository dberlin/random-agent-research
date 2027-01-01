module

public import PromiseAnnulusWindow

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

inductive Band (b : ℕ) : (ℝ → ℂ) → Prop where
  | basic (k : ℤ) (h : |k| ≤ b) : Band b (wave k)
  | zero : Band b (fun _ => 0)
  | add {f g} : Band b f → Band b g → Band b (fun x => f x + g x)
  | scale (c : ℂ) {f} : Band b f → Band b (fun x => c * f x)

namespace Band
variable {b c : ℕ} {f g : ℝ → ℂ}

lemma one : Band 0 (fun _ => 1) := by
  have e : wave 0 = fun _ => 1 := by funext x; simp [wave]
  rw [← e]
  exact basic 0 (by simp)

lemma translate (k : ℤ) (hk : |k| ≤ b) (h : Band c f) :
    Band (b+c) (fun x => wave k x * f x) := by
  induction h with
  | basic j hj =>
    simp only [← wave_add]
    exact basic _ ((abs_add_le ..).trans (by omega))
  | zero => simp only [mul_zero]; exact zero
  | add _ _ h₁ h₂ => simp only [mul_add]; exact add h₁ h₂
  | scale a _ ih => simp only [mul_left_comm (wave k _) a]; exact scale _ ih

lemma mul (hf : Band b f) (hg : Band c g) : Band (b+c) (fun x => f x*g x) := by
  induction hf with
  | basic k h => exact translate k h hg
  | zero => simp only [zero_mul]; exact zero
  | add _ _ h₁ h₂ => simp only [add_mul]; exact add h₁ h₂
  | scale a _ ih => simp only [mul_assoc]; exact scale a ih

lemma pow (h : Band b f) (k : ℕ) : Band (b*k) (fun x => f x ^ k) := by
  induction k with
  | zero => simp only [Nat.mul_zero,pow_zero]; exact one
  | succ k ih => simp only [Nat.mul_succ,pow_succ]; exact ih.mul h

lemma sum {I : Type} (s : Finset I) (u : I → ℝ → ℂ) (h : ∀ i ∈ s, Band b (u i)) :
    Band b (fun x => ∑ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add (h i (mem_insert_self ..)) (ih fun j hj => h _ (mem_insert_of_mem hj))

lemma prod {I : Type} (s : Finset I) (d : I → ℕ) (u : I → ℝ → ℂ) (h : ∀ i, Band (d i) (u i)) :
    Band (∑ i ∈ s, d i) (fun x => ∏ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact one
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact (h i).mul ih

lemma reproduce {L N : ℕ} (p : 0 < L) (size : 6*L ≤ N) (h : Band b f) (low : b ≤ 2*L) :
    ∑ j ∈ Finset.range N, window N L j * f (angle N j) = f 0 := by
  induction h with
  | basic k hk =>
    rw [window_sample (by omega) (by omega),flat p (by omega)]
    simp [wave]
  | zero => simp
  | add _ _ h₁ h₂ => simp only [mul_add,sum_add_distrib,h₁,h₂]
  | scale a _ ih =>
    simp only [mul_left_comm (window N L _) a,← mul_sum,ih]

end Band

end PartialComposition.PromiseGuard.Annulus
