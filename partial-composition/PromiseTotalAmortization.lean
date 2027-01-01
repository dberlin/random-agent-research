module

public import PromiseTotalBlend

@[expose] public section
noncomputable section
namespace PartialComposition.ParityReset
open Finset
open scoped Classical
open Weighted

variable {I : Type} [Fintype I] {M : ℕ}

def k : ℕ := parity_upper.choose

def factor : ℕ := 81*(56700+k)

lemma factor_pos : 0 < factor := by unfold factor; positivity

lemma parity_cost (M : ℕ) (h : Promise (Cube I)) : parallelCost M h ≤ k*M*bdeg h :=
  parity_upper.choose_spec.2 I M h

private lemma cost_true {f : Promise (Cube I)} (pos : ∀ x, f x = some true) : bdeg f = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine minimum (p:=fun _ => 1) ⟨Deg.const _,fun _ => by norm_num,?_⟩
  intro x b e
  rw [show b = true from Option.some.inj (e.symm.trans (pos x))]
  norm_num [sgn]

lemma all_illegal {h : Promise (Cube I)} (noneLegal : ¬ ∃ x b, h x = some b) (M : ℕ) :
    bdeg (total M h) = 0 := by
  have pos (x : Cube (Fin M × I)) : total M h x = some true := by
    by_cases m : 0 < M
    · have e : parallel M h (rows x) = none := by
        apply (invalid_iff ..).mpr
        refine ⟨⟨0,m⟩,?_⟩
        cases eq : h (rows x ⟨0,m⟩) with
        | none => rfl
        | some b => exact (noneLegal ⟨_,_,eq⟩).elim
      simp [total,e]
    have z : M = 0 := Nat.eq_zero_of_not_pos m
    subst M
    rw [total,valid h (rows x) (fun _ => true) (fun i => Fin.elim0 i)]
    simp [parityBit]
  exact cost_true pos

/-- The validity term is charged at its actual bounded degree and at its
own scale. No perfect-correlation assumption, even when h is partial. -/
theorem amortization (M : ℕ) (h : Promise (Cube I)) :
    M*bdeg h ≤ loss*bdeg (total M h) ∧
    (bdeg (total M h):ℝ) ≤ 81*(56700*Real.sqrt M*bdeg (validity h) + (k:ℝ)*M*bdeg h) := by
  refine ⟨lower M h,?_⟩
  by_cases legal : ∃ x b, h x = some b
  · have a : (bdeg (total M h):ℝ) ≤ 81*gateCost M h + 81*parallelCost M h := by
      exact_mod_cast blend_degree M h
    have b : (parallelCost M h:ℝ) ≤ (k:ℝ)*M*bdeg h := by exact_mod_cast parity_cost M h
    linarith only [a,b,gate_bound M legal]
  rw [all_illegal legal,Nat.cast_zero]
  positivity

/-- Sole condition on M used to absorb the validity term. -/
def Enough (M r b : ℕ) := (r:ℝ) ≤ Real.sqrt M*b

def Within (M b a : ℕ) := M*b ≤ loss*a ∧ a ≤ factor*M*b

theorem absorbed (h : Promise (Cube I)) {r : ℕ} (priced : bdeg (validity h) ≤ r)
    (scale : Enough M r (bdeg h)) : Within M (bdeg h) (bdeg (total M h)) := by
  obtain ⟨l,u⟩ := amortization M h
  refine ⟨l,?_⟩
  have a : (bdeg (validity h):ℝ) ≤ Real.sqrt M*bdeg h := (Nat.cast_le.mpr priced).trans scale
  have b := mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg (M:ℝ))
  rw [← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at b
  have cap : (bdeg (total M h):ℝ) ≤ (81*(56700+(k:ℝ)))*M*bdeg h := by linarith only [u,b]
  unfold factor
  exact_mod_cast cap

theorem full_price (h : Promise (Cube I)) (scale : Enough M (Fintype.card I) (bdeg h)) :
    Within M (bdeg h) (bdeg (total M h)) := absorbed h (validity_bound h) scale

end PartialComposition.ParityReset
