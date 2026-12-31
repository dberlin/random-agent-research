module

public import QuerySupports
public import QueryPairs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Samples
open Finset
open scoped Classical
variable {P A X : Type} [Fintype P] [Fintype A] [Fintype X] {b : ℕ}

def misses (a : X → P → A) (b : ℕ) := failures (fun x i => {a x i}) b

lemma misses_count [Nonempty A] (a : X → P → A) (cap : Fintype.card P ≤ Fintype.card A)
    (hb : b ≤ Fintype.card P) (large : 2 * Fintype.card X ≤ b.factorial) :
    2 * (misses a b).card ≤ Fintype.card (P → A) := by
  have h := failures_bound (p:=fun x i => ({a x i} : Finset A)) (q:=Fintype.card A)
    (fun _ => ⟨1,fun _ => (card_singleton _).le,(mul_one _).le⟩) hb
  have p : 0 < Fintype.card A := Fintype.card_pos
  have small : 2 * Fintype.card X * (Fintype.card P).choose b ≤ (Fintype.card A)^b := by
    refine (Nat.mul_le_mul_right _ large).trans ?_
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left cap _)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos p b)
  rw [Nat.mul_left_comm]
  refine (Nat.mul_le_mul_left 2 h).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ small

lemma few_collisions [Nonempty A] {μ : X → ℝ} (a : X → P → A)
    (nn : ∀ x, 0 ≤ μ x) (unit : ∑ x, μ x = 1) (size : 2048 * Fintype.card P ≤ Fintype.card A)
    {bad : Finset (P → A)} (half : 2*bad.card ≤ Fintype.card (P → A)) :
    ∃ q ∉ bad, 80 * charge μ a q ≤ Fintype.card P := by
  let G := badᶜ
  have room : (Fintype.card (P → A):ℝ) ≤ 2*G.card := by
    exact_mod_cast (show Fintype.card (P → A) ≤ 2*G.card by unfold G; rw [card_compl]; omega)
  have pos : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  have pop : 0 < Fintype.card (P → A) := Fintype.card_pos
  have hit : G.Nonempty := card_pos.mp (by unfold G; rw [card_compl]; omega)
  have lim : 160 * (Fintype.card P:ℝ) ≤ Fintype.card A := by
    exact_mod_cast (show 160 * Fintype.card P ≤ Fintype.card A by omega)
  have upper : 160 * (∑ q, charge μ a q) ≤ (Fintype.card P:ℝ) * Fintype.card (P → A) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [charge_mean μ a nn unit,mul_le_mul_of_nonneg_right lim
      (show 0 ≤ (Fintype.card P:ℝ)*Fintype.card (P → A) by positivity)]
  by_contra! all
  have low : (∑ _q ∈ G, (Fintype.card P:ℝ)) < ∑ q ∈ G, 80 * charge μ a q :=
    sum_lt_sum_of_nonempty hit fun q hq => all q (mem_compl.mp hq)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at low
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ G) (fun q _ _ => charge_nn μ a q nn)
  linarith only [low,le,upper,mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α:=ℝ) (Fintype.card P))]

theorem labels [Nonempty A] {μ : X → ℝ} (a : X → P → A)
    (nn : ∀ x, 0 ≤ μ x) (unit : ∑ x, μ x = 1) (size : 2048 * Fintype.card P ≤ Fintype.card A)
    (hb : b ≤ Fintype.card P) (large : 2 * Fintype.card X ≤ b.factorial) :
    ∃ q : P → A, (∀ x, #{i | q i = a x i} < b) ∧ 80 * charge μ a q ≤ Fintype.card P := by
  obtain ⟨q,hq,small⟩ := few_collisions a nn unit size (misses_count a (by omega) hb large)
  refine ⟨q,fun x => ?_,small⟩
  simpa only [mem_singleton] using avoid (p:=fun x i => ({a x i} : Finset A)) hq x

end PartialComposition.Quantum.Samples
