module

public import PromiseTaylorExpansion
public import PromiseTaylorTail

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseTaylor
open Finset Secret
open scoped Classical

variable {I B : Type} [Fintype I] [Fintype B] {b L j : ℕ} {h : ℝ}

variable {g : I → Promise (Cube B)} (R : ∀ i, Rows (g i) h b)
  {p : (I → Cube B) → ℝ} {f : Promise (Cube I)}

def term (P : (I → Cube B) → ℝ) (S : Finset I) (z : Cube I) :=
  mean (chooseRows (fun i => (R i).φ (z i)) (fun i => (R i).v (z i)) S) P

/-- At every interpolation point on the probability interval, each legal
outer input restricts the entire product to its own true output fibres. -/
theorem on_interval (ap : Close (blocks fun _ : I => B) (composition f g) (1/9) L p)
    {z : Cube I} {s : Bool} (legal : f z = some s) (w : ℝ) (lo : 1 ≤ w)
    (hi : 2*h*(w-1) ≤ 1) :
    |(∑ S ∈ (univ : Finset I).powerset, term R p S z * w^S.card) - sgn s| ≤ 1/9 := by
  unfold term
  rw [expand]
  apply legal_error _ _ (fun i => (R i).positive (z i) w lo hi)
  · intro i
    rw [sum_add_distrib,← mul_sum,(R i).mass,(R i).zero,mul_zero,add_zero]
  intro x supp
  apply ap.2
  refine (Spectral.complete_value f (z:=z) ?_).trans legal
  intro i
  apply (R i).supported
  intro zero
  apply supp i
  rw [zero,(R i).contained _ _ zero,mul_zero,add_zero]

theorem truncation_error (hp : 0 < h)
    (ap : Close (blocks fun _ : I => B) (composition f g) (1/9) L p)
    {z : Cube I} {s : Bool} (legal : f z = some s) (pay : 20*L*Real.sqrt h < (j:ℝ)+1) :
    |(∑ S ∈ (univ : Finset I).powerset.filter (fun S => S.card ≤ j), term R p S z) - sgn s| ≤ 1/3 := by
  have bd (w : ℝ) (lo : 1 ≤ w) (hi : 2*h*(w-1) ≤ 1) :
      |∑ S ∈ (univ : Finset I).powerset, term R p S z * w^S.card| ≤ 10/9 := by
    have a := on_interval R ap legal w lo hi
    have l := abs_sub_le (∑ S ∈ (univ : Finset I).powerset, term R p S z * w^S.card) (sgn s) 0
    rw [sub_zero,sub_zero,abs_sgn] at l
    linarith only [l,a]
  have rest := tail hp (univ : Finset I).powerset (fun S => term R p S z) Finset.card
    (fun S _ large => vanishes (fun i => (R i).φ (z i)) (fun i => (R i).v (z i))
      (fun i => (R i).zero (z i)) S large ap.1) bd pay
  have base : |(∑ S ∈ (univ : Finset I).powerset, term R p S z) - sgn s| ≤ 1/9 := by
    simpa only [one_pow,mul_one] using on_interval R ap legal 1 le_rfl (by simp)
  exact (abs_sub_le _ _ _).trans ((add_le_add rest base).trans (by norm_num))

include R in
theorem extract (hp : 0 < h) (hb : 0 < b)
    (ap : Close (blocks fun _ : I => B) (composition f g) (1/9) L p)
    (pay : 20*L*Real.sqrt h < (j:ℝ)+1) : udeg (ordinary I) f (1/3) ≤ L/b + j := by
  let T := (univ : Finset I).powerset.filter (fun S => S.card ≤ j)
  apply udeg_le (p:=fun z => ∑ S ∈ T, term R p S z)
  refine ⟨Deg.sum T (term R p) ?_,fun z s legal => truncation_error R hp ap legal pay⟩
  intro S hS
  have a := signed_degree hb (fun i => (R i).φ) (fun i => (R i).v) ∅
    (fun i _ => (R i).same) S ap.1
  rw [card_empty,Nat.add_zero] at a
  exact a.mono (Nat.add_le_add_left (mem_filter.mp hS).2 _)

end PartialComposition.Unbounded.PromiseTaylor
