module

public import DenseHCMean

@[expose] public section

namespace DenseHC.Factor.Sample
open Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A]

theorem variance_sum {f : A → ℝ} (h : mean f = 0) (B : Type) [Fintype B] :
    mean (fun y : B → A => (∑ i, f (y i)) ^ 2) = Nat.card B * mean (fun a => (f a) ^ 2) := by
  have row (i : B) : mean (fun y : B → A => ∑ j, f (y i) * f (y j)) = mean (fun a => (f a) ^ 2) := by
    rw [mean_sum,sum_eq_single i]
    · simp only [pow_two]
      exact sample_mean (fun a => f a * f a) i
    · intro j _ ne; exact centered h ne
    · simp
  have expand (y : B → A) : (∑ i, f (y i)) ^ 2 = ∑ i, ∑ j, f (y i) * f (y j) := by
    rw [pow_two,sum_mul]; simp_rw [mul_sum]
  simp_rw [expand]
  rw [mean_sum]
  simp_rw [row]
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

theorem tails (P : A → Prop) (B : Type) [Fintype B] [Nonempty B] {ε : ℝ} (pos : 0 < ε) :
    mass (fun y : B → A => ε ≤ |mass (fun i => P (y i)) - mass P|) *
      (ε ^ 2 * Nat.card B) ≤ 1 := by
  let f := fun a => ind (P a) - mass P
  have h : mean f = 0 := by
    unfold f; rw [mean_sub,mean_const]; exact sub_self _
  have v : mean (fun a => f a ^ 2) ≤ 1 := by
    refine (mean_mono (g := fun _ => 1) ?_).trans_eq (mean_const _)
    intro a
    have p := (mass_range P).1
    have q := (mass_range P).2
    unfold f
    nlinarith [ind_nonneg (P a),ind_le_one (P a)]
  let E := fun y : B → A => ε ≤ |mass (fun i => P (y i)) - mass P|
  let W := fun y : B → A => (∑ i, f (y i)) ^ 2
  have nb := denominator B
  have lower : (ε * Nat.card B) ^ 2 * mass E ≤ mean W := by
    refine markov W E (fun _ => sq_nonneg _) ?_
    intro y hy
    have e : (∑ i, f (y i)) = (mass (fun i => P (y i)) - mass P) * Nat.card B := by
      unfold f
      rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
        sub_mul,mass_eq (fun i => P (y i)),size_sum,div_mul_cancel₀ _ nb.ne',mul_comm (mass P)]
    unfold W
    rw [e,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ pos.le hy 2).trans_eq (sq_abs _)) (sq_nonneg _)
  unfold W at lower
  rw [variance_sum h] at lower
  apply le_of_mul_le_mul_right _ nb
  change mass E * _ * _ ≤ _
  linarith only [lower,mul_le_mul_of_nonneg_left v nb.le]

private theorem transport_mass {U : Type} {a b : Fintype U} {c : ℝ} {P : U → Prop}
    (h : c * @mass U a P ≤ 1) : c * @mass U b P ≤ 1 := by
  rw [Subsingleton.elim b a]
  exact h

theorem enough_trials {ε C : ℝ} (hp : 0 < ε) (hc : 0 < C) :
    ∃ r : ℕ, 0 < r ∧ ∀ (A : Type) [Fintype A] [Nonempty A] (P : A → Prop),
      C * mass (fun y : Fin r → A => ε ≤ |mass (fun i => P (y i)) - mass P|) ≤ 1 := by
  obtain ⟨r,hr⟩ := exists_nat_gt (C / ε ^ 2)
  have rp : 0 < r := by exact_mod_cast lt_trans (by positivity : 0 < C / ε ^ 2) hr
  refine ⟨r,rp,?_⟩
  intro U _ _ P
  let _ : NeZero r := ⟨rp.ne'⟩
  have le := tails P (Fin r) hp
  rw [Nat.card_eq_fintype_card,Fintype.card_fin,mul_comm] at le
  have bound : C ≤ ε ^ 2 * r := by linarith [(div_lt_iff₀ (sq_pos_of_pos hp)).mp hr]
  refine le_trans (mul_le_mul_of_nonneg_right bound (mass_range _).1) ?_
  exact transport_mass le

theorem count_hit (B : Type) [Fintype B] (P : A → Prop) :
    mass (fun y : B → A => ∃ i, P (y i)) ≤ Nat.card B * mass P := by
  have h : mass (fun y : B → A => ∃ i, P (y i)) ≤
      mean (fun y : B → A => ∑ i, ind (P (y i))) := by
    apply mean_mono
    intro y
    by_cases hit : ∃ i, P (y i)
    · obtain ⟨i,hi⟩ := hit
      exact (ind_mono (q := P (y i)) (fun _ => hi)).trans
        (single_le_sum (fun j _ => ind_nonneg (P (y j))) (mem_univ i))
    · rw [ind,ite_eq_right hit]; exact sum_nonneg (fun _ _ => ind_nonneg _)
  rw [mean_sum] at h
  have e (i : B) : mean (fun y : B → A => ind (P (y i))) = mass P :=
    sample_mean (fun a => ind (P a)) i
  simp_rw [e] at h
  rwa [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at h

end DenseHC.Factor.Sample
