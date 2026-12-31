module

public import WorstPotential

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Interpolate Finset Real
open scoped Classical
variable {m k : ℕ}

def line (X : Table m k) (S : Finset (Fin m)) : Finset (Fin k) :=
  univ.filter fun j => χ S (X j) = -1

lemma line_single (X : Table m k) (i : Fin m) (j : Fin k) :
    j ∈ line X {i} ↔ X j i = false := by
  cases h : X j i <;> norm_num [line,χ,bit,h,sgn]

lemma char_sum (X : Table m k) (S : Finset (Fin m)) :
    ∑ j, χ S (X j) = (k:ℝ) - 2*(line X S).card := by
  have e (j) : χ S (X j) = 1-2*(if χ S (X j) = -1 then (1:ℝ) else 0) := by
    rcases char_sign S (X j) with h|h <;> norm_num [h]
  rw [sum_congr rfl (fun j _ => e j),sum_sub_distrib,← mul_sum,← sum_filter]
  simp [line]

private lemma limits (X : Table m k) (i : Fin m)
    (h : tilt X {i} (9/500) < 1 ∧ tilt X {i} (-9/500) < 1) :
    381*k ≤ 1000*(line X {i}).card ∧ 1000*(line X {i}).card ≤ 399*k := by
  simp only [tilt,exp_lt_one_iff,char_sum,card_singleton,pow_one,bias] at h
  constructor
  · have l : 381*(k:ℝ) ≤ 1000*(line X {i}).card := by linarith only [h.1]
    exact_mod_cast l
  have u : 1000*((line X {i}).card:ℝ) ≤ 399*k := by linarith only [h.2]
  exact_mod_cast u

private lemma gap (X : Table m k) (S : Finset (Fin m)) (hs : 2 ≤ S.card)
    (h : tilt X S (109/1000) < 1) : 421*k ≤ 1000*(line X S).card := by
  have u : bias^S.card ≤ bias^2 := pow_le_pow_of_le_one (by norm_num [bias]) (by norm_num [bias]) hs
  have a := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) k)
  rw [tilt,exp_lt_one_iff,char_sum] at h
  have l : 421*(k:ℝ) ≤ 1000*(line X S).card := by
    unfold bias at a h
    linarith only [a,h,Nat.cast_nonneg (α:=ℝ) k]
  exact_mod_cast l

theorem window (hm : 65536 ≤ m) (hk : 128*m ≤ k) :
    ∃ X : Table m k, (∀ i, 381*k ≤ 1000*(line X {i}).card ∧ 1000*(line X {i}).card ≤ 399*k) ∧
      ∀ S, 2 ≤ S.card → 421*k ≤ 1000*(line X S).card := by
  obtain ⟨X,s,t⟩ := sample hm hk
  exact ⟨X,fun i => limits X i (s i),fun S hs => gap X S hs (t S)⟩

end PartialComposition.Secret.Linear.Worst
