module

public import AtomHeight

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms.Schedule
open Exec

def exponent (s i : ℕ) := (window s ^ 2 + 64^i - 1) / 64^i

def quota (s i : ℕ) := s / 2^exponent s i

def atoms (s : ℕ) := quota s 0

def rounded (s : ℕ) := 2^(Nat.log 2 s / (10*height s))

lemma quota_zero (s : ℕ) : atoms s = s / 2^(window s ^ 2) := by simp [atoms,quota,exponent]

lemma fits (s : ℕ) : atoms s ≤ s := Nat.div_le_self _ _

lemma arity_fit {s : ℕ} (large : 32 ≤ window s) : arity s ≤ 2*window s :=
  Nat.mul_le_mul_left _ (width_limit large)

variable {X : Type} {Γ : X → Env} {s i v : X → ℕ}

lemma divide_power (hs : N Γ s) (hi : N Γ i) : N Γ (fun x => s x / 2^i x) := by
  refine (hs.div (hi.pow2 (hs.add (N.const 1)))).congr fun x => ?_
  rcases le_total (2^i x) (s x+1) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,Nat.div_eq_of_lt (Nat.lt_succ_self _),Nat.div_eq_of_lt h]

lemma quota_code (hs : N Γ s) (hi : N Γ i) (large : ∀ x, 32 ≤ window (s x))
    (le : ∀ x, i x ≤ early (s x)) : N Γ (fun x => quota (s x) (i x)) := by
  have b := (window_code hs).pow 2
  have a : N Γ (fun x => 64^i x) := by
    refine (((N.const 6).mul hi).pow2 b).congr fun x => ?_
    rw [pow_mul]
    exact min_eq_left ((Nat.pow_le_pow_right (by decide : 0 < 64) (le x)).trans (early_power (large x)))
  exact divide_power hs (((b.add a).sub (N.const 1)).div a)

lemma atoms_code (hs : N Γ s) : N Γ (fun x => atoms (s x)) :=
  (divide_power hs ((window_code hs).pow 2)).congr fun _ => (quota_zero _).symm

lemma rounded_code (hs : N Γ s) (pos : ∀ x, s x ≠ 0) : N Γ (fun x => rounded (s x)) := by
  have e := ((N.const 2).log hs).div ((N.const 10).mul (height_code hs))
  exact (e.pow2 hs).congr fun x => min_eq_left ((Nat.pow_le_pow_right (by decide)
    (Nat.div_le_self _ _)).trans (Nat.pow_log_le_self 2 (pos x)))

lemma masks_code (hs : N Γ s) (hv : N Γ v) (large : ∀ x, 32 ≤ window (s x))
    (le : ∀ x, v x ≤ s x) : N Γ (fun x => 2^second (v x) (arity (s x))) :=
  scan_code hs hv (arity_code hs large) large le (fun x => arity_fit (large x))

end Multi.UnorderedGap.Atoms.Schedule
