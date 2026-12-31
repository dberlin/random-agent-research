module

public import LiftClaims
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Filter
open scoped Classical
variable {I : Type} [Fintype I] {f : Promise (Cube I)} {D a : ℝ}

/-- `a` is fixed independently of all dimensions and communication counts.
    The external protocol inequality is required for the actual bias. -/
def Calibrated (f : Promise (Cube I)) (a L : ℝ) :=
  ∀ (c : ℕ) (p : Alice I (Fin 2) → Bob I (Fin 2) → ℝ),
    Success f p → gamma₂ (bias p) ≤ (2:ℝ)^(a*((c:ℝ)+1)) → L ≤ c

lemma calibrated_of_bounds (h : Bounds f D) (ha : 0 < a) (large : 52*(a+3) ≤ D) :
    Calibrated f a (D/(52*a)) := by
  intro c p hp ls
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (h.2.2.1 a c p hp ls).2 large

lemma rate_threshold {ε A : ℝ} (hi : ε < 1) (pos : 0 < A) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 52*(a+3) ≤ A*(n:ℝ)^(1-ε) := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hi)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (52*(a+3)/A))] with n hn
  exact (div_le_iff₀ pos).mp hn |>.trans_eq (mul_comm _ _)

/-- Uniform implication for both variants of Proposition 12, including
    extra input bits for seeds. Here `n` controls the number and width
    of the terms; the actual input alphabet is `I`, with no padding cost
    hidden in the direct one-way message. -/
theorem logarithmic_lists {ε A : ℝ} (hi : ε < 1) (pos : 0 < A) (c w : ℕ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ (J T : Type) [Fintype J] [Fintype T] (g : Promise (Cube J))
      (F : T → Finset (J × Bool)) (color : T → Bool),
      Fintype.card T ≤ n^c → (∀ t, (F t).card ≤ Nat.clog 2 n * w) →
      (∀ z b, g z = some b → ∃ t, (∀ p ∈ F t, z p.1 = p.2) ∧ color t = b ∧
        ∀ u, (∀ p ∈ F u, z p.1 = p.2) → u = t) → A*(n:ℝ)^(1-ε) ≤ bdeg g →
      Upper g (n^(c+4*w)) ∧ Checks g (Nat.clog 2 n * (c+2*w)) ∧
      Bounds g (A*(n:ℝ)^(1-ε)) ∧ Calibrated g a (A*(n:ℝ)^(1-ε)/(52*a)) := by
  filter_upwards [eventually_ge_atTop 2,rate_threshold hi pos a] with n hn high
  intro J T _ _ g F color count width unique rate
  obtain ⟨u,_,b⟩ := list_bounds F color width unique (by positivity) rate
  have guessed : Fintype.card T * 4^(Nat.clog 2 n*w) ≤ 2^(Nat.clog 2 n * (c+2*w)) := by
    rw [Nat.mul_add,show Nat.clog 2 n * (2*w) = 2*(Nat.clog 2 n*w) by ring,
      pow_add,pow_mul 2 (Nat.clog 2 n) c,pow_mul 2 2,show (2:ℕ)^2 = 4 by decide]
    exact Nat.mul_le_mul_right _ (count.trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) c))
  refine ⟨u.mono ?_,u.checks guessed,b,calibrated_of_bounds b ha high⟩
  have h : (2:ℕ)^Nat.clog 2 n ≤ n^2 := by
    have log_bound : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    refine (Nat.pow_le_pow_right (by decide) log_bound).trans ?_
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) hn
  rw [pow_add,show 4 = 2^2 by decide,← pow_mul,
    show 2*(Nat.clog 2 n*w) = Nat.clog 2 n*(2*w) by ring,pow_mul,
    show 2^2*w = 2*(2*w) by ring,pow_mul n 2]
  exact Nat.mul_le_mul count (Nat.pow_le_pow_left h _)

end PartialComposition.Pattern
