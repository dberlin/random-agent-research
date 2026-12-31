module
public import GuardMaskCalls
public import GuardMaskResponse

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.CertifiedRows.Generated
open Finset Counted ProjectionGuard ProjectionGuard.GuardPanel
open scoped Classical

def allowance (H X u r d : ℕ) := H^u * X^(r*2^d)

private lemma volume {X H m v : ℕ} (big : 2 ≤ X) (hh : H ≤ X) (hv : v ≤ X)
    (hm : m ≤ X^10) : (2+m*(4*v+1))*(H*(2*X)) ≤ X^128 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl X)
  have := pw_of_le hh
  have := pw_of_le hv
  have := pw_of_pow hm
  exact Pw.bound1 X _ big (by decide)

lemma assemble {X H s m p a u r d e : ℕ} (big : 2 ≤ X) (hh : 1 ≤ H)
    (setup : s ≤ allowance H X u r d) (work : m ≤ (H*X)^128 * allowance H X u r d)
    (publish : p ≤ H^e * X^(a*2^d)) :
    s + m + p ≤ allowance H X (128+u+e) (128+r+a+2) d := by
  let A := H^(128+u+e)
  let B := X^((128+r+a)*2^d)
  have xp : 1 ≤ X := by omega
  have dp : 1 ≤ 2^d := Nat.one_le_two_pow
  have w : (H*X)^128 * allowance H X u r d ≤ A*B := by
    rw [allowance,mul_pow,mul_mul_mul_comm,← pow_add,← pow_add]
    refine Nat.mul_le_mul (Nat.pow_le_pow_right hh (Nat.le_add_right _ _))
      (Nat.pow_le_pow_right xp ?_)
    rw [add_mul,add_mul]
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ dp) _).trans (Nat.le_add_right _ _)
  have hs := setup.trans ((Nat.le_mul_of_pos_left _
    (pow_pos (Nat.mul_pos hh xp) 128)).trans w)
  have hp : p ≤ A*B := publish.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right hh (Nat.le_add_left _ _))
    (Nat.pow_le_pow_right xp (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))
  refine (Nat.add_le_add (Nat.add_le_add hs (work.trans w)) hp).trans ?_
  have step : 3 ≤ X^(2*2^d) := by
    have sq : 2^2 ≤ X^(2*2^d) := (Nat.pow_le_pow_left big 2).trans
      (Nat.pow_le_pow_right xp (Nat.le_mul_of_pos_right _ dp))
    exact (by decide : 3 ≤ 2^2).trans sq
  rw [allowance,add_mul (128+r+a) 2,pow_add X]
  change A*B + A*B + A*B ≤ A*(B*X^(2*2^d))
  rw [← mul_assoc]
  exact (show A*B + A*B + A*B ≤ A*B*3 by omega).trans (Nat.mul_le_mul_left _ step)

variable {F J : Type} [Fintype F] [Fintype J]
  {I K : F → Type} [∀ f, Fintype (I f)] [∀ f, Fintype (K f)] [∀ f, DecidableEq (I f)]
  (L E : ∀ f, I f → J → ℚ) (θ : ∀ f, I f → ℚ) (β : ∀ f, K f → I f → ℚ) (τ : ∀ f, K f → ℚ)
  (M U : ∀ f, I f → ℕ) (N V : ∀ f, K f → ℕ)
  (get : ∀ f, Finset (I f) → Counted (Finset J))
  (μ : J → Bool → ℚ) {ε : ℚ} (he : 0 < ε)

/-- The two setup visits plus both trials in every sample prefix, with
the same multiplicity as for literal dictionaries. -/
def overhead (m : ℕ) := (2+m*(4*Fintype.card J+1)) * ∑ f, pass (L f) (M f) (get f)

include he in
theorem overhead_bound [Nonempty F] (one : ε ≤ 1) (pos : ∀ f i, 0 < M f i)
    {m t : ℕ} (len : m = familyLen K ε)
    (bound : ∀ f, ∀ s : IndependentSet (realRows (L f)), (get f s.val).cost ≤ t) :
    overhead L M get m ≤ (Fintype.card F*largest L E θ β τ M U N V μ ε)^128 * t := by
  let X := largest L E θ β τ M U N V μ ε
  let H := Fintype.card F
  obtain ⟨i⟩ := ‹Nonempty F›
  have data := member_paid L E θ β τ M U N V μ ε i
  have xx : X ≤ H*X := Nat.le_mul_of_pos_left _ Fintype.card_pos
  have len' := len.le.trans (rounds_bound L E θ β τ M U N V μ he)
  have hx : 0 < X := lt_of_lt_of_le (by decide) data.big
  have lim := volume (data.big.trans xx) (Nat.le_mul_of_pos_right H hx)
    (data.cols.trans xx) len'
  have total : (∑ f, pass (L f) (M f) (get f)) ≤ H*(2*(H*X))*t := by
    rw [mul_assoc H (2*(H*X)) t]
    have step (f) : termsA (L f) ≤ X := by
      have h : (termsA (L f) : ℚ) ≤ (termsA (L f) : ℚ)/ε :=
        (le_div_iff₀ he).mpr (mul_le_of_le_one_right (by positivity) one)
      have ceil : termsA (L f) ≤ ⌈(termsA (L f) : ℚ)/ε⌉₊ := by
        exact_mod_cast h.trans (Nat.le_ceil _)
      exact ceil.trans ((Nat.le_add_left _ _).trans (member L E θ β τ M U N V μ ε f))
    have sum := sum_le_card_nsmul univ (fun f => pass (L f) (M f) (get f)) (2*(H*X)*t)
      (fun f _ => (pass_bound (M f) (pos f) (bound f)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((step f).trans xx))))
    rwa [card_univ,smul_eq_mul] at sum
  unfold overhead
  refine (Nat.mul_le_mul_left _ total).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ lim

end ThresholdCounting.Gcost.CertifiedRows.Generated
end
