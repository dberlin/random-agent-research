module
public import GuardCertifiedBank

@[expose] public section
namespace ThresholdCounting.Gcost.CertifiedRows
open Finset Counted Guard7 ProjectionGuard ProjectionGuard.GuardPanel ProductPanel
open scoped Classical
noncomputable section

/-- Five projections from the H-cell bank per input read. Per family:
    one size scan, one root call, at most 4v prefix calls and one answer
    evaluation per round, exactly as in `Families.clist_cost`. Within each
    such operation the five dictionaries are retained locally. -/
def outer (H v m : ℕ) := 5*H*H*(2+m*(4*v+1))

lemma outer_cost {T H X v m : ℕ} (big : 2 ≤ T) (h : H ≤ T) (x : X ≤ T) (n : v ≤ T)
    (rounds : m ≤ T^10) :
    H*(7*H+X^12+1) + outer H v m ≤ T^30 := by
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le h
  have := pw_of_le x
  have := pw_of_le n
  have := pw_of_pow rounds
  unfold outer
  exact Pw.bound1 T _ big (by decide)

private lemma widen_product {H X m p : ℕ} (hh : 1 ≤ H) (hx : 1 ≤ X)
    (hm : 30 ≤ m) (hp : 30 ≤ p) : (H*X)^30 ≤ H^m * X^p := by
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hh hm) (Nat.pow_le_pow_right hx hp)

lemma total_cost {H X d A B C Z : ℕ} (big : 2 ≤ X) (hh : 1 ≤ H) (joint : Z ≤ X^14)
    (extra : A + B ≤ (H*X)^30) (steps : C ≤ H^650 * Z^(familyExponent*2^d)) :
    A + B + C ≤ H^650 * X^((15*familyExponent)*2^d) := by
  let p := familyExponent*2^d
  have hp : 30 ≤ p := (show 30 ≤ familyExponent by decide).trans
    (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
  have pre : A + B ≤ H^650 * X^(14*p) :=
    extra.trans (widen_product (m := 650) (p := 14*p) hh (by omega) (by decide) (by omega))
  have core : C ≤ H^650 * X^(14*p) := by
    rw [pow_mul]
    exact steps.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left joint p))
  refine (Nat.add_le_add pre core).trans ?_
  rw [← mul_two,mul_assoc (H^650),Nat.mul_assoc 15]
  refine Nat.mul_le_mul_left _ ?_
  change X^(14*p) * 2 ≤ X^(15*p)
  rw [show 15*p = 14*p+p by omega,pow_add]
  exact Nat.mul_le_mul_left _ (big.trans (Nat.le_self_pow (by omega) _))

variable {F J : Type} [Fintype F] [Fintype J] [DecidableEq F] [DecidableEq J]
  {I K : F → Type} [∀ f, Fintype (I f)] [∀ f, Fintype (K f)]
  [∀ f, DecidableEq (I f)] [∀ f, DecidableEq (K f)]
  (L E : ∀ f, I f → J → ℚ) (θ : ∀ f, I f → ℚ) (β : ∀ f, K f → I f → ℚ) (τ : ∀ f, K f → ℚ)
  (M : ∀ f, I f → ℕ) (N : ∀ f, K f → ℕ) {d : ℕ}
  (hd : ∀ f i, (rowSupport (realRows (E f)) i).card ≤ d) (μ : J → Bool → ℚ) {ε : ℚ} (he : 0 < ε)

/-- The first branch inside familyRun compares the measured maximum
    scaled size with 2^d, independently of the complexity parameters. -/
def consumeBank (p : ∀ f, Packet (I f) J (K f)) (eq : (fun f => (p f).2.1) = fun f => scale (E f) (M f)) :=
  familyRun (fun f => (p f).1) (fun f => (p f).2.1) (fun f => (p f).2.2.1)
    (fun f => (p f).2.2.2.1) (fun f => (p f).2.2.2.2) (d:=d)
    (fun f => by rw [congrFun eq f]; exact sparse (E f) (M f) (hd f)) μ he

def together : Counted (List (J → Bool)) :=
  let p := bank L E θ β τ M N
  let r := consumeBank E M hd μ he p.val (congrArg (fun q f => (q f).2.1) (bank_val L E θ β τ M N))
  ⟨r.val,p.cost + outer (Fintype.card F) (Fintype.card J) r.val.length + r.cost⟩

lemma together_eq :
    let r := familyRun (fun f => scale (L f) (M f)) (fun f => scale (E f) (M f))
      (fun f => offset (θ f) (M f)) (fun f => scale (β f) (N f)) (fun f => offset (τ f) (N f))
      (fun f => sparse (E f) (M f) (hd f)) μ he
    together L E θ β τ M N hd μ he =
      ⟨r.val,(bank L E θ β τ M N).cost + outer (Fintype.card F) (Fintype.card J) r.val.length + r.cost⟩ := by
  simp only [together,bank_val]
  rfl

end
end ThresholdCounting.Gcost.CertifiedRows
