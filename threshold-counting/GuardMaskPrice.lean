module
public import GuardMaskDictionary
public import GuardDifferenceFamilies

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.CertifiedRows.Dictionary
open Counted Finset Guard7 ProjectionGuard ProjectionGuard.GuardPanel ProductPanel
open scoped Classical

/-- Read the entire input bank once, then retrieve the family's mask
records and join both rosters on each estimator visit. The multiplicity
also covers the two trials on each coordinate of every sampled word. -/
def tariff (H v m data payload joins : ℕ) :=
  data + payload + (2+m*(4*v+1))*(H+joins)

private lemma one_price {X H v s a n m data payload joins : ℕ}
    (big : 2 ≤ X) (hh : H ≤ X) (hv : v ≤ X) (hs : s ≤ X) (ha : a ≤ X)
    (hn : n ≤ X) (hm : m ≤ X^10) (hd : data ≤ X) (hp : payload ≤ X)
    (hj : joins ≤ joinCharge a s v n) : tariff H v m data payload joins ≤ X^60 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hh
  have := pw_of_le hv
  have := pw_of_le hs
  have := pw_of_le ha
  have := pw_of_le hn
  have := pw_of_pow hm
  have := pw_of_le hd
  have := pw_of_le hp
  have visits : joinCharge a s v n ≤ X^20 := by
    unfold joinCharge maskVisit
    exact Pw.bound1 X _ big (by decide)
  have := pw_of_pow (hj.trans visits)
  unfold tariff
  exact Pw.bound1 X _ big (by decide)

variable {F J : Type} [Fintype F] [Fintype J]
  {I K : F → Type} [∀ f, Fintype (I f)] [∀ f, Fintype (K f)]
  (L E : ∀ f, I f → J → ℚ) (θ : ∀ f, I f → ℚ) (β : ∀ f, K f → I f → ℚ) (τ : ∀ f, K f → ℚ)
  (M U : ∀ f, I f → ℕ) (N V : ∀ f, K f → ℕ) (rows : ∀ f, Rows (I f) J)
  (μ : J → Bool → ℚ) (ε : ℚ)

/-- The first summand includes the rational data, all bottom and top
multipliers and final-score bounds, the width product and A/ε. The
second counts the largest actual dictionary, without deduplication. -/
def size := largest L E θ β τ M U N V μ ε + univ.sup fun f => bits (rows f)

variable [∀ f, DecidableEq (I f)]

def scans (m : ℕ) := ∑ f, tariff (Fintype.card F) (Fintype.card J) m
  (input (L f) (E f) (θ f) (β f) (τ f) (M f) (U f) (N f) (V f) μ ε)
  (bits (rows f)) (visits (L f) (rows f) (M f))

theorem scans_price [Nonempty F] (he : 0 < ε) (h1 : ε ≤ 1) (pos : ∀ f i, 0 < M f i)
    {m : ℕ} (len : m = familyLen K ε) :
    scans L E θ β τ M U N V rows μ ε m ≤
      (Fintype.card F*size L E θ β τ M U N V rows μ ε)^61 := by
  let T := size L E θ β τ M U N V rows μ ε
  let X := Fintype.card F*T
  have base : largest L E θ β τ M U N V μ ε ≤ T := Nat.le_add_right _ _
  obtain ⟨g⟩ := ‹Nonempty F›
  have big : 2 ≤ T := (member_paid L E θ β τ M U N V μ ε g).big.trans base
  have hx : T ≤ X := Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hh : Fintype.card F ≤ X := Nat.le_mul_of_pos_right _ (by omega)
  have hm : m ≤ X^10 := len.le.trans ((rounds_bound L E θ β τ M U N V μ he).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ base) _))
  unfold scans
  refine (sum_le_card_nsmul _ _ (X^60) ?_).trans ?_
  · intro f _
    have b := member_paid L E θ β τ M U N V μ ε f
    have keep := (member L E θ β τ M U N V μ ε f).trans (base.trans hx)
    have mask : bits (rows f) ≤ X :=
      (le_sup (f:=fun j => bits (rows j)) (mem_univ f)).trans
        ((Nat.le_add_left _ _).trans hx)
    have count : termsA (L f) ≤ ⌈(termsA (L f) : ℚ)/ε⌉₊ := by
      have le : (termsA (L f) : ℚ) ≤ (termsA (L f) : ℚ)/ε :=
        (le_div_iff₀ he).mpr (mul_le_of_le_one_right (by positivity) h1)
      exact_mod_cast le.trans (Nat.le_ceil ((termsA (L f) : ℚ)/ε))
    exact one_price (big.trans hx) hh (b.cols.trans (base.trans hx))
      (b.rows.trans (base.trans hx)) (count.trans ((Nat.le_add_left _ _).trans keep))
      ((length_le _).trans mask) hm ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans keep))
      mask (visits_le (L f) (rows f) (M f) (pos f))
  · rw [card_univ,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hh).trans_eq (pow_succ' X 60).symm

end ThresholdCounting.Gcost.CertifiedRows.Dictionary
end
