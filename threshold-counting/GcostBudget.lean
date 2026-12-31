module

public import GcostData

@[expose] public section

/-! The input length, the two Theorem 7 bases, and absorption of the sparse keys.
The input does not charge the derived matrix L+E, nor any projection data. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

lemma pw_of_le {a T : ℕ} (h : a ≤ T) : Pw T 1 a 1 0 := ⟨by simpa using h⟩
lemma pw_of_pow {a T n : ℕ} (h : a ≤ T ^ n) : Pw T 1 a n 0 := ⟨by simpa using h⟩

lemma pow_ge {x n : ℕ} (h : 2 ≤ x) (hn : 0 < n) : 2 ≤ x^n :=
  h.trans (Nat.le_self_pow hn.ne' x)

lemma ceil_div_mul {x : ℚ} (a : ℕ) : ⌈(a : ℚ) / x⌉₊ ≤ a * ⌈1/x⌉₊ := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

variable {ι D K : Type} [Fintype ι] [Fintype D]
    [Fintype K] {d : ℕ} {L E : ι → D → ℚ} {θ : ι → ℚ}
    {β : K → ι → ℚ} {τ : K → ℚ} {μ : D → Bool → ℚ} {ε ξ : ℚ} {T : ℕ}

def sourceSize (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (μ : D → Bool → ℚ) (ε : ℚ) :=
  2 + Fintype.card ι + Fintype.card D + Fintype.card K + gdata L E θ +
    (∑ l, (scalarBits (τ l) + ∑ i, scalarBits (β l i))) +
    (∑ j, ∑ b, scalarBits (μ j b)) + scalarBits ε

abbrev widthStar (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ) :=
  star (realRows L) (bits (L + E) θ) (bits β τ)

abbrev termsA (L : ι → D → ℚ) := Fintype.card (Term (realRows L))

def base (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (μ : D → Bool → ℚ) (ε : ℚ) :=
  sourceSize L E θ β τ μ ε + widthStar L E θ β τ + ⌈(termsA L : ℚ)/ε⌉₊

structure Budget (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (μ : D → Bool → ℚ) (ε : ℚ) (T : ℕ) : Prop where
  two : 2 ≤ T
  rows : Fintype.card ι ≤ T
  cols : Fintype.card D ≤ T
  tests : Fintype.card K ≤ T
  patterns : 2 ^ Fintype.card K ≤ T
  a : termsA L ≤ T
  star : widthStar L E θ β τ ≤ T
  gdata_le : gdata L E θ ≤ T
  data : dataBits (L + E) θ β τ ≤ T^10
  weights : ∀ i b, scalarBits (μ i b) ≤ T
  bits : scalarBits ε ≤ T
  prec : ⌈1/ε⌉₊ ≤ T

lemma Budget.labels [DecidableEq K] (h : Budget L E θ β τ μ ε T) :
    Fintype.card (K → Bool) ≤ T := by
  rw [Fintype.card_fun, Fintype.card_bool]
  exact h.patterns

lemma source_data (h : sourceSize L E θ β τ μ ε ≤ T) :
    dataBits (L + E) θ β τ ≤ T^10 := by
  unfold sourceSize at h
  have hT : 2 ≤ T := by omega
  have hg : gdata L E θ ≤ T := by omega
  have hrow : ∀ i, scalarBits (θ i) + ∑ j, scalarBits ((L+E) i j) ≤
      T + Fintype.card D * (2 * (T + T + 1 + 1)) := by
    intro i
    refine Nat.add_le_add ?_ ?_
    · unfold gdata at hg
      have := single_le_sum (f := fun p => scalarBits (θ p)) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    · rw [← card_univ, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun j _ =>
        (((fits_L i j).mono hg).add ((fits_E i j).mono hg)).bits
  have hs := sum_le_card_nsmul univ (fun i => scalarBits (θ i) + ∑ j, scalarBits ((L+E) i j))
    _ (fun i _ => hrow i)
  rw [card_univ, smul_eq_mul] at hs
  unfold dataBits
  refine (Nat.add_le_add hs (show (∑ l, (scalarBits (τ l) + ∑ i, scalarBits (β l i))) ≤ T by omega)).trans ?_
  have : Fact (2 ≤ T) := ⟨hT⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le (le_refl T)
  have := pw_of_le (show Fintype.card D ≤ T by omega)
  have := pw_of_le (show Fintype.card ι ≤ T by omega)
  exact Pw.bound1 T _ hT (by decide)

lemma budget_of_base (he : 0 < ε) (h1 : ε ≤ 1) (h : base L E θ β τ μ ε ≤ T) :
    Budget L E θ β τ μ ε T := by
  have ha : 1 ≤ termsA L := term_pos _
  have ha' : termsA L ≤ ⌈(termsA L : ℚ)/ε⌉₊ := by
    have hq : (termsA L : ℚ) ≤ (termsA L : ℚ)/ε := by
      rw [le_div_iff₀ he]
      exact mul_le_of_le_one_right (by positivity) h1
    exact_mod_cast hq.trans (Nat.le_ceil _)
  have hp := Nat.ceil_mono (div_le_div_of_nonneg_right (show (1 : ℚ) ≤ termsA L by exact_mod_cast ha) he.le)
  have hy : 2 ^ Fintype.card K ≤ widthStar L E θ β τ := by
    exact outputs_le_star ..
  unfold base at h
  have hn : sourceSize L E θ β τ μ ε ≤ T := by omega
  unfold sourceSize at h
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    source_data hn, ?_, by omega, by omega⟩
  intro i b
  have hb := single_le_sum (f := fun b => scalarBits (μ i b)) (fun _ _ => Nat.zero_le _) (mem_univ b)
  have hi := single_le_sum (f := fun i => ∑ b, scalarBits (μ i b)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

lemma key_bound [DecidableEq D] (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d)
    (h : termsA L ≤ T) (z : Term (realRows L)) :
    Fintype.card (SparseKey (realRows E) z.1.val) ≤ T^(2^d) := by
  have hp : 1 ≤ T := (term_pos _).trans_le h
  have hi : 2 ^ z.1.val.card ≤ termsA L := by
    rw [termsA, term_card]
    exact single_le_sum (f := fun I : IndependentSet (realRows L) => 2 ^ I.val.card)
      (fun _ _ => Nat.zero_le _) (mem_univ z.1)
  refine (sparseKey_card_le sparse _).trans ?_
  rw [Nat.mul_comm, pow_mul]
  exact (Nat.pow_le_pow_left (hi.trans h) d).trans (Nat.pow_le_pow_right hp Nat.lt_two_pow_self.le)

omit [Fintype D] in
lemma pin_scalar [DecidableEq D] (ht : 2 ≤ T) (hw : ∀ i b, scalarBits (μ i b) ≤ T)
    (s : Finset D) (x : ↥s → Bool) (i : D) (b : Bool) : scalarBits (pinQ μ s x i b) ≤ T := by
  unfold pinQ
  split
  · split <;> exact ht
  · exact hw _ _

end
end ThresholdCounting.Gcost
