module

public import UnboundedComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty I]

/-- Normalized pairing with a sign word. -/
def corr (u v : I → ℝ) := (∑ i, u i * v i) / Fintype.card I

def word (c : A → Cube I) (a : A) (i : I) := sgn (c a i)

/-- Only codewords are legal. Coherence below one will force uniqueness. -/
def outer (c : A → Cube I) (label : A → Bool) : Promise (Cube I) := fun z =>
  if e : ∃ a, c a = z then some (label e.choose) else none

omit [Nonempty I] in
lemma legal_outer {c : A → Cube I} {label : A → Bool} {z : Cube I} {b : Bool}
    (hz : outer c label z = some b) : ∃ a, c a = z ∧ label a = b := by
  unfold outer at hz
  split at hz
  · rename_i e
    exact ⟨e.choose,e.choose_spec,Option.some.inj hz⟩
  contradiction

omit [Nonempty I] in
lemma on_word {c : A → Cube I} (inj : Function.Injective c) (label : A → Bool) (a : A) :
    outer c label (c a) = some (label a) := by
  have e : ∃ u, c u = c a := ⟨a,rfl⟩
  rw [outer,dite_eq_left e,inj e.choose_spec]

omit [Fintype A] in
lemma diagonal (c : A → Cube I) (a : A) : corr (word c a) (word c a) = 1 := by
  unfold corr word
  simp only [← sq,sgn_sq,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact div_self (by positivity)

omit [Fintype A] in
lemma injective {c : A → Cube I} {δ : ℝ} (small : δ < 1)
    (coh : ∀ a b, a ≠ b → |corr (word c a) (word c b)| ≤ δ) : Function.Injective c := by
  intro a b eq
  by_contra ne
  have e : word c a = word c b := by funext i; simp [word,eq]
  have h := coh a b ne
  rw [e,diagonal,abs_one] at h
  exact small.not_ge h

omit [Fintype A] in
lemma range {c : A → Cube I} (a : A) {t : I → ℝ} (unit : ∀ i, |t i| ≤ 1) :
    |corr (word c a) t| ≤ 1 := by
  rw [corr,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)),div_le_iff₀ (by positivity),one_mul]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i : I, (1:ℝ) := sum_le_sum fun i _ => by rw [abs_mul,word,abs_sgn,one_mul]; exact unit i
    _ = _ := by simp

omit [Fintype A] in
lemma margin {c : A → Cube I} (a : A) {t : I → ℝ} {γ : ℝ}
    (align : ∀ i, γ ≤ word c a i * t i) : γ ≤ corr (word c a) t := by
  rw [corr,le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _i : I, γ := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun i _ => align i

omit [Nonempty I] in
lemma corr_degree {X J : Type} {x : J → X → ℝ} (u : I → ℝ) (t : I → X → ℝ)
    {d : ℕ} (h : ∀ i, Deg x d (t i)) :
    Deg x d (fun z => corr u (fun i => t i z)) :=
  (Deg.sum univ (fun i z => u i * t i z) (fun i _ => (h i).smul _)).div _

end PartialComposition.Unbounded.PromiseCode
