module

public import EntangledProtocol

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled
open Finset
open scoped Matrix Classical
variable {A B X Y : Type} [Fintype A] [Fintype B]

/-- The designated output party reads a binary partition of its basis.
    A local isometry, including an arbitrary basis change, may precede it. -/
def observe (a : A → Bool) (v : Matrix A B ℂ) :=
  ∑ i, ∑ j, if a i then Complex.normSq (v i j) else 0

def sign (a : A → Bool) : Matrix A A ℂ :=
  Matrix.diagonal (fun i => if a i then 1 else -1)

lemma sign_short (a : A → Bool) : Short (sign a) := by
  intro T _ v
  rw [mass_eq,mass_eq]
  apply le_of_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sign,Matrix.diagonal_mul]
  cases a i <;> simp

lemma observe_range (a : A → Bool) {v : Matrix A B ℂ} (unit : mass v = 1) :
    0 ≤ observe a v ∧ observe a v ≤ 1 := by
  constructor
  · refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    split
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  · rw [← unit,mass_eq]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · exact le_rfl
    · exact Complex.normSq_nonneg _

lemma observe_pair (a : A → Bool) {v : Matrix A B ℂ} (unit : mass v = 1) :
    2 * observe a v - 1 = pair v (sign a * v) := by
  rw [← unit,mass_eq]
  simp only [observe,mul_sum,← sum_sub_distrib,pair,sign,Matrix.diagonal_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases a i <;> simp [Complex.normSq_apply] <;> ring

/-- The reported probability is that of the actual measurement. Neither
    the measured register nor the partition depends on a remote input. -/
def Output (ψ : X → Y → Matrix A B ℂ) (p : X → Y → ℝ) :=
  (∃ a : X → A → Bool, ∀ x y, p x y = observe (a x) (ψ x y)) ∨
  (∃ b : Y → B → Bool, ∀ x y, p x y = observe (b y) (ψ x y)ᵀ)

variable {p : X → Y → ℝ} {ψ : X → Y → Matrix A B ℂ}

lemma Output.range (out : Output ψ p) (unit : ∀ x y, mass (ψ x y) = 1) (x : X) (y : Y) :
    0 ≤ p x y ∧ p x y ≤ 1 := by
  rcases out with ⟨a,e⟩|⟨b,e⟩
  · rw [e]
    exact observe_range _ (unit x y)
  · rw [e]
    exact observe_range _ ((mass_flip _).trans (unit x y))

/-- Insert the ±1 observable on one copy, preserving the entire transcript
    budget. This avoids a triangle inequality loss at zero communication. -/
lemma Output.reflect {C D : Type} [Fintype C] [Fintype D] {v : Matrix C D ℂ} {c : ℕ}
    (out : Output ψ p) (unit : ∀ x y, mass (ψ x y) = 1) (h : Expansion v c ψ) :
    ∃ φ : X → Y → Matrix A B ℂ, Expansion v c φ ∧
      ∀ x y, 2*p x y-1 = pair (ψ x y) (φ x y) := by
  rcases out with ⟨a,e⟩|⟨b,e⟩
  · refine ⟨_,h.left (fun x => sign (a x)) (fun x => sign_short _),fun x y => ?_⟩
    rw [e,observe_pair _ (unit x y)]
  · refine ⟨_,h.right (fun y => sign (b y)) (fun y => sign_short _),fun x y => ?_⟩
    rw [e,observe_pair _ ((mass_flip _).trans (unit x y)),← pair_flip (ψ x y),
      Matrix.transpose_mul,Matrix.transpose_transpose]

end PartialComposition.Pattern.Entangled
