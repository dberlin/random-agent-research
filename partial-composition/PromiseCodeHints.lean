module

public import PromiseCodePrecision
public import PromiseCodeTensor

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Polynomial
open scoped Classical

/-- Only the hint indexed by the true sign is constrained. The polynomial
computing that sign is priced separately from the two affine hints. -/
structure Hints {B : Type} (g : Promise (Cube B)) (m k q : ℕ) (η : ℝ) where
  score : Cube B → ℝ
  sign : Cube B → ℝ
  hint : Bool → Cube B → ℝ
  score_deg : Deg (ordinary B).coord k score
  sign_deg : Deg (ordinary B).coord q sign
  hint_deg : ∀ s, Deg (ordinary B).coord 1 (hint s)
  legal : ∀ x b, g x = some b → sign x = sgn b ∧ |score x| ≤ 1 ∧
    1/(m:ℝ) ≤ sgn b * score x ∧ |hint b x - score x| ≤ η

variable {B : Type} {g : Promise (Cube B)} {m k q r : ℕ} {η : ℝ}

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty I]

def useHint (H : Hints g m k q η) (c : A → Cube I) (x : I → Cube B) (a : A) :=
  corr (word c a) (fun i => H.hint (c a i) (x i))

omit [Fintype A] in
lemma abs_pair (u : Cube I) (t : I → ℝ) {T : ℝ} (cap : ∀ i, |t i| ≤ T) :
    |corr (fun i => sgn (u i)) t| ≤ T := by
  rw [corr,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)),div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i : I, T := sum_le_sum fun i _ => by rw [abs_mul,abs_sgn,one_mul]; exact cap i
    _ = _ := by simp [mul_comm]

omit [Fintype A] in
theorem true_hint (H : Hints g m k q η) (c : A → Cube I) (x : I → Cube B) (a : A)
    (leg : ∀ i, g (x i) = some (c a i)) :
    |useHint H c x a - corr (word c a) (fun i => H.score (x i))| ≤ η := by
  unfold useHint corr word
  rw [← sub_div,← sum_sub_distrib]
  simp only [← mul_sub]
  exact abs_pair _ _ (fun i => (H.legal _ _ (leg i)).2.2.2)

omit [Fintype A] [Fintype I] [Nonempty I] in
theorem hint_price [Fintype B] (H : Hints g m k q η) (R : ℝ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {A I : Type} [Fintype I] [Nonempty I] (c : A → Cube I)
      (x : I → Cube B) (a : A), |R.eval (useHint H c x a)| ≤ K := by
  let T := ∑ b, ∑ y, |H.hint b y|
  obtain ⟨K,pos,h⟩ := finite_price R T
  refine ⟨K,pos,?_⟩
  intro A I fin inh c x a
  apply h
  unfold useHint word
  apply abs_pair (c a)
  intro i
  exact (single_le_sum (f:=fun y => |H.hint (c a i) y|) (fun _ _ => abs_nonneg _)
    (mem_univ (x i))).trans (single_le_sum (f:=fun b => ∑ y, |H.hint b y|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ _))

def decode (H : Hints g m k q η) (c : A → Cube I) (l : A → Bool) (r : ℕ) (R : ℝ[X])
    (x : I → Cube B) :=
  ∑ a, sgn (l a) * (corr (word c a) (fun i => H.sign (x i)) *
    (corr (word c a) (fun i => H.score (x i))^(2*r) * R.eval (useHint H c x a)))

omit [Nonempty I] in
theorem decode_degree (H : Hints g m k q η) (c : A → Cube I) (l : A → Bool) (r : ℕ) (R : ℝ[X]) :
    Deg (blocks fun _ : I => B).coord (q+(2*r*k+R.natDegree)) (decode H c l r R) := by
  let X := (blocks fun _ : I => B).coord
  let term (a : A) (x : I → Cube B) := sgn (l a) * (corr (word c a) (fun i => H.sign (x i)) *
    (corr (word c a) (fun i => H.score (x i))^(2*r) * R.eval (useHint H c x a)))
  refine Deg.sum (x:=X) (d:=q+(2*r*k+R.natDegree)) univ term ?_
  intro a _
  have e : Deg X 1 (fun x => useHint H c x a) := corr_degree (word c a)
    (fun i (x : I → Cube B) => H.hint (c a i) (x i)) (fun i => block_subst i (H.hint_deg _))
  have t := corr_degree (word c a) (fun i (x : I → Cube B) => H.score (x i))
    (fun i => block_subst i H.score_deg)
  have s := corr_degree (word c a) (fun i (x : I → Cube B) => H.sign (x i))
    (fun i => block_subst i H.sign_deg)
  exact (s.mul ((t.pow (2*r)).mul (Deg.eval_poly R e))).smul (sgn (l a))

end PartialComposition.Unbounded.PromiseCode
