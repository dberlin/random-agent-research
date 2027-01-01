module

public import PromiseCodeError

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty I]

variable {B : Type} [Fintype B] {γ K δ : ℝ} {r L : ℕ}

/-- An affine inner score has to be bounded only on its legal inputs. -/
structure Score (g : Promise (Cube B)) (γ : ℝ) where
  eval : Cube B → ℝ
  degree : Deg (ordinary B).coord 1 eval
  legal : ∀ x s, g x = some s → |eval x| ≤ 1 ∧ γ ≤ sgn s * eval x

omit [Fintype A] [Nonempty I] [Fintype B] [Fintype I] in
lemma block_subst {u : Cube B → ℝ} {d : ℕ} (i : I) (h : Deg (ordinary B).coord d u) :
    Deg (blocks fun _ : I => B).coord d (fun x => u (x i)) := by
  have v := h.subst (y:=(blocks fun _ : I => B).coord) (a:=1) (fun x => x i)
    (fun j => Deg.var (x:=(blocks fun _ : I => B).coord) ⟨i,j⟩)
  rwa [mul_one] at v

omit [Nonempty I] in
theorem cost (c : A → Cube I) (label : A → Bool) (G : Gate γ r L K)
    {g : Promise (Cube B)} (t : Score g γ) :
    Deg (blocks fun _ : I => B).coord (Fintype.card B + L)
      (fun x => test c label G (fun i => PartialComposition.label g (x i)) (fun i => t.eval (x i))) := by
  let X := (blocks fun _ : I => B).coord
  let signs (i : I) (x : I → Cube B) := PartialComposition.label g (x i)
  let scores (i : I) (x : I → Cube B) := t.eval (x i)
  have hd (i : I) : Deg X (Fintype.card B) (signs i) :=
    block_subst i (exactDegree (ordinary B) (PartialComposition.label g))
  have hs (i : I) : Deg X 1 (scores i) := block_subst i t.degree
  let term (a : A) (x : I → Cube B) := sgn (label a) *
    (corr (word c a) (fun i => signs i x) * G.eval (corr (word c a) (fun i => scores i x)))
  have bound (a : A) : Deg X (Fintype.card B + L) (term a) :=
    ((corr_degree (word c a) signs hd).mul (G.degree (corr_degree (word c a) scores hs))).smul (sgn (label a))
  exact Deg.sum univ term (fun a _ => bound a)

theorem compose (c : A → Cube I) (label : A → Bool) (G : Gate γ r L K)
    (coh : ∀ a b, a ≠ b → |corr (word c a) (word c b)| ≤ δ)
    (dn : 0 ≤ δ) (small : δ*K*2 ≤ 1/6)
    (energy : ∀ u : I → ℝ, (∀ i, |u i| ≤ 1) → ∑ b, |corr (word c b) u|^(2*r) ≤ 2)
    {g : Promise (Cube B)} (t : Score g γ) :
    udeg (blocks fun _ : I => B) (composition (outer c label) (fun _ => g)) (1/3) ≤
      Fintype.card B + L := by
  apply udeg_le
  refine ⟨cost c label G t,?_⟩
  intro x b leg
  unfold composition at leg
  split at leg
  · rename_i full
    obtain ⟨a,code,hb⟩ := legal_outer leg
    have fibre (i : I) : g (x i) = some (c a i) := by rw [code]; exact full.choose_spec i
    have eq : (fun i => PartialComposition.label g (x i)) = word c a := by
      funext i
      simp [PartialComposition.label,word,fibre]
    have unit (i : I) := (t.legal _ _ (fibre i)).1
    rw [eq,← hb]
    exact error label G coh dn small a _ unit (fun i => (t.legal _ _ (fibre i)).2) (energy _ unit)
  contradiction

end PartialComposition.Unbounded.PromiseCode
