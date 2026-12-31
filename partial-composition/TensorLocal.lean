module

public import TensorPrice

@[expose] public section
noncomputable section
namespace PartialComposition.TensorUpper
open Finset WeightedRounding
open scoped Classical
variable {G : ℕ} {I : Fin G → Type}

abbrev Box (I : Fin G → Type) := {x : ∀ g, I g → ℝ // ∀ g i, |x g i| ≤ 1}

def coord (g : Fin G) (i : I g) (z : Box I) := z.val g i

def field (g : Fin G) (p : Σ g, I g) : Box I → ℝ :=
  if h : p.1 = g then coord g (h ▸ p.2) else fun _ => 0

lemma field_local (g : Fin G) (i : I g) : field g ⟨g,i⟩ = coord g i := by simp [field]

lemma field_bound (g : Fin G) (i : Σ g, I g) (z : Box I) : |field g i z| ≤ 1 := by
  unfold field
  split
  · exact z.property _ _
  · simp

lemma field_degree (g : Fin G) (i : Σ g, I g) : Deg (coord g) 1 (field g i) := by
  unfold field
  split
  · exact Deg.var _
  · exact Deg.constant _

def slot (g : Fin G) : I g ↪ Σ g, I g := ⟨Sigma.mk g,fun _ _ e => by cases e; rfl⟩

def reserve (g : Fin G) := g.val/8 + 5

def localCharge (h D n : ℕ) (g : Fin G) : ℕ :=
  cost RoundingProfile.offset h * (n + 8*cap D h (reserve g))

def effect (h D : ℕ) (g : Fin G) (s : Finset (I g)) : Box I → ℝ :=
  operator RoundingProfile.offset h (reserve g) D (field g)
    (monomial id (s.map (slot g)))

lemma effect_degree (h D : ℕ) (g : Fin G) (s : Finset (I g)) :
    Deg (coord g) (localCharge h D s.card g) (effect h D g s) := by
  have p := operator_degree RoundingProfile.offset h (reserve g) D (field g) (field_degree g)
    (monomial_form (coord g) id (s.map (slot g)))
  rw [card_map] at p
  refine p.mono ?_
  unfold localCharge
  exact le_of_eq (by ring)

variable [∀ g, Fintype (I g)] {d : ℝ} (w : ∀ g, I g → ℝ)

/-- The same maps apply to every input coefficient array. In particular
    the class cap, not the support of an individual input, sets the filter. -/
theorem operators (hd : 0 < d) (hw : ∀ g i, w g i ≤ d*decay g.val)
    (h : ℕ) (D : Fin G → ℕ) :
    ∃ A : ∀ g, Finset (I g) → MvPolynomial (I g) ℝ, ∀ g s,
      Priced (Sigma.uncurry w) ((localCharge h (D g) s.card g:ℝ)*(d*decay g.val))
        (MvPolynomial.rename (Sigma.mk g) (A g s)) ∧
      ∀ z : Box I, MvPolynomial.eval (z.val g) (A g s) = effect h (D g) g s z := by
  choose A price eval using fun (g : Fin G) (s : Finset (I g)) =>
    realize (w := Sigma.uncurry w) (Sigma.mk g) (mul_nonneg hd.le (decay_pos g.val).le)
      (hw g) (effect_degree h (D g) g s)
  exact ⟨A,fun g s => ⟨price g s,eval g s⟩⟩

end PartialComposition.TensorUpper
