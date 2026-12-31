module

public import EntangledMeasure

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled
open Finset
open scoped Matrix
variable {X Y A B C D T : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype T]

def coord (v : Matrix A B ℂ) (k : A × B × Bool) :=
  if k.2.2 then (v k.1 k.2.1).re else (v k.1 k.2.1).im

lemma real_pair (v w : Matrix A B ℂ) : pair v w = ∑ k, coord v k * coord w k := by
  simp only [pair,Fintype.sum_prod_type,Fintype.sum_bool,coord,ite_true,Bool.false_eq_true,ite_false]

lemma row_sq (u : T → Matrix A B ℂ) (h : ∀ t, mass (u t) ≤ 1) :
    (∑ k : T × A × B × Bool, (coord (u k.1) k.2)^2) ≤ (Fintype.card T : ℝ) := by
  rw [Fintype.sum_prod_type]
  have e (t : T) : (∑ k, (coord (u t) k)^2) = mass (u t) := by rw [mass,real_pair]; simp only [sq]
  simp_rw [e]
  exact (sum_le_card_nsmul _ _ (1:ℝ) fun t _ => h t).trans_eq (by simp)

/-- Finite real factorization, whose squared row bounds are independent
    of the dimensions of all shared and private registers. -/
def Rows (c : ℕ) (R : X → Y → ℝ) :=
  ∃ n : ℕ, ∃ (U : Fin n → X → ℝ) (V : Fin n → Y → ℝ),
    (∀ x, ∑ i, (U i x)^2 ≤ (4:ℝ)^c) ∧ (∀ y, ∑ i, (V i y)^2 ≤ (4:ℝ)^c) ∧
    ∀ x y, R x y = ∑ i, U i x * V i y

lemma rows_of_pair {R : X → Y → ℝ} {c : ℕ} (size : Fintype.card T = 4^c)
    (U : T → X → Matrix A B ℂ) (V : T → Y → Matrix A B ℂ)
    (hu : ∀ t x, mass (U t x) ≤ 1) (hv : ∀ t y, mass (V t y) ≤ 1)
    (e : ∀ x y, R x y = ∑ t, pair (U t x) (V t y)) : Rows c R := by
  let b := (Fintype.equivFin (T × A × B × Bool)).symm
  have bound {Z : Type} (w : T → Z → Matrix A B ℂ) (h : ∀ t z, mass (w t z) ≤ 1) (z : Z) :
      (∑ i, (coord (w (b i).1 z) (b i).2)^2) ≤ (4:ℝ)^c := by
    rw [Equiv.sum_comp b (fun k => (coord (w k.1 z) k.2)^2)]
    exact (row_sq (fun t => w t z) (fun t => h t z)).trans_eq (by exact_mod_cast size)
  refine ⟨_,fun i x => coord (U (b i).1 x) (b i).2,fun i y => coord (V (b i).1 y) (b i).2,
    bound U hu,bound V hv,fun x y => ?_⟩
  rw [e,Equiv.sum_comp b (fun k => coord (U k.1 x) k.2 * coord (V k.1 y) k.2),Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => real_pair _ _

variable {v : Matrix A B ℂ} {c : ℕ} {ψ φ : X → Y → Matrix C D ℂ}

theorem Expansion.rows (h : Expansion v c ψ) (k : Expansion v c φ) (unit : mass v = 1) :
    Rows c (fun x y => pair (ψ x y) (φ x y)) := by
  obtain ⟨J,j,m,U,V,hu,hv,e⟩ := h
  obtain ⟨K,k,n,W,Z,hw,hz,f⟩ := k
  refine rows_of_pair (T:=J × K) ?_
    (fun t x => (W t.2 x)ᴴ * (U t.1 x * v))
    (fun t y => (v * (Z t.2 y)ᵀ) * (V t.1 y)ᴴᵀ) ?_ ?_ ?_
  · rw [Fintype.card_prod,m,n,← mul_pow,show (2:ℕ)*2 = 4 by decide]
  · exact fun t x => (Short.adjoint (hw t.2 x) _).trans ((hu t.1 x v).trans_eq unit)
  · exact fun t y => (Short.right (Short.adjoint (hv t.1 y)) _).trans
      ((Short.right (hz t.2 y) v).trans_eq unit)
  · intro x y
    rw [e,f,pair_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [pair_symm,pair_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [pair_symm,separate]

end PartialComposition.Pattern.Entangled
