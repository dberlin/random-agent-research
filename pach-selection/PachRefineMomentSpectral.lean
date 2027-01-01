module

public import PachRefineMomentDual

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset
variable {d : ℕ}

structure Chart (C : Mat d) where
  U : Mat d
  e : Vec d
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1
  positive : ∀ i, 0 < e i
  eq : U * diagonal e * Uᴴ = C

namespace Chart
variable {C : Mat d}

def ofPos (pos : C.PosDef) : Chart C := by
  let h := pos.isHermitian
  refine ⟨h.eigenvectorUnitary,h.eigenvalues,Unitary.coe_star_mul_self h.eigenvectorUnitary,
    Unitary.coe_mul_star_self h.eigenvectorUnitary,fun i => pos.eigenvalues_pos i,?_⟩
  have eq := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] at eq
  exact eq.symm

variable (c : Chart C)
def calcOn (f : Vec d) := c.U * diagonal f * c.Uᴴ

lemma psd {f : Vec d} (nn : ∀ i, 0 ≤ f i) : (c.calcOn f).PosSemidef :=
  (posSemidef_diagonal_iff.mpr nn).mul_mul_conjTranspose_same c.U

lemma add (f g : Vec d) : c.calcOn (fun i => f i+g i) = c.calcOn f + c.calcOn g := by
  unfold calcOn
  rw [← diagonal_add f g,mul_add,add_mul]

lemma const (t : ℝ) : c.calcOn (fun _ => t) = t • (1:Mat d) := by
  have eq : diagonal (fun _ : Fin d => t) = t • (1:Mat d) := by
    rw [← diagonal_one,← diagonal_smul]
    congr 1
    ext i; simp
  rw [calcOn,eq,Matrix.mul_smul,Matrix.smul_mul,mul_one,c.right]

lemma one : c.calcOn (fun _ => 1) = 1 := by rw [c.const,one_smul]

lemma order {f g : Vec d} (le : ∀ i, f i ≤ g i) : (c.calcOn g-c.calcOn f).PosSemidef := by
  have p := c.psd (f := fun i => g i-f i) (fun i => sub_nonneg.mpr (le i))
  unfold calcOn at p ⊢
  rwa [← diagonal_sub g f,mul_sub,sub_mul] at p

lemma inverse {f : Vec d} (pos : ∀ i, 0 < f i) :
    c.calcOn f * c.calcOn (fun i => (f i)⁻¹) = 1 := by
  unfold calcOn
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ c.Uᴴ c.U,c.left,mul_one,
    Matrix.mul_assoc c.U,diagonal_mul_diagonal,
    show (fun i => f i*(f i)⁻¹) = fun _ => 1 from funext fun i => mul_inv_cancel₀ (pos i).ne',
    diagonal_one,mul_one,c.right]

lemma inv_eq : C⁻¹ = c.calcOn (fun i => (c.e i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have e : c.calcOn c.e = C := c.eq
  exact (congrArg (· * c.calcOn (fun i => (c.e i)⁻¹)) e.symm).trans (c.inverse c.positive)

end Chart
end PachSelection.Refine
