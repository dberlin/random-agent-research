module

public import EntangledLocal

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled
open Finset
open scoped Matrix Classical
variable {A B : Type} [Fintype A] [Fintype B]

/-- Move a qubit from Alice to Bob by changing the partition of the basis.
    This is a coherent relabeling, not a measurement. -/
def wire (v : Matrix (A × Bool) B ℂ) : Matrix A (B × Bool) ℂ :=
  Matrix.of fun i j => v (i,j.2) j.1

lemma wire_mass (v : Matrix (A × Bool) B ℂ) : mass (wire v) = mass v := by
  simp only [mass_eq,wire,Matrix.of_apply,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

def cut (A : Type) (b : Bool) : Matrix A (A × Bool) ℂ :=
  Matrix.of fun i j => if (i,b) = j then 1 else 0

omit [Fintype B] in
lemma cut_mul (b : Bool) (v : Matrix (A × Bool) B ℂ) (i : A) (j : B) :
    (cut A b * v) i j = v (i,b) j := by
  simp [Matrix.mul_apply,cut,ite_mul]

lemma cut_short (A : Type) [Fintype A] (b : Bool) : Short (cut A b) := by
  intro T _ v
  simp only [mass_eq,cut_mul,Fintype.sum_prod_type]
  exact sum_le_sum fun i _ => single_le_sum
    (f:=fun t => ∑ j, Complex.normSq (v (i,t) j))
    (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (mem_univ b)

lemma wire_split (v : Matrix (A × Bool) B ℂ) :
    wire v = ∑ b, cut A b * v * (cut B b)ᴴᵀ := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sum_apply]
  have entry (b : Bool) : (cut A b * v * (cut B b)ᴴᵀ) i j =
      if j.2 = b then v (i,b) j.1 else 0 := by
    rw [Matrix.mul_apply]
    simp only [cut_mul,Matrix.transpose_apply,Matrix.conjTranspose_apply]
    rw [sum_eq_single j.1]
    · by_cases e : j.2 = b
      · simp [cut,Prod.ext_iff,e]
      · simp [cut,Prod.ext_iff,Ne.symm e,e]
    · intro k _ hk
      simp [cut,Prod.ext_iff,hk]
    · exact fun h => (h (mem_univ _)).elim
  simp only [entry,wire,Matrix.of_apply]
  simp

end PartialComposition.Pattern.Entangled
