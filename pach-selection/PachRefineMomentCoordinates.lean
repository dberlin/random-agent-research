module

public import PachRefineMomentReserve
public import PachRefineMomentSpectral
public import PachBasis

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset
variable {d : ℕ} {B : Fin d → Mat d} {A : Mat d} {c : ℝ} {z : Vec d}

def sorted (h : A.IsHermitian) (i : Fin d) := h.eigenvalues (Tuple.sort h.eigenvalues i)

def coords (h : A.IsHermitian) (B : Fin d → Mat d) : Mat d :=
  Matrix.of fun i j => basisWeights B h.eigenvectorUnitary (Tuple.sort h.eigenvalues i) j

lemma coords_deficient (h : A.IsHermitian) (psd : ∀ i, (B i).PosSemidef)
    (iso : (1-∑ i, B i).PosSemidef) (tr : ∀ i, (B i).trace ≤ 1)
    (deficit : (d:ℝ) - ∑ i, (B i).trace ≤ 1-c) : Deficient (coords h B) c := by
  let U : Mat d := h.eigenvectorUnitary
  have eq : Uᴴ * (∑ i, (0:ℝ) • B i) * U = diagonal (fun _ => 0) := by simp
  obtain ⟨nn,row,col,total,_⟩ := basisWeights_spec psd iso tr
    (Unitary.coe_star_mul_self h.eigenvectorUnitary) (Unitary.coe_mul_star_self h.eigenvectorUnitary) eq
  refine ⟨fun _ _ => nn _ _,fun _ => row _,?_,?_⟩
  · intro j
    exact (Equiv.sum_comp (Tuple.sort h.eigenvalues) (fun i => basisWeights B U i j)).trans_le (col j)
  have mass : (∑ i, ∑ j, coords h B i j) = ∑ i, (B i).trace :=
    (Equiv.sum_comp (Tuple.sort h.eigenvalues) (fun i => ∑ j, basisWeights B U i j)).trans total
  rwa [mass]

lemma coords_cap (h : A.IsHermitian) (dom : (A - ∑ i, z i • B i).PosSemidef) (i : Fin d) :
    ∑ j, coords h B i j*z j ≤ sorted h i := by
  let U : Mat d := h.eigenvectorUnitary
  have eq : Uᴴ * A * U = diagonal h.eigenvalues := by
    have t := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply,RCLike.ofReal_real_eq_id,Function.id_comp] at t
    exact t
  let k := Tuple.sort h.eigenvalues i
  have p := (dom.conjTranspose_mul_mul_same U).diag_nonneg (i := k)
  rw [mul_sub,sub_mul,eq,Matrix.sub_apply,diagonal_apply_eq,sub_nonneg] at p
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul] at p
  exact (sum_congr rfl (fun j _ => mul_comm (coords h B i j) (z j))).le.trans p

lemma Deficient.sorted_positive {p : Equiv.Perm (Fin d) → ℝ} (h : A.IsHermitian)
    (law : PermLaw (coords h B) c p) (cp : 0 < c) (zp : ∀ j, 0 < z j)
    (dom : (A - ∑ j, z j • B j).PosSemidef) (i) : 0 < sorted h i := by
  have hit := weighted_positive law.nn law.mass (fun σ => zp (σ i))
  exact (mul_pos cp hit).trans_le ((law.dom i z (fun j => (zp j).le)).trans (coords_cap h dom i))

lemma log_spectrum (h : A.IsHermitian) (positive : ∀ i, 0 < sorted h i) :
    exp (∑ i, log (sorted h i)) = A.det := by
  rw [exp_sum,h.det_eq_prod_eigenvalues]
  simp_rw [fun i => exp_log (positive i)]
  exact Equiv.prod_comp (Tuple.sort h.eigenvalues) h.eigenvalues

end PachSelection.Refine
