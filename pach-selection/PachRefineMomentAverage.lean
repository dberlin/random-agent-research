module

public import PachRefineMomentDiagonal
public import PachRefineMomentBodies

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Matrix Finset
variable {d : ℕ} {A : Mat d} {H : Fin d → Mat d}

lemma sum_log_lower (hd : 0 < d) (S : Finset (Fin d)) (w : Vec d) (v : Fin d → Vec d)
    (wp : ∀ i, 0 < w i) (mass : ∑ i ∈ S, w i = (d:ℝ))
    (vp : ∀ j i, 0 < v j i) {price : ℝ} (low : ∀ i ∈ S, price ≤ ∑ j, log (v j i)) :
    price ≤ ∑ j, log (∑ i ∈ S, (w i/d)*v j i) := by
  have dp : (0:ℝ) < d := by positivity
  have total : ∑ i ∈ S, w i/d = 1 := by rw [← Finset.sum_div,mass,div_self dp.ne']
  have wn (i) := (div_pos (wp i) dp).le
  have lift (g : Fin d → ℝ) : (∑ i : S, g i) = ∑ i ∈ S, g i := by rw [Finset.sum_coe_sort]
  have t : ∑ i : S, w i/d = 1 := (lift (fun i => w i/d)).trans total
  have each (j) : ∑ i ∈ S, w i/d * log (v j i) ≤ log (∑ i ∈ S, w i/d*v j i) := by
    have h := weighted_log (fun i : S => wn i) t (fun i : S => vp j i) le_rfl
    rw [← lift (fun i => w i/d * log (v j i)),← lift (fun i => w i/d*v j i)]
    exact h
  refine le_trans ?_ (sum_le_sum (s := univ) (fun j _ => each j))
  rw [sum_comm]
  calc
    price = ∑ i ∈ S, w i/d * price := by rw [← sum_mul,total,one_mul]
    _ ≤ _ := sum_le_sum fun i hi => by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (low i hi) (wn i)

lemma coords_trace (h : A.IsHermitian) (H : Fin d → Mat d) (i) :
    ∑ j, coords h H j i = (H i).trace := by
  let U : Mat d := h.eigenvectorUnitary
  have eq : U*Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  refine (Equiv.sum_comp (Tuple.sort h.eigenvalues) (fun j => basisWeights H U j i)).trans ?_
  change (Uᴴ*H i*U).trace = _
  rw [trace_mul_cycle,eq,one_mul]

lemma coords_nn (h : A.IsHermitian) (psd : ∀ i, (H i).PosSemidef) (j i) : 0 ≤ coords h H j i :=
  ((psd i).conjTranspose_mul_mul_same (h.eigenvectorUnitary : Mat d)).diag_nonneg

lemma coords_price (h : A.IsHermitian) (H : Fin d → Mat d) (i) {δ : ℝ}
    (psd : (H i).PosSemidef) (dp : 0 < δ) :
    log (ridge (H i) δ).det ≤ ∑ j, log ((d:ℝ)*coords h H j i+δ^2) := by
  let U : Mat d := h.eigenvectorUnitary
  have hl : Uᴴ*U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hr : U*Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  refine (basis_price (ridge_pos psd dp) hr (Tuple.sort h.eigenvalues)).trans_eq ?_
  refine sum_congr rfl fun j _ => ?_
  simp only [ridge,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,hl,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,coords,
    Matrix.of_apply,basisWeights,U]

lemma Cover.trace {ι : Type*} [Fintype ι] {Q : ι → Mat d} {H : Mat d}
    (cov : Cover Q H) (tr : ∀ j, (Q j).trace ≤ 1) : H.trace ≤ 1 := by
  obtain ⟨p,nn,mass,dom⟩ := cov
  have h := dom.trace_nonneg
  rw [trace_sub,sub_nonneg] at h
  refine h.trans ?_
  simp only [trace_sum,trace_smul,smul_eq_mul]
  exact (sum_le_sum fun i _ => mul_le_of_le_one_right (nn i) (tr i)).trans_eq mass

end PachSelection.Refine
