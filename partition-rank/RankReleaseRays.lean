module

public import RankReleaseStep
public import RankReleasePrice

@[expose] public section
noncomputable section
namespace PartitionRank.Release.Site
open Classical Finset Chart Cube GraphWitness MvPolynomial

variable {k : ℕ} {E J X F : Type*} [Field F] [Fintype X] [Fintype J]
  {l r : E → Axis k} {D : Finset X} {i : Fin k} {S : System k J X F}
  (G : Site S l r D i) {s : Finset (Fin k)}

def along (s : Finset (Fin k)) (z : Fin k → X → F) (t : Finset (↥s)) :=
  ray (fun j : ↥s => z j) t

omit [Fintype X] in
theorem affine_degree (a z : Fin k → X → F) (t : Finset (↥s)) (j : Fin k) (b : X) :
    (along s z t (affine s a j b)).natDegree ≤ 1 := by
  have e : (along s z t (C (a j b))).natDegree = 0 := by simp [along,ray]
  rw [affine,map_add]
  apply (Polynomial.natDegree_add_le _ _).trans
  refine max_le ?_ (by rw [e]; decide)
  by_cases h : j ∈ s
  · by_cases m : (⟨j,h⟩ : ↥s) ∈ t <;> simp [along,ray,h,m]
    exact Polynomial.natDegree_mul_le.trans (by simp)
  · simp [h]

theorem matrix_degree (hs : Focus S (insert i s)) (z : Fin k → X → F)
    (t : Finset (↥s)) (j : J) (b : X) :
    (along s z t (G.matrix s j b)).natDegree ≤ Fintype.card (↥s) := by
  simp only [matrix,Matrix.of_apply,System.M]
  split
  · rw [map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro y _; split
    · rw [map_mul,map_prod]
      apply Polynomial.natDegree_mul_le.trans
      have e : along s z t (C (S.a j y)) = Polynomial.C (S.a j y) := by simp [along,ray]
      rw [e,Polynomial.natDegree_C,zero_add]
      apply (Polynomial.natDegree_prod_le _ _).trans
      apply (sum_le_sum (fun u _ => affine_degree G.a z t u (y u))).trans
      simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,Fintype.card_coe]
      apply card_le_card
      intro u hu
      exact (mem_insert.mp (hs j (mem_erase.mp hu).2)).resolve_left (mem_erase.mp hu).1
    · simp
  · simp

omit [Fintype J] in
theorem form_degree (a z : Fin k → X → F) (T : Tensor k X F) (t : Finset (↥s)) (x : Axis k → X) :
    (along s z t (form s T a x)).natDegree ≤ Fintype.card (↥s) := by
  rw [form,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro w _
  rw [map_mul,map_prod]
  apply Polynomial.natDegree_mul_le.trans
  have e (c : F) : along s z t (C c) = Polynomial.C c := by simp [along,ray]
  rw [e,Polynomial.natDegree_C,zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  simpa using sum_le_sum (s := (univ : Finset (↥s))) (fun j _ => affine_degree a z t j (w j))

theorem affine_eval (z : Fin k → X → F) (t : Finset (↥s)) (u : F) (j : Fin k) (b : X) :
    (along s z t (affine s G.a j b)).eval u = G.blend s z t u j b := by
  by_cases h : j ∈ s
  · by_cases m : (⟨j,h⟩ : ↥s) ∈ t <;> simp [along,ray,affine,blend,h,m]
    rw [mul_comm]
  · simp [along,ray,affine,blend,h]

theorem matrix_eval (z : Fin k → X → F) (t : Finset (↥s)) (u : F) (j : J) (b : X) :
    (along s z t (G.matrix s j b)).eval u = S.M (RingHom.id F) (G.blend s z t u) i j b := by
  have e (c : F) : along s z t (C c) = Polynomial.C c := by simp [along,ray]
  simp only [matrix,Matrix.of_apply,System.M,apply_ite (along s z t),map_sum,map_mul,map_prod,
    map_zero,e,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_prod,
    Polynomial.eval_C,Polynomial.eval_zero,apply_ite (Polynomial.eval u),G.affine_eval,RingHom.id_apply]

theorem form_eval (T : Tensor k X F) (z : Fin k → X → F) (t : Finset (↥s)) (u : F) (x : Axis k → X) :
    (along s z t (form s T G.a x)).eval u = part s T (G.blend s z t u) x := by
  have e (c : F) : along s z t (C c) = Polynomial.C c := by simp [along,ray]
  simp only [form,part,map_sum,map_mul,map_prod,e,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_prod,Polynomial.eval_C,G.affine_eval]

end PartitionRank.Release.Site
end
