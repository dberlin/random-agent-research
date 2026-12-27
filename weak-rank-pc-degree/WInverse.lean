module

public import WDescent

@[expose] public section

/-! In degree two the coefficients of a static certificate are constants.
Thus every consequence is constant on the fibers of the forward product.
Two matrix-unit assignments separate each entry of the reverse product. -/
namespace WeakRank
open MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def reverseEq (K : Type*) [Field K] (a b : Fin n) : Poly K n n :=
  (∑ i : Fin n, y K a i * x K i b) - C ((1 : Matrix (Fin n) (Fin n) K) a b)

theorem reverse_degree (K : Type*) [Field K] (a b : Fin n) :
    (reverseEq K a b).totalDegree ≤ 2 := by
  refine (totalDegree_sub_C_le _ _).trans (totalDegree_finsetSum_le ?_)
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  simp [x,y]

namespace Inverse

private theorem fiber (hn : 1 ≤ n) {p : Poly K n n}
    (hp : NS (1 : Matrix (Fin n) (Fin n) K) n 2 p) (v w : Var n n → K)
    (h : ∀ i j : Fin n, eval v (gram K n i j) = eval w (gram K n i j)) :
    eval v p = eval w p := by
  obtain ⟨q,hq,rfl⟩ := hp
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro a _
  have hd := Drop.coefficient (d := 0) _ hn a (q a) (hq a)
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
  rw [he,eqn,map_mul,map_mul,eval_C,eval_C,map_sub,map_sub,eval_C,eval_C,h]

/-- X has one all-ones column v; Y has its single unit in row u, column i. -/
private def point (K : Type*) [Field K] (u v i : Fin n) : Var n n → K :=
  Sum.elim (fun a => if a.2 = v then 1 else 0)
    (fun a => if a.1 = u ∧ a.2 = i then 1 else 0)

private theorem forward (u v i j k : Fin n) :
    eval (point K u v i) (gram K n j k) = if v = u ∧ k = i then 1 else 0 := by
  rw [gram,map_sum,Finset.sum_eq_single v]
  · simp [point,x,y]
  · intro l _ hl
    simp [point,x,hl]
  · simp

private theorem reverse (a b u v i : Fin n) :
    eval (point K u v i) (reverseEq K a b) =
      (if a = u ∧ b = v then 1 else 0) - (1 : Matrix (Fin n) (Fin n) K) a b := by
  by_cases h : a = u
  · simp [reverseEq,point,x,y,h]
  · simp [reverseEq,point,x,y,h]

theorem not_static (K : Type*) [Field K] (hn : 2 ≤ n) (a b : Fin n) :
    ¬ NS (1 : Matrix (Fin n) (Fin n) K) n 2 (reverseEq K a b) := by
  intro hp
  by_cases h : a = b
  · subst b
    let _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    obtain ⟨c,hc⟩ := exists_ne a
    have he := fiber (by omega) hp (point K a a a) (point K c c a)
      (fun i j => by simp only [forward])
    simp [reverse,hc.symm] at he
  · have he := fiber (by omega) hp (point K a b a) (point K b a a)
      (fun i j => by simp [forward,h,Ne.symm h])
    simp [reverse,h] at he

end Inverse

theorem inverse_lower_of_rigidity (h : RigidThrough K n n) (hn : 2 ≤ n) (a b : Fin n)
    {D : ℕ} (hp : PC (1 : Matrix (Fin n) (Fin n) K) n D (reverseEq K a b)) : n+2 ≤ D := by
  by_contra! hD
  have hs := (pc_static h (by omega)).mp (hp.mono (show D ≤ n+1 by omega))
  exact Inverse.not_static K hn a b (descend_to h (by decide) (by omega) le_rfl hs
    (reverse_degree K a b))

end
end WeakRank
