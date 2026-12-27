import LevelOne

/-!
# Affine substitution in binary polynomials (for Theorems 10–12)

`lin b y = ∑ j, y j • b j` is the linear map `𝔽₂^l → 𝔽₂^n` with columns `b j`.
`affine_subst`: for a binary polynomial `p` in `n` variables, a point `z` and columns `b`, there is
a polynomial `q` in `l` variables, of total degree at most that of `p`, with
`eval y q = eval (z + lin b y) p`.  This is the statement "the binary degree stays at most `D`
under an affine parametrization" used in the proof of Theorem 10.
-/

namespace AffineCoverRank.Dim
open Finset MvPolynomial
noncomputable section
variable {n l : ℕ}

/-- The linear map `y ↦ ∑ j, y j • b j` from the cube of dimension `l`. -/
def lin (b : Fin l → Cube n) (y : Cube l) : Cube n := ∑ j, y j • b j

lemma lin_add (b : Fin l → Cube n) (y w : Cube l) : lin b (y + w) = lin b y + lin b w := by
  simp [lin, add_smul, sum_add_distrib]

lemma lin_zero (b : Fin l → Cube n) : lin b 0 = 0 := by simp [lin]

lemma lin_apply (b : Fin l → Cube n) (y : Cube l) (k : Fin n) :
    lin b y k = ∑ j, y j * b j k := by
  simp [lin, Finset.sum_apply]

lemma dot_lin (u : Cube n) (b : Fin l → Cube n) (y : Cube l) :
    dot u (lin b y) = ∑ j, y j * dot u (b j) := by
  simp only [dot, lin_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma totalDegree_bind₁_le {σ τ : Type*} (g : σ → MvPolynomial τ (ZMod 2))
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ (ZMod 2)) :
    (bind₁ g p).totalDegree ≤ p.totalDegree := by
  rw [bind₁, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ∀ c : ZMod 2, (algebraMap (ZMod 2) (MvPolynomial τ (ZMod 2)) c).totalDegree = 0 :=
    fun c => totalDegree_C c
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have h2 : ∑ i ∈ m.support, (g i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i :=
    sum_le_sum fun i _ => (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (hg i)).trans (by simp))
  exact h2.trans (le_totalDegree hm)

/-- Affine substitution `y ↦ z + lin b y` does not raise the binary degree. -/
theorem affine_subst (p : MvPolynomial (Fin n) (ZMod 2)) (z : Cube n) (b : Fin l → Cube n) :
    ∃ q : MvPolynomial (Fin l) (ZMod 2), q.totalDegree ≤ p.totalDegree ∧
      ∀ y, eval y q = eval (z + lin b y) p := by
  let g : Fin n → MvPolynomial (Fin l) (ZMod 2) := fun k => C (z k) + ∑ j, C (b j k) * X j
  refine ⟨bind₁ g p, totalDegree_bind₁_le g (fun k => ?_) p, fun y => ?_⟩
  · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine totalDegree_finsetSum_le fun j _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    simp
  · have h := eval₂Hom_bind₁ (RingHom.id (ZMod 2)) y g p
    have e : (eval₂Hom (RingHom.id (ZMod 2)) y) = eval y := rfl
    rw [e] at h
    rw [h]
    change eval _ p = _
    have e2 : (fun i => (eval y) (g i)) = z + lin b y := by
      funext k
      simp [g, lin_apply, mul_comm]
    rw [e2]

end
end AffineCoverRank.Dim
