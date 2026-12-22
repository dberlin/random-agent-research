import Mathlib

/-!
# Walsh characters, Parseval, and the fiber rank bound (Lemma 4 of the paper)

The cube is `Cube d = Fin d → ZMod 2`. The character of `u` is `chi u x = (-1)^(u·x)`, and the
(unnormalized) Walsh coefficient of `g : Cube d → ℝ` at `u` is `walsh g u = ∑ x, g x * chi u x`.
The sparsity `sp g` is the number of `u` with `walsh g u ≠ 0` (the normalization does not affect
it).

* `sum_chi`: `∑ x, chi u x = 2^d` if `u = 0` and `0` otherwise.
* `parseval`: `∑ v, (∑ u, c u * chi u v)^2 = 2^d * ∑ u, c u ^ 2`.
* `char_submatrix_rank`: for sets `S, T` of the cube, the real matrix `(chi u v)_{u ∈ S, v ∈ T}`
  has rank at least `|S| |T| / 2^d`.
* `fiber_rank`: for `g` and a set `T`, the matrix `(g (t + v))_{t ∈ Cube d, v ∈ T}` has rank at
  least `|T| sp(g) / 2^d` (Lemma 4 of the paper, in intrinsic coordinates).
-/

namespace AffineCoverRank

open Matrix Finset

/-- The sign `(-1)^a` of `a : ZMod 2`. -/
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, h1, h2]

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn, h1]

/-- The binary cube of dimension `d`. -/
abbrev Cube (d : ℕ) := Fin d → ZMod 2

variable {d : ℕ}

/-- The binary inner product `u · x`. -/
def dot (u x : Cube d) : ZMod 2 := ∑ i, u i * x i

/-- The character `x ↦ (-1)^(u · x)`. -/
def chi (u x : Cube d) : ℝ := sgn (dot u x)

lemma dot_comm (u x : Cube d) : dot u x = dot x u := by
  simp [dot, mul_comm]

lemma dot_add_right (u x y : Cube d) : dot u (x + y) = dot u x + dot u y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_add_left (u v x : Cube d) : dot (u + v) x = dot u x + dot v x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma chi_comm (u x : Cube d) : chi u x = chi x u := by
  simp [chi, dot_comm]

lemma chi_add_right (u x y : Cube d) : chi u (x + y) = chi u x * chi u y := by
  simp [chi, dot_add_right, sgn_add]

lemma chi_add_left (u v x : Cube d) : chi (u + v) x = chi u x * chi v x := by
  simp [chi, dot_add_left, sgn_add]

lemma chi_mul_self (u x : Cube d) : chi u x * chi u x = 1 := sgn_mul_self _

lemma chi_zero_left (x : Cube d) : chi 0 x = 1 := by
  simp [chi, dot, sgn]

lemma card_cube : (Fintype.card (Cube d) : ℝ) = 2 ^ d := by
  simp [Fintype.card_fun, ZMod.card]

/-- Character sums: a nontrivial character sums to zero. -/
theorem sum_chi (u : Cube d) : ∑ x, chi u x = if u = 0 then (2 : ℝ) ^ d else 0 := by
  split_ifs with hu
  · subst hu
    simp [chi_zero_left, card_cube]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have hui : u i = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hi
    set e : Cube d := Pi.single i 1
    have he : chi u e = -1 := by
      have : dot u e = u i := by
        simp [dot, e, Pi.single_apply]
      simp [chi, this, hui, sgn]
    have hshift : ∑ x, chi u (x + e) = ∑ x, chi u x :=
      Fintype.sum_equiv (Equiv.addRight e) (fun x => chi u (x + e)) (fun x => chi u x)
        (fun x => rfl)
    have : ∑ x, chi u (x + e) = - ∑ x, chi u x := by
      simp [chi_add_right, he, Finset.sum_neg_distrib]
    linarith

lemma add_self_cube (v : Cube d) : v + v = 0 := by
  funext i
  have key : ∀ a : ZMod 2, a + a = 0 := by decide
  exact key _

lemma add_eq_zero_iff_eq' (u v : Cube d) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    have key : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact key _ _ this
  · intro h
    subst h
    funext i
    simp [CharTwo.add_self_eq_zero]

/-- Parseval's identity for the characters, in unnormalized form. -/
theorem parseval (c : Cube d → ℝ) :
    ∑ v, (∑ u, c u * chi u v) ^ 2 = 2 ^ d * ∑ u, c u ^ 2 := by
  have expand : ∀ v, (∑ u, c u * chi u v) ^ 2 =
      ∑ u, ∑ u', c u * c u' * chi (u + u') v := by
    intro v
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun u' _ => ?_))
    rw [chi_add_left]; ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (fun u _ => ?_)).trans (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_chi, add_eq_zero_iff_eq']
  simp [Finset.sum_ite_eq, sq, mul_comm]

/-- Squared lengths: `x ⬝ᵥ (M * Mᴴ) *ᵥ x` for the character matrix on `S × T` is at most
`2^d (x ⬝ᵥ x)`. -/
lemma char_gram_le (S T : Finset (Cube d)) (x : S → ℝ) :
    x ⬝ᵥ ((Matrix.of fun (u : S) (v : T) => chi u.1 v.1) *
      (Matrix.of fun (u : S) (v : T) => chi u.1 v.1)ᴴ) *ᵥ x ≤ 2 ^ d * (x ⬝ᵥ x) := by
  set M : Matrix S T ℝ := Matrix.of fun u v => chi u.1 v.1
  have h1 : x ⬝ᵥ (M * Mᴴ) *ᵥ x = ∑ v : T, (∑ u : S, x u * chi u.1 v.1) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, M, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_trivial, sq]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  -- extend `x` by zero to the whole cube
  set c : Cube d → ℝ := fun u => if h : u ∈ S then x ⟨u, h⟩ else 0
  have hc : ∀ v, ∑ u : S, x u * chi u.1 v = ∑ u, c u * chi u v := by
    intro v
    have : ∑ u, c u * chi u v = ∑ u ∈ S, c u * chi u v := by
      refine (Finset.sum_subset (Finset.subset_univ S) (fun u _ hu => ?_)).symm
      simp [c, hu]
    rw [this, ← Finset.sum_coe_sort S (fun u => c u * chi u v)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp [c, u.2]
  have hcc : ∑ u, c u ^ 2 = x ⬝ᵥ x := by
    have : ∑ u, c u ^ 2 = ∑ u ∈ S, c u ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ S) (fun u _ hu => ?_)).symm
      simp [c, hu]
    rw [this, ← Finset.sum_coe_sort S]
    simp [dotProduct, c, sq]
  rw [h1]
  calc ∑ v : T, (∑ u : S, x u * chi u.1 v.1) ^ 2
      = ∑ v ∈ T, (∑ u, c u * chi u v) ^ 2 := by
        rw [← Finset.sum_coe_sort T]
        exact Finset.sum_congr rfl (fun v _ => by rw [hc])
    _ ≤ ∑ v, (∑ u, c u * chi u v) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun v => sq_nonneg _)
    _ = 2 ^ d * (x ⬝ᵥ x) := by rw [parseval, hcc]

/-- **Character submatrix bound.** The real matrix `(chi u v)` with rows `u ∈ S` and columns
`v ∈ T` has rank at least `|S| |T| / 2^d`. -/
theorem char_submatrix_rank (S T : Finset (Cube d)) :
    (S.card : ℝ) * T.card ≤ 2 ^ d * (Matrix.of fun (u : S) (v : T) => chi u.1 v.1).rank := by
  set M : Matrix S T ℝ := Matrix.of fun u v => chi u.1 v.1
  set G : Matrix S S ℝ := M * Mᴴ
  have hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  have hrank : G.rank = M.rank := Matrix.rank_self_mul_conjTranspose M
  -- the trace is `|S| |T|`
  have htrace : G.trace = (S.card : ℝ) * T.card := by
    simp only [G, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      M, Matrix.of_apply, star_trivial, chi_mul_self]
    simp [Finset.card_univ]
  -- every eigenvalue is at most `2^d`
  have heig : ∀ i, hG.eigenvalues i ≤ 2 ^ d := by
    intro i
    set e : S → ℝ := (hG.eigenvectorBasis i).ofLp
    have hev : G *ᵥ e = hG.eigenvalues i • e := hG.mulVec_eigenvectorBasis i
    have hne : e ≠ 0 := by
      intro h0
      have := (hG.eigenvectorBasis.orthonormal).ne_zero i
      apply this
      ext j
      simpa [e] using congrFun h0 j
    have hpos : 0 < e ⬝ᵥ e := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have : 0 < ∑ k, e k * e k :=
        Finset.sum_pos' (fun k _ => mul_self_nonneg _) ⟨j, Finset.mem_univ _, by
          simpa using mul_self_pos.mpr hj⟩
      simpa [dotProduct] using this
    have hle := char_gram_le S T e
    rw [show (Matrix.of fun (u : S) (v : T) => chi u.1 v.1) = M from rfl] at hle
    rw [show M * Mᴴ = G from rfl, hev, dotProduct_smul, smul_eq_mul] at hle
    exact le_of_mul_le_mul_right hle hpos
  have hsum : G.trace = ∑ i, hG.eigenvalues i := by
    rw [hG.trace_eq_sum_eigenvalues]; simp
  rw [← htrace, hsum, ← hrank, hG.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  calc ∑ i, hG.eigenvalues i
      ≤ ∑ i, (if hG.eigenvalues i ≠ 0 then (2 : ℝ) ^ d else 0) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        split_ifs with h
        · exact heig i
        · push Not at h; rw [h]
    _ = 2 ^ d * ((Finset.univ.filter fun i => hG.eigenvalues i ≠ 0).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]

/-- Unnormalized Walsh coefficient. -/
def walsh (g : Cube d → ℝ) (u : Cube d) : ℝ := ∑ x, g x * chi u x

/-- Walsh support of `g`. -/
noncomputable def wsupp (g : Cube d → ℝ) : Finset (Cube d) :=
  Finset.univ.filter fun u => walsh g u ≠ 0

/-- Walsh sparsity: the number of nonzero coefficients. -/
noncomputable def sp (g : Cube d → ℝ) : ℕ := (wsupp g).card

/-- Transforming the rows of the translation matrix: `∑ t, chi u t * g (t + v) = chi u v *
walsh g u`. -/
lemma row_transform (g : Cube d → ℝ) (u v : Cube d) :
    ∑ t, chi u t * g (t + v) = chi u v * walsh g u := by
  have : ∑ t, chi u t * g (t + v) = ∑ t, chi u (t + v) * g t := by
    refine Fintype.sum_equiv (Equiv.addRight v) _ _ (fun t => ?_)
    simp only [Equiv.coe_addRight]
    rw [add_assoc, add_self_cube, add_zero]
  rw [this, walsh, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [chi_add_right]; ring

/-- **Fiber rank bound (Lemma 4, intrinsic form).** For `g : 𝔽₂^d → ℝ` and a set `T` of columns,
the matrix `(g (t + v))` with all rows `t ∈ 𝔽₂^d` and columns `v ∈ T` has rank at least
`|T| sp(g) / 2^d`, that is `p · sp(g) ≤ rank` with `p = |T| / 2^d`. -/
theorem fiber_rank (g : Cube d → ℝ) (T : Finset (Cube d)) :
    (T.card : ℝ) * sp g ≤ 2 ^ d * (Matrix.of fun (t : Cube d) (v : T) => g (t + v.1)).rank := by
  set A : Matrix (Cube d) T ℝ := Matrix.of fun t v => g (t + v.1)
  set Φ : Matrix (Cube d) (Cube d) ℝ := Matrix.of fun u t => chi u t
  set S := wsupp g
  set M : Matrix S T ℝ := Matrix.of fun u v => chi u.1 v.1
  have hC : (Φ * A).submatrix (Subtype.val : S → Cube d) id =
      Matrix.diagonal (fun u : S => walsh g u.1) * M := by
    ext u v
    rw [Matrix.diagonal_mul]
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Φ, A, Matrix.of_apply, id, M]
    rw [row_transform]; ring
  have hdet : IsUnit (Matrix.diagonal (fun u : S => walsh g u.1)).det := by
    rw [Matrix.det_diagonal]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr (fun u _ => ?_))
    have := u.2
    simp only [S, wsupp, Finset.mem_filter] at this
    exact this.2
  have h1 : M.rank ≤ A.rank := by
    calc M.rank = (Matrix.diagonal (fun u : S => walsh g u.1) * M).rank :=
          (Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet).symm
      _ = ((Φ * A).submatrix (Subtype.val : S → Cube d) id).rank := by rw [hC]
      _ ≤ (Φ * A).rank := Matrix.rank_submatrix_le _ _ _
      _ ≤ A.rank := Matrix.rank_mul_le_right _ _
  have h2 := char_submatrix_rank S T
  have h3 : ((M.rank : ℕ) : ℝ) ≤ A.rank := by exact_mod_cast h1
  calc (T.card : ℝ) * sp g = (S.card : ℝ) * T.card := by rw [sp]; ring
    _ ≤ 2 ^ d * M.rank := h2
    _ ≤ 2 ^ d * A.rank := by gcongr

end AffineCoverRank
