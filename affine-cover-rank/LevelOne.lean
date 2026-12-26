import Walsh

/-!
# A relative level-one inequality for Boolean-valued polynomials over any field

For each point of the support take the monomial of its ones, in coordinates oriented
away from an arbitrary origin. Their evaluation matrix on the support is the zeta
matrix of inclusion. Conjugating the alternating diagonal by this matrix gives a
nonsingular moment matrix. Its determinant pairs points whose ones together cover
all but at most `D` coordinates. Orienting the coordinates by the signs of the
first-level coefficients gives the bound, with no division in the coefficient field.
-/

namespace AffineCoverRank.LevelOne
open Finset Matrix MvPolynomial
noncomputable section

variable {d D : ℕ} {K : Type*} [Field K]

/-- The usual zero/one embedding of each coordinate into the coefficient field. -/
def bits (K : Type*) [Field K] (x : Cube d) (i : Fin d) : K := if x i = 0 then 0 else 1

/-- Coordinates on which `x` differs from the chosen origin `o`. -/
def ones (o x : Cube d) : Finset (Fin d) := univ.filter fun i => x i ≠ o i

private lemma ones_injective (o : Cube d) : Function.Injective (ones o) := by
  intro x y h
  funext i
  have hi : x i ≠ o i ↔ y i ≠ o i := by
    simpa [ones] using (show i ∈ ones o x ↔ i ∈ ones o y by rw [h])
  revert hi
  generalize x i = a, y i = b, o i = c
  revert a b c
  decide

private def alt (K : Type*) [Field K] (x : Cube d) : K :=
  ∏ i, if x i = 0 then (1 : K) else -1

private lemma alt_ne (x : Cube d) : alt K x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  split <;> simp

/-- Pair assignments differing at a missing coordinate. This works even in
characteristic two: no cancellation of a factor of two is used. -/
private lemma cancel (i : Fin d) (g : Cube d → K)
    (hg : ∀ x y, (∀ j, j ≠ i → x j = y j) → g x = g y) :
    ∑ x, alt K x * g x = 0 := by
  let flip : Cube d → Cube d := fun x => Function.update x i (x i + 1)
  have hi (x : Cube d) : flip x i = x i + 1 := by simp [flip]
  have hj (x : Cube d) (j : Fin d) (h : j ≠ i) : x j = flip x j := by simp [flip, h]
  refine Finset.sum_involution (fun x _ => flip x) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro x _
    have ha : alt K (flip x) = -alt K x := by
      unfold alt
      rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j =>
        if x j = 0 then (1 : K) else -1) (mem_univ i)]
      have hp : (∏ j ∈ univ.erase i, if flip x j = 0 then (1 : K) else -1) =
          ∏ j ∈ univ.erase i, if x j = 0 then (1 : K) else -1 := by
        exact prod_congr rfl fun j h => by rw [← hj x j (mem_erase.mp h).1]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [hp, hi]
      rcases zmod2_cases (x i) with h | h <;> simp [h, h2]
    rw [ha, ← hg x (flip x) (hj x), neg_mul, add_neg_cancel]
  · intro x _ _ he
    have h := hi x
    rw [he] at h
    exact one_ne_zero (add_left_cancel (show x i + 1 = x i + 0 by simpa using h.symm))
  · intro x _
    funext j
    by_cases h : j = i
    · subst j
      rw [hi, hi, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
    · rw [← hj (flip x) j h, ← hj x j h]

private lemma vanishing (p : MvPolynomial (Fin d) K) (o : Cube d) (S T : Finset (Fin d))
    (h : (S ∪ T).card + p.totalDegree < d) :
    ∑ x : Cube d, alt K x * (eval (bits K x) p *
      (if S ⊆ ones o x then 1 else 0) * (if T ⊆ ones o x then 1 else 0)) = 0 := by
  simp only [eval_eq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun m hm => ?_
  have hcard : m.support.card ≤ p.totalDegree := by
    refine le_trans ?_ (le_totalDegree hm)
    unfold Finsupp.sum
    calc
      _ = ∑ _ ∈ m.support, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ m.support, m j :=
        sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  have hsub : ¬ univ ⊆ (S ∪ T) ∪ m.support := by
    intro hs
    have hle := (card_le_card hs).trans (card_union_le _ _)
    rw [card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨i, _, hi⟩ := not_subset.mp hsub
  simp only [mem_union, not_or] at hi
  apply cancel i
  intro x y hxy
  have hs (U : Finset (Fin d)) (hu : i ∉ U) : (U ⊆ ones o x) ↔ (U ⊆ ones o y) := by
    simp only [subset_iff, ones, mem_filter, mem_univ, true_and]
    exact forall_congr' fun j => forall_congr' fun hj => by
      rw [hxy j (ne_of_mem_of_not_mem hj hu)]
  have hp : (∏ j ∈ m.support, bits K x j ^ m j) = ∏ j ∈ m.support, bits K y j ^ m j := by
    exact prod_congr rfl fun j hj => by simp only [bits, hxy j (ne_of_mem_of_not_mem hj hi.2)]
  simp only [hp, hs S hi.1.1, hs T hi.1.2]

private def zeta (K : Type*) [Field K] (o : Cube d) (B : Finset (Cube d)) : Matrix B B K :=
  Matrix.of fun x y => if ones o y ⊆ ones o x then 1 else 0

private lemma det_zeta (o : Cube d) (B : Finset (Cube d)) : (zeta K o B).det = 1 := by
  rw [det_apply', sum_eq_single (Equiv.refl B)]
  · simp [zeta]
  · intro σ _ hσ
    have hbad : ¬ ∀ x : B, ones o x ⊆ ones o (σ x) := by
      intro hs
      obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
        by_contra! hh
        exact hσ (Equiv.ext hh)
      have hlt : (∑ y : B, (ones o y).card) < ∑ y : B, (ones o (σ y)).card := by
        apply sum_lt_sum (fun y _ => card_le_card (hs y))
        refine ⟨x, mem_univ _, card_lt_card ⟨hs x, fun he => hx ?_⟩⟩
        exact Subtype.ext (ones_injective o (Subset.antisymm he (hs x)))
      exact hlt.ne (σ.sum_comp (fun y : B => (ones o y).card)).symm
    obtain ⟨x, hx⟩ := not_forall.mp hbad
    rw [prod_eq_zero (mem_univ x) (by simp [zeta, hx]), mul_zero]
  · simp

/-- The support of any zero/one polynomial can be paired by a permutation so that
at most `D` coordinates agree with the chosen origin in both members of each pair. -/
theorem matching (p : MvPolynomial (Fin d) K) (hp : p.totalDegree ≤ D)
    (B : Finset (Cube d)) (hb : ∀ x, eval (bits K x) p = if x ∈ B then 1 else 0)
    (o : Cube d) : ∃ σ : Equiv.Perm B, ∀ x : B,
      d ≤ (ones o x ∪ ones o (σ x)).card + D := by
  let Z := zeta K o B
  let a : B → K := fun x => alt K x.val
  let M := Zᵀ * diagonal a * Z
  have hn : M.det ≠ 0 := by
    unfold M Z
    rw [det_mul, det_mul, det_transpose, det_zeta, det_diagonal, one_mul, mul_one]
    exact prod_ne_zero_iff.mpr fun x _ => alt_ne x.val
  rw [det_apply'] at hn
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero hn
  refine ⟨σ, fun x => ?_⟩
  by_contra! h
  have hz := vanishing p o (ones o x) (ones o (σ x)) (by omega)
  have he : M (σ x) x = 0 := by
    simp only [hb] at hz
    rw [← hz, ← Finset.sum_subset (subset_univ B) (by
      intro y _ hy
      simp [hy])]
    unfold M
    rw [Matrix.mul_apply, Finset.sum_subtype B (fun _ => Iff.rfl)]
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_diagonal, transpose_apply, Z, zeta, of_apply, a, y.property, ite_true]
    ring
  exact hσ (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ x) he))

private lemma coord (x : Cube d) (i : Fin d) :
    chi (Pi.single i 1) x = sgn (x i) := by
  simp [chi, dot, Pi.single_apply]

private lemma oriented (o x : Cube d) :
    ∑ i, sgn (o i) * chi (Pi.single i 1) x = (d : ℝ) - 2 * (ones o x).card := by
  calc
    _ = ∑ i, ((1 : ℝ) - 2 * (if x i ≠ o i then (1 : ℝ) else 0)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [coord]
      rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (o i) with ho | ho <;>
        norm_num [hx, ho, sgn]
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← sum_filter]; simp [ones]

/-- Relative coordinate bias for the zero/one indicator (unnormalized sums). -/
theorem bias (p : MvPolynomial (Fin d) K) (hp : p.totalDegree ≤ D)
    (B : Finset (Cube d)) (hb : ∀ x, eval (bits K x) p = if x ∈ B then 1 else 0) :
    ∑ i : Fin d, |∑ x ∈ B, chi (Pi.single i 1) x| ≤ (D : ℝ) * B.card := by
  let a (i : Fin d) := ∑ x ∈ B, chi (Pi.single i 1) x
  let o : Cube d := fun i => if a i < 0 then 1 else 0
  have ha (i : Fin d) : |a i| = sgn (o i) * a i := by
    by_cases h : a i < 0
    · simp [o, h, sgn, abs_of_neg h]
    · simp [o, h, sgn, abs_of_nonneg (not_lt.mp h)]
  obtain ⟨σ, hσ⟩ := matching p hp B hb o
  let score (x : B) : ℝ := d - 2 * ((ones o x).card : ℝ)
  have hscore : ∑ i : Fin d, |a i| = ∑ x : B, score x := by
    simp_rw [ha]
    unfold a
    simp_rw [mul_sum]
    rw [sum_comm, Finset.sum_subtype B (fun _ => Iff.rfl)]
    exact sum_congr rfl fun x _ => oriented o x.val
  have hsum : ∑ x : B, (score x + score (σ x)) ≤ ∑ _ : B, (2 : ℝ) * D := by
    refine sum_le_sum fun x _ => ?_
    have hle : (d : ℝ) ≤ (ones o x).card + ((ones o (σ x)).card : ℝ) + D := by
      exact_mod_cast (hσ x).trans (Nat.add_le_add_right (card_union_le _ _) D)
    unfold score
    linarith
  rw [sum_add_distrib, Equiv.sum_comp σ score, sum_const, card_univ, Fintype.card_coe,
    nsmul_eq_mul] at hsum
  change ∑ i : Fin d, |a i| ≤ _
  rw [hscore]
  linarith

private lemma one_side (p : MvPolynomial (Fin d) K) (hp : p.totalDegree ≤ D)
    (B : Finset (Cube d)) (hb : ∀ x, eval (bits K x) p = if x ∈ B then 1 else 0)
    (f : Cube d → ℝ) (hf : ∀ x, f x = if x ∈ B then -1 else 1) :
    ∑ i : Fin d, |walsh f (Pi.single i 1)| ≤ (D : ℝ) * (2 ^ d - walsh f 0) := by
  have hw (u : Cube d) :
      walsh f u = (∑ x, chi u x) - 2 * ∑ x ∈ B, chi u x := by
    have he : B = univ.filter (fun x => x ∈ B) := by ext; simp
    unfold walsh
    conv_rhs => rhs; rhs; rw [he, sum_filter]
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [hf]
    split <;> ring
  have hw0 : walsh f 0 = 2 ^ d - 2 * (B.card : ℝ) := by
    rw [hw, sum_chi]
    simp [chi_zero_left]
  have hw1 (i : Fin d) : |walsh f (Pi.single i 1)| = 2 * |∑ x ∈ B, chi (Pi.single i 1) x| := by
    have hi : (Pi.single i 1 : Cube d) ≠ 0 := by
      intro he
      simpa using congrFun he i
    rw [hw, sum_chi, ite_eq_right hi, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  simp_rw [hw1]
  rw [← mul_sum, hw0]
  linarith [bias p hp B hb]

/-- Sharp level-one Walsh inequality for the sign lift of a Boolean-valued polynomial.
The `walsh` convention of this project is unnormalized, so the constant term is
subtracted in absolute value from `2^d`. No assumption on the characteristic is needed. -/
theorem level_one (p : MvPolynomial (Fin d) K) (hp : p.totalDegree ≤ D)
    (B : Finset (Cube d)) (hb : ∀ x, eval (bits K x) p = if x ∈ B then 1 else 0)
    (f : Cube d → ℝ) (hf : ∀ x, f x = if x ∈ B then -1 else 1) :
    ∑ i : Fin d, |walsh f (Pi.single i 1)| ≤ (D : ℝ) * (2 ^ d - |walsh f 0|) := by
  rcases le_total 0 (walsh f 0) with h | h
  · rw [abs_of_nonneg h]
    exact one_side p hp B hb f hf
  · have hd : (1 - p).totalDegree ≤ D :=
      (totalDegree_sub _ _).trans (max_le (by simp) hp)
    have he (x : Cube d) : eval (bits K x) (1 - p) = if x ∈ Bᶜ then 1 else 0 := by
      by_cases hx : x ∈ B <;> simp [hb, hx]
    have hg (x : Cube d) : (-f) x = if x ∈ Bᶜ then -1 else 1 := by
      by_cases hx : x ∈ B <;> simp [hf, hx]
    have hn (u : Cube d) : walsh (-f) u = -walsh f u := by
      simp [walsh, neg_mul, sum_neg_distrib]
    rw [abs_of_nonpos h]
    simpa only [hn, abs_neg] using one_side (1 - p) hd Bᶜ he (-f) hg

/-- Over the binary field both the support and the sign lift are automatic. -/
theorem binary (p : MvPolynomial (Fin d) (ZMod 2)) (hp : p.totalDegree ≤ D) :
    ∑ i : Fin d, |walsh (fun x => sgn (eval x p)) (Pi.single i 1)| ≤
      (D : ℝ) * (2 ^ d - |walsh (fun x => sgn (eval x p)) 0|) := by
  let B : Finset (Cube d) := univ.filter fun x => eval x p ≠ 0
  apply level_one p hp B
  · intro x
    have he : bits (ZMod 2) x = x := by
      funext i
      rcases zmod2_cases (x i) with h | h <;> simp [bits, h]
    rw [he]
    rcases zmod2_cases (eval x p) with h | h <;> simp [B, h]
  · intro x
    simp [B, sgn]

#check matching
#print axioms matching
#check bias
#print axioms bias
#check level_one
#print axioms level_one
#check binary
#print axioms binary
end
end AffineCoverRank.LevelOne
