module

public import PachUpperTree

/-! Rigidity in the directed tree bound, by evaluating at the geometric midpoint
with the constant edge weights `1/d`. The reference matrix is the identity. -/

@[expose] public section

namespace PachSelection

open Matrix Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

namespace ApexTree

private noncomputable def step (i j : ι) : ι → ℝ := fun l =>
  (((if i = l then (1 : ℝ) else 0) - (if j = l then 1 else 0)) +
    if i = j then 1 else 0) / Fintype.card ι

private noncomputable def walk (f : ι → ι) := Matrix.of fun i => step i (f i)

omit [Nonempty ι] in
private theorem apply_walk (f : ι → ι) (v : ι → ℝ) (i : ι) :
    (walk f *ᵥ v) i = (v i - v (f i) + if i = f i then ∑ j, v j else 0) /
      Fintype.card ι := by
  simp [walk, step, mulVec, dotProduct, div_mul_eq_mul_div, ← sum_div, add_mul,
    sub_mul, ite_mul, sum_add_distrib, sum_sub_distrib, sum_ite_irrel]

omit [Nonempty ι] in
private theorem walk_nonneg (f : ι → ι) : 0 ≤ (walk f).det := by
  let A (s : ℝ) := (1 - s) • (1 : Matrix ι ι ℝ) + s • walk f
  have hA : Continuous A := by unfold A; fun_prop
  by_contra! hn
  have h1 : (A 1).det < 0 := by simpa [A] using hn
  have h0 : 0 ≤ (A 0).det := by simp [A]
  obtain ⟨s, ⟨hs, hs'⟩, he⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    hA.matrix_det.continuousOn (show 0 ∈ Set.Icc (A 1).det (A 0).det from ⟨h1.le, h0⟩)
  have hlt := hs'.lt_of_ne (by rintro rfl; exact h1.ne he)
  have hpos (v : ι → ℝ) (hv : v ≠ 0) (hz : A s *ᵥ v = 0) : 0 < ∑ j, v j := by
    by_contra! hsum
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
    obtain ⟨i, _, hi⟩ := exists_min_image univ v ⟨a, mem_univ _⟩
    have hmin : 0 ≤ v i := by
      by_contra! hneg
      have hh := congrFun hz i
      simp only [A, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, apply_walk, Pi.zero_apply] at hh
      have hle : (if i = f i then ∑ j, v j else 0) ≤ 0 := by split <;> simp [hsum]
      exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hneg)
        (mul_nonpos_of_nonneg_of_nonpos hs (div_nonpos_of_nonpos_of_nonneg
          (add_nonpos (sub_nonpos.mpr (hi (f i) (mem_univ _))) hle) (by positivity)))).ne hh
    have hnn (j : ι) := hmin.trans (hi j (mem_univ _))
    exact hsum.not_gt (sum_pos' (fun j _ => hnn j) ⟨a, mem_univ _, (hnn a).lt_of_ne ha.symm⟩)
  obtain ⟨x, hx, hv⟩ := exists_mulVec_eq_zero_iff.mpr he
  have hm := hpos (-x) (neg_ne_zero.mpr hx) (by rw [mulVec_neg, hv, neg_zero])
  simp only [Pi.neg_apply, sum_neg_distrib] at hm
  exact (hpos x hx hv).not_ge (neg_pos.mp hm).le

private theorem walk_star (f : ι → ι) (j : ι) (hj : f j = j) (h : ∀ i, f (f i) = j) :
    (walk f).det ≠ 0 := by
  intro he
  obtain ⟨v, hv, hz⟩ := exists_mulVec_eq_zero_iff.mpr he
  have e (i) := congrFun hz i
  simp only [apply_walk, Pi.zero_apply, div_eq_zero_iff,
    (by positivity : (Fintype.card ι : ℝ) ≠ 0), or_false] at e
  have hs : ∑ i, v i = 0 := by simpa [hj] using e j
  have ha (i) : v i = v (f i) := sub_eq_zero.mp (by simpa [hs] using e i)
  have hb (i) : v i = v j := (ha i).trans (by rw [ha (f i), h])
  have hzero : v j = 0 := by
    rw [show v = fun _ => v j from funext hb, sum_const, card_univ, nsmul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (by positivity)
  exact hv (funext fun i => (hb i).trans hzero)

private noncomputable def product (w : ι → ι → ℝ) (f : ι → ι) := ∏ i, w i (f i)

private noncomputable def total (w : ι → ι → ℝ) :=
  ∑ f : ι → ι, product w f * (walk f).det

omit [Nonempty ι] in
private theorem expansion (w : ι → ι → ℝ) :
    total w = (Matrix.of fun i => ∑ j, w i j • step i j).det := by
  let D := (detRowAlternating (n := ι) (R := ℝ)).toMultilinearMap
  change _ = D (fun i => ∑ j, w i j • step i j)
  rw [D.map_sum (α := fun _ => ι) (fun i j => w i j • step i j)]
  symm
  exact sum_congr rfl fun f _ => det_mul_column (fun i => w i (f i)) (walk f)

omit [Nonempty ι] in
private theorem entry (w : ι → ι → ℝ) (i l : ι) :
    (∑ j, w i j • step i j) l =
      ((if i = l then ∑ j, w i j else 0) - w i l + w i i) / Fintype.card ι := by
  simp [step, ← sum_div, ← mul_div_assoc, mul_add, mul_sub, mul_ite, sum_add_distrib,
    sum_sub_distrib, sum_ite_irrel]

private theorem mass : (∑ f : ι → ι, (walk f).det) = 1 := by
  have he : (Matrix.of fun i : ι => ∑ j, (1 : ℝ) • step i j) = 1 := by
    ext i l
    rw [Matrix.of_apply, entry (fun _ _ => 1), Matrix.one_apply]
    by_cases h : i = l <;> simp [h]
  have e := expansion (ι := ι) (fun _ _ => 1)
  rw [he, det_one] at e
  simpa [total, product] using e

omit [Nonempty ι] in
private theorem total_eq (w : ι → ι → ℝ) (hd : ∀ i, w i i = 1) :
    total w = (treeMatrix (Matrix.of fun i j => w i j / Fintype.card ι)).det := by
  rw [expansion]
  congr 1
  ext i l
  rw [Matrix.of_apply, entry, treeMatrix, Matrix.add_apply, Matrix.sub_apply,
    diagonal_apply, Matrix.of_apply, Matrix.of_apply, hd]
  simp only [Matrix.of_apply, ← sum_div]
  split <;> ring

private theorem normalize (w : ι → ι → ℝ) (hd : ∀ i, w i i = 1) :
    ((Fintype.card ι : ℝ) ^ (Fintype.card ι - 1)) ^ Fintype.card ι *
      (∏ i, ∏ j ∈ univ.erase i, w i j / Fintype.card ι) = ∏ i, ∏ j, w i j := by
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [prod_div_distrib, prod_const, card_erase_of_mem (mem_univ i),
    ← mul_prod_erase univ (w i) (mem_univ i), hd, one_mul, card_univ]
  exact mul_div_cancel₀ _ (by positivity)

omit [Nonempty ι] in
private theorem total_nonneg (w : ι → ι → ℝ) (hw : ∀ i j, 0 < w i j) : 0 ≤ total w :=
  sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun i _ => (hw i (f i)).le) (walk_nonneg f)

private theorem same_product (w : ι → ι → ℝ) (hw : ∀ i j, 0 < w i j) (hd : ∀ i, w i i = 1)
    (he : (∏ i, ∏ j, w i j) = total w ^ Fintype.card ι)
    (f : ι → ι) (hf : (walk f).det ≠ 0) : product w f = total w := by
  let v (i j : ι) := √(w i j)
  have hv (i j) : 0 < v i j := sqrt_pos.mpr (hw i j)
  have hvd (i) : v i i = 1 := by simp [v, hd]
  have hv2 (i j) : v i j ^ 2 = w i j := sq_sqrt (hw i j).le
  have hp (g) : product v g ^ 2 = product w g := by simp only [product, ← prod_pow, hv2]
  have hl := tree_det_bound (Matrix.of fun i j => v i j / Fintype.card ι)
    Fintype.card_pos (fun i j _ => div_pos (hv i j) (by positivity))
  simp only [Matrix.of_apply] at hl
  rw [normalize v hvd, ← total_eq v hvd, abs_of_nonneg (total_nonneg v hv)] at hl
  have hl2 := pow_le_pow_left₀ (prod_nonneg fun i _ => prod_nonneg fun j _ => (hv i j).le) hl 2
  rw [← prod_pow, ← pow_mul, Nat.mul_comm, pow_mul] at hl2
  simp only [← prod_pow, hv2] at hl2
  rw [he] at hl2
  have hle := (pow_le_pow_iff_left₀ (total_nonneg w hw) (sq_nonneg (total v))
    Fintype.card_pos.ne').mp hl2
  let q (g : ι → ι) := (product v g - total v)^2 * (walk g).det
  have hn (g) : 0 ≤ q g := mul_nonneg (sq_nonneg _) (walk_nonneg g)
  have hq : (∑ g, q g) = total w - total v ^ 2 := by
    have e (g : ι → ι) : q g = product w g * (walk g).det -
        (2 * total v) * (product v g * (walk g).det) + total v ^ 2 * (walk g).det := by
      unfold q
      rw [← hp]
      ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, mass, mul_one]
    change total w - 2 * total v * total v + total v ^ 2 = _
    ring
  have hz : 0 = q f := le_antisymm (hn f) ((single_le_sum (fun g _ => hn g)
    (mem_univ f)).trans (hq.le.trans (sub_nonpos.mpr hle)))
  have hz' := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz.symm).resolve_right hf))
  rw [← hp, hz']
  exact le_antisymm (sub_nonneg.mp (hq ▸ sum_nonneg (s := univ) fun g _ => hn g)) hle

private theorem constant_weights (w : ι → ι → ℝ) (hw : ∀ i j, 0 < w i j)
    (hd : ∀ i, w i i = 1) (he : (∏ i, ∏ j, w i j) = total w ^ Fintype.card ι)
    (hcard : 1 < Fintype.card ι) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, i ≠ j → w i j = c := by
  have star (j : ι) : (∏ i, w i j) = total w :=
    same_product w hw hd he (fun _ => j) (walk_star _ j rfl (fun _ => rfl))
  have hrow (i j l : ι) (hij : i ≠ j) (hil : i ≠ l) : w i j = w i l := by
    let f (a : ι) := if a = i then l else j
    have hs : product w f = total w := same_product w hw hd he f
      (walk_star f j (by simp [f, hij.symm]) (fun a => by
        by_cases ha : a = i <;> simp [f, ha, hij.symm, hil.symm]))
    have hprod : (∏ a ∈ univ.erase i, w a (f a)) = ∏ a ∈ univ.erase i, w a j :=
      prod_congr rfl fun a ha => by simp [f, (mem_erase.mp ha).1]
    have e := (star j).trans hs.symm
    unfold product at e
    rw [← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (fun a => w a (f a)) (mem_univ i), hprod,
      show f i = l from ite_eq_left rfl] at e
    exact mul_right_cancel₀ (prod_pos (fun a _ => hw a j)).ne' e
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
  choose a ha using fun i : ι => exists_ne i
  let b (i : ι) := w i (a i)
  have eq (j : ι) : (∏ i, b i) = b j * total w := by
    have e : (∏ i ∈ univ.erase j, b i) = ∏ i ∈ univ.erase j, w i j :=
      prod_congr rfl fun i hi => hrow i (a i) j (ha i).symm (mem_erase.mp hi).1
    rw [← star j, ← mul_prod_erase univ b (mem_univ j), e,
      ← mul_prod_erase univ (fun i => w i j) (mem_univ j), hd, one_mul]
  obtain ⟨l⟩ := ‹Nonempty ι›
  have hpos : 0 < total w := by rw [← star l]; exact prod_pos fun i _ => hw i l
  refine ⟨b l, hw _ _, fun i j hij => (hrow i j (a i) hij (ha i).symm).trans ?_⟩
  exact mul_right_cancel₀ hpos.ne' ((eq i).symm.trans (eq l))

end ApexTree

open ApexTree in
/-- Equality in the directed tree estimate forces one common weight on all
off-diagonal edges. The diagonal entries are not constrained. -/
theorem tree_det_rigidity (t : Matrix ι ι ℝ) (hc : 1 < Fintype.card ι)
    (ht : ∀ i j, i ≠ j → 0 < t i j)
    (he : ((Fintype.card ι : ℝ) ^ (Fintype.card ι - 1)) ^ Fintype.card ι *
      (∏ i, ∏ j ∈ univ.erase i, t i j) = |(treeMatrix t).det| ^ Fintype.card ι) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, i ≠ j → t i j = c := by
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by unfold d; positivity
  let w (i j : ι) := if i = j then 1 else t i j * d
  have hw (i j) : 0 < w i j := by
    by_cases hij : i = j
    · simp [w, hij]
    · simpa [w, hij] using mul_pos (ht i j hij) hd
  have hw1 (i) : w i i = 1 := ite_eq_left rfl
  have heq (i j) (hij : i ≠ j) : w i j / d = t i j := by
    simp [w, hij, hd.ne']
  have hm : treeMatrix (Matrix.of fun i j => w i j / d) = treeMatrix t := by
    ext i l
    simp only [treeMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, diagonal_apply]
    have hh : (∑ j ∈ univ.erase i, w i j / d) = ∑ j ∈ univ.erase i, t i j :=
      sum_congr rfl fun j hj => heq i j (mem_erase.mp hj).1.symm
    by_cases h : i = l
    · subst l
      rw [ite_eq_left rfl, ite_eq_left rfl, ← add_sum_erase univ _ (mem_univ i),
        ← add_sum_erase univ (t i) (mem_univ i), hh]
      ring
    · simp [h, heq i l h]
  have hh : (∏ i, ∏ j ∈ univ.erase i, w i j / d) = ∏ i, ∏ j ∈ univ.erase i, t i j :=
    prod_congr rfl fun i _ => prod_congr rfl fun j hj => heq i j (mem_erase.mp hj).1.symm
  rw [← hh, normalize w hw1, ← hm, ← total_eq w hw1, abs_of_nonneg (total_nonneg w hw)] at he
  obtain ⟨c, hpos, h⟩ := constant_weights w hw hw1 he hc
  exact ⟨c / d, div_pos hpos hd, fun i j hij => by rw [← h i j hij, heq i j hij]⟩

end PachSelection
