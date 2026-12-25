import HilbertDimBase
import HilbertSeries

noncomputable section
namespace SliceCore.Block.Rectangular.HilbertSeries
open MvPolynomial Module Finset

variable {V F : Type} [Fintype V] [Field F]

/-- The coordinate ideal killing the variables selected by a cover. -/
def coordinateIdeal (F : Type) [Field F] (C : Finset V) : Ideal (MvPolynomial V F) :=
  Ideal.span (MvPolynomial.X '' (C : Set V))

attribute [local instance] finiteGraded

private def piece (B : Ideal (MvPolynomial V F)) (j d : ℕ) :=
  if j ≤ d then (homogeneousSubmodule V F (d-j)).map (Ideal.Quotient.mkₐ F B).toLinearMap else ⊥

omit [Fintype V] in
private theorem piece_pos (B : Ideal (MvPolynomial V F)) {j d : ℕ} (hj : j ≤ d) :
    piece B j d = (homogeneousSubmodule V F (d-j)).map (Ideal.Quotient.mkₐ F B).toLinearMap :=
  ite_eq_left hj

omit [Fintype V] in
private theorem piece_neg (B : Ideal (MvPolynomial V F)) {j d : ℕ} (hj : ¬ j ≤ d) :
    piece B j d = ⊥ := ite_eq_right hj

local instance finitePiece (B : Ideal (MvPolynomial V F)) (j d : ℕ) :
    Module.Finite F (piece B j d) := by
  by_cases hj : j ≤ d
  · rw [piece_pos B hj]; infer_instance
  · rw [piece_neg B hj]; infer_instance

omit [Fintype V] in
private theorem piece_dim (B : Ideal (MvPolynomial V F)) (j d : ℕ) :
    finrank F (piece B j d) = shift j (dim B) d := by
  by_cases hj : j ≤ d
  · rw [piece_pos B hj, shift, ite_eq_left hj]; rfl
  · rw [piece_neg B hj, shift, ite_eq_right hj, finrank_bot]

omit [Fintype V] in
/-- In each summand only the degree complementary to its generator matters. -/
private theorem component_hit {I B : Ideal (MvPolynomial V F)} {f : MvPolynomial V F}
    {j : ℕ} (hf : f.IsHomogeneous j) (L : (MvPolynomial V F ⧸ B) →ₗ[F] (MvPolynomial V F ⧸ I))
    (hL : ∀ a, L (Ideal.Quotient.mkₐ F B a) = Ideal.Quotient.mkₐ F I (a * f))
    (a : MvPolynomial V F) (d : ℕ) :
    Ideal.Quotient.mkₐ F I (homogeneousComponent d (a * f)) ∈
      LinearMap.range (L.domRestrict (piece B j d)) := by
  rw [← sum_homogeneousComponent a, sum_mul, map_sum, map_sum]
  apply Submodule.sum_mem
  intro r _
  have hr := (homogeneousComponent_isHomogeneous r a).mul hf
  rw [homogeneousComponent_of_mem (show homogeneousComponent r a * f ∈
    homogeneousSubmodule V F (r+j) from hr)]
  split_ifs
  · have eq : d-j = r := by omega
    refine ⟨⟨Ideal.Quotient.mkₐ F B (homogeneousComponent r a), ?_⟩, hL _⟩
    rw [piece_pos B (by omega : j ≤ d), eq]
    exact ⟨_, homogeneousComponent_mem r a, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _

/-- A finite set of homogeneous elements spanning every homogeneous member
of `A` suffices. We do not require all elements of `A` to split in `A`. -/
private theorem product_step (I A B : Ideal (MvPolynomial V F)) (incl : I ≤ A) (prod : B * A ≤ I) :
    ∃ (K : Type) (_ : Fintype K) (δ : K → ℕ),
      ∀ d, dim I d ≤ dim A d + ∑ k, shift (δ k) (dim B) d := by
  classical
  let S := {p : MvPolynomial V F | p ∈ A ∧ ∃ j, p.IsHomogeneous j}
  obtain ⟨s, sub, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial V F) S).mp (IsNoetherian.noetherian _)
  choose δ deg using fun k : s => (sub k.property).2
  let q := (Ideal.Quotient.mkₐ F I).toLinearMap
  let b := (Ideal.Quotient.mkₐ F B).toLinearMap
  have surj : Function.Surjective b := Ideal.Quotient.mk_surjective
  let g (k : s) := q.comp (LinearMap.mulRight F k.val)
  have kill (k : s) : LinearMap.ker b ≤ LinearMap.ker (g k) := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le.mp prod x
      (Ideal.Quotient.eq_zero_iff_mem.mp hx) k.val (sub k.property).1)
  let L (k : s) := b.liftOfSurjective surj ⟨g k, kill k⟩
  have eval (k : s) (a) : L k (b a) = q (a * k.val) := LinearMap.equivOfSurjective_apply surj (kill k)
  refine ⟨s, inferInstance, δ, fun d => ?_⟩
  let P := (homogeneousSubmodule V F d).map q
  let r := (Ideal.Quotient.factorₐ F incl).toLinearMap.domRestrict P
  let M : (∀ k : s, piece B (δ k) d) →ₗ[F] (MvPolynomial V F ⧸ I) := {
    toFun x := ∑ k, L k (x k)
    map_add' x y := by simp [sum_add_distrib]
    map_smul' c x := by simp [smul_sum] }
  have cover : (LinearMap.ker r).map P.subtype ≤ LinearMap.range M := by
    rintro _ ⟨⟨x, hx⟩, hk, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hx
    have ha : p ∈ A := Ideal.Quotient.eq_zero_iff_mem.mp hk
    have mem : p ∈ Submodule.span (MvPolynomial V F) (s : Set (MvPolynomial V F)) := by
      rw [← span]
      exact Submodule.subset_span ⟨ha, d, hp⟩
    obtain ⟨a, rep⟩ := Submodule.mem_span_finset'.mp mem
    choose u hu using fun k : s => component_hit (I := I) (B := B) (deg k) (L k) (eval k) (a k) d
    refine ⟨u, ?_⟩
    change (∑ k : s, L k (u k)) = q p
    have term (k : s) : L k (u k) = q (homogeneousComponent d (a k * k.val)) := hu k
    simp only [smul_eq_mul] at rep
    rw [sum_congr rfl (fun k _ => term k), ← map_sum, ← map_sum, rep,
      homogeneousComponent_eq_self (show p.IsHomogeneous d from hp)]
  have bound := (Submodule.finrank_mono cover).trans M.finrank_range_le
  rw [Submodule.finrank_map_subtype_eq, finrank_pi_fintype] at bound
  simp only [piece_dim] at bound
  have rank := r.finrank_range_add_finrank_ker
  dsimp only [r, P] at rank
  rw [LinearMap.range_domRestrict, ← Submodule.map_comp] at rank
  exact rank.ge.trans (Nat.add_le_add_left bound _)

private theorem filtration_aux (I : Ideal (MvPolynomial V F)) (L : List (Finset V)) :
    ∃ (K : Type) (_ : Fintype K) (δ : K → ℕ) (C : K → Finset V), (∀ k, C k ∈ L) ∧
      ∀ d, dim (I ⊔ (L.map (coordinateIdeal F)).prod) d ≤
        ∑ k, shift (δ k) (dim (I ⊔ coordinateIdeal F (C k))) d := by
  induction L with
  | nil =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun k => isEmptyElim k, fun d => ?_⟩
    simp only [List.map_nil, List.prod_nil, Ideal.one_eq_top, sup_top_eq, sum_of_isEmpty]
    have zero : (Ideal.Quotient.mkₐ F (⊤ : Ideal (MvPolynomial V F))).toLinearMap = 0 := by
      ext p
      exact Ideal.Quotient.eq_zero_iff_mem.mpr Submodule.mem_top
    simp [dim, zero]
  | cons c L ih =>
    obtain ⟨K, _, δ, C, mem, bound⟩ := ih
    let A := coordinateIdeal F c
    let B := (L.map (coordinateIdeal F)).prod
    have prod : (I ⊔ B) * (I ⊔ A) ≤ I ⊔ A * B := by
      rw [Ideal.sup_mul, Ideal.mul_sup B, mul_comm B A]
      exact sup_le (Ideal.mul_le_left.trans le_sup_left)
        (sup_le (Ideal.mul_le_right.trans le_sup_left) le_sup_right)
    obtain ⟨J, _, ε, step⟩ := product_step (I ⊔ A * B) (I ⊔ A) (I ⊔ B)
      (sup_le_sup_left Ideal.mul_le_left _) prod
    refine ⟨Unit ⊕ J × K, inferInstance, Sum.elim (fun _ => 0) (fun jk => ε jk.1 + δ jk.2),
      Sum.elim (fun _ => c) (fun jk => C jk.2), ?_, fun d => ?_⟩
    · rintro (_ | ⟨j, k⟩)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem k)
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
    apply (step d).trans
    refine Nat.add_le_add le_rfl (sum_le_sum fun j _ => ?_)
    by_cases hj : ε j ≤ d
    · have cutoff (k : K) : ε j + δ k ≤ d ↔ δ k ≤ d - ε j := by omega
      simpa only [Sum.elim_inr, shift, ite_eq_left hj, cutoff, Nat.sub_sub] using bound (d - ε j)
    · simp only [shift, ite_eq_right hj, Nat.zero_le]

/-- Theorem 26: a product of coordinate ideals in the row ideal gives a
finite shifted Hilbert-series upper bound. The shifts and multiplicities are
chosen before the degree. The argument also covers nonhomogeneous ideals. -/
theorem filtration (I : Ideal (MvPolynomial V F)) (L : List (Finset V))
    (prod : (L.map (coordinateIdeal F)).prod ≤ I) :
    ∃ (K : Type) (_ : Fintype K) (δ : K → ℕ) (C : K → Finset V), (∀ k, C k ∈ L) ∧
      ∀ d, dim I d ≤ ∑ k, shift (δ k) (dim (I ⊔ coordinateIdeal F (C k))) d := by
  simpa only [sup_eq_left.mpr prod] using filtration_aux I L

#check coordinateIdeal
#print axioms coordinateIdeal
#check filtration
#print axioms filtration
end SliceCore.Block.Rectangular.HilbertSeries
