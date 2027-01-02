module

public import DualOptimizer
public import FanData
public import PerturbedBases

@[expose] public section

/-! The normal fan of a generically perturbed polar polytope. Its rays are
original sites; the perturbation is small enough that every chamber still
lies over an exposed face of the original hull. -/

namespace SphericalCovering

open Module Finset
open scoped RealInnerProductSpace

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v : ι → E} {w : ι → ℝ} {r : ℝ}

namespace Triangulation

/-- A linear objective is the same linear combination of its values on the
rays as the objective vector is of the rays. -/
private theorem evaluate (b : Basis (Fin n) ℝ E) (L : E →ₗ[ℝ] ℝ) (x : E) :
    L x = ∑ i, b.equivFun x i * L (b i) := by
  calc
    L x = L (∑ i, b.equivFun x i • b i) := congrArg L (b.sum_equivFun x).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

private theorem ray_le (c d : Candidate v n) (hd : d.feasible w) (i : Fin n) :
    d.form w (c.basis i) ≤ c.form w (c.basis i) := by
  rw [c.tight, c.site]
  exact hd _

/-- In a common closed cone the two objectives agree; the inequalities on
rays must therefore be tight wherever the coordinate is strictly positive. -/
private theorem equality_on_positive (c d : Candidate v n) (hc : c.feasible w)
    (hd : d.feasible w) {x : E} (hx : ∀ i, 0 ≤ c.basis.equivFun x i)
    (hy : ∀ i, 0 ≤ d.basis.equivFun x i) {i : Fin n} (hi : 0 < c.basis.equivFun x i) :
    d.form w (c.basis i) = c.form w (c.basis i) := by
  have h₁ : c.form w x ≤ d.form w x := by
    rw [evaluate d.basis (c.form w) x, evaluate d.basis (d.form w) x]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ray_le d c hc j) (hy j)
  by_contra hne
  have h₂ : d.form w x < c.form w x := by
    rw [evaluate c.basis (d.form w) x, evaluate c.basis (c.form w) x]
    exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (ray_le c d hd j) (hx j))
      ⟨i, mem_univ i, mul_lt_mul_of_pos_left (lt_of_le_of_ne (ray_le c d hd i) hne) hi⟩
  exact h₂.not_ge h₁

/-- Discard repetitions of the same dual vertex (for example from reordering
its basis). Index the remaining forms by a single finite ordinal. -/
private theorem enumerate [Fintype ι] (v : ι → E) (n : ℕ) (w : ι → ℝ) :
    ∃ m : ℕ, ∃ C : Fin m → Candidate v n, (∀ i, (C i).feasible w) ∧
      Function.Injective (fun i => (C i).form w) ∧
      ∀ c : Candidate v n, c.feasible w → ∃ i, (C i).form w = c.form w := by
  let A := {c : Candidate v n // c.feasible w}
  let L : A → (E →ₗ[ℝ] ℝ) := fun c => c.1.form w
  let R := Set.range L
  let : Fintype R := (Set.finite_range L).fintype
  let f := (Fintype.equivFin R).symm
  have hex : ∀ i, ∃ c : A, L c = (f i).val := fun i => (f i).property
  choose s hs using hex
  refine ⟨Fintype.card R, fun i => (s i).1, fun i => (s i).2, ?_, ?_⟩
  · intro i j hij
    exact f.injective (Subtype.ext ((hs i).symm.trans (hij.trans (hs j))))
  · intro c hc
    let a : A := ⟨c, hc⟩
    obtain ⟨i, hi⟩ := f.surjective (⟨L a, a, rfl⟩ : R)
    exact ⟨i, (hs i).trans (congrArg Subtype.val hi)⟩

variable [Fintype ι] [FiniteDimensional ℝ E]

/-- Decreasing a single basis value gives an admissible direction on
all tight constraints, by genericity. The first-order test extracts that
coordinate of the objective vector. -/
private theorem coordinates (hw : Good v n w) (c : Candidate v n) {z x : E}
    (hz : ∀ j, ⟪z, v j⟫ ≤ w j)
    (hmax : ∀ y : E, (∀ j, ⟪y, v j⟫ ≤ w j) → ⟪y, x⟫ ≤ ⟪z, x⟫)
    (he : c.form w = innerₗ E z) (i : Fin n) : 0 ≤ c.basis.equivFun x i := by
  obtain ⟨d, hd⟩ := represent_form (-c.basis.coord i)
  have hdir (j : ι) (hj : ⟪z, v j⟫ = w j) : ⟪d, v j⟫ ≤ 0 := by
    have ht : c.form w (v j) = w j := by rw [he]; exact hj
    obtain ⟨k, rfl⟩ := hw.generic c j ht
    rw [hd, LinearMap.neg_apply, neg_nonpos, ← c.site]
    change 0 ≤ c.basis.equivFun (c.basis k) i
    rw [Basis.equivFun_self]
    split <;> norm_num
  have h := dual_direction_nonpos hz hmax hdir
  rw [hd, LinearMap.neg_apply, neg_nonpos] at h
  exact h

private theorem complete [Nonempty ι] (hc : UnitCapCover v r) (hr : r ≤ Real.pi)
    (hpos : 0 < Real.cos r) (hn : finrank ℝ E = n) (hw : Good v n w)
    {m : ℕ} {C : Fin m → Candidate v n}
    (hall : ∀ c : Candidate v n, c.feasible w → ∃ i, (C i).form w = c.form w) (x : E) :
    ∃ i, ∀ j, 0 ≤ (C i).basis.equivFun x j := by
  obtain ⟨z, f, b, hb, hz, ht, hmax⟩ := exists_tight_basis hc hr hpos hn w hw.pos x
  let c : Candidate v n := ⟨f, b, hb⟩
  have he : c.form w = innerₗ E z := by
    apply c.basis.ext
    intro i
    rw [c.tight, c.site]
    change w (f i) = ⟪z, v (f i)⟫
    rw [← hb, ht]
  have hf : c.feasible w := fun j => by rw [he]; exact hz j
  obtain ⟨i, hi⟩ := hall c hf
  exact ⟨i, coordinates hw (C i) hz hmax (hi.trans he)⟩

/-- Every closed cone is a domain of optimality. Shared optimality forces
all rays with nonzero coefficients to be common, even on lower-dimensional
intersections. -/
theorem supported [Nonempty ι] (hc : UnitCapCover v r) (hr : r ≤ Real.pi)
    (hpos : 0 < Real.cos r) (hn : finrank ℝ E = n) (hw : Good v n w) :
    ∃ m : ℕ, ∃ B : Fin m → Basis (Fin n) ℝ E, SupportedFan v B := by
  obtain ⟨m, C, hf, hinj, hall⟩ := enumerate v n w
  let B := fun i => (C i).basis
  have hface : FanFaceToFace B := by
    intro a b x hx hy i hi
    have ht := equality_on_positive (C a) (C b) (hf a) (hf b) hx hy hi
    rw [(C a).tight, (C a).site] at ht
    obtain ⟨j, hj⟩ := hw.generic (C b) _ ht
    exact ⟨j, ((C b).site j).trans ((congrArg v hj).trans ((C a).site i).symm)⟩
  have hdis : Pairwise (fun a b => Disjoint (basisInterior (B a)) (basisInterior (B b))) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hab
    apply hinj
    apply (C a).basis.ext
    intro i
    exact (equality_on_positive (C a) (C b) (hf a) (hf b)
      (fun k => (hx k).le) (fun k => (hy k).le) (hx i)).symm
  refine ⟨m, B, ⟨complete hc hr hpos hn hw hall, hdis, ?_⟩, hface,
    fun i j => ⟨(C i).1 j, ((C i).site j).symm⟩, fun i => hw.support (C i) (hf i)⟩
  intro a i b hb
  apply hface a b (B a i) _ hb i
  · rw [Basis.equivFun_self, ite_eq_left rfl]; exact zero_lt_one
  · intro j
    rw [Basis.equivFun_self]
    split <;> norm_num

end Triangulation

/-- Every finite acute cap cover admits a complete, face-to-face simplicial
fan with original site generators. Each chamber has one unperturbed support
plane at height one, so the signed Gram inequality applies on the chamber. -/
theorem UnitCapCover.exists_supported_fan [Fintype ι] [Nonempty ι] [FiniteDimensional ℝ E]
    (hc : UnitCapCover v r) (hr : r ≤ Real.pi) (hpos : 0 < Real.cos r)
    (hn : finrank ℝ E = n) (_hnpos : 0 < n) :
    ∃ m : ℕ, ∃ B : Fin m → Basis (Fin n) ℝ E, SupportedFan v B := by
  obtain ⟨w, hw⟩ := Triangulation.exists_good v n
  exact Triangulation.supported hc hr hpos hn hw

end
end SphericalCovering
