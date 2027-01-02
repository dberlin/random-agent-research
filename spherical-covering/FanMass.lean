module

public import OrthantPrice
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! Mass conservation in a complete simplicial fan. The chambers are actual
bases, and the link at a site is represented by freeing its coordinate. -/

open Module MeasureTheory Filter Set

namespace SphericalCovering

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Strictly positive basis coordinates. `equivFun` is `repr` as a function. -/
def basisInterior (b : Basis (Fin n) ℝ E) : Set E := b.equivFun ⁻¹' positiveCone n

/-- Positive basis coordinates except at the chosen site. -/
def basisFreed (b : Basis (Fin n) ℝ E) (i : Fin n) : Set E := b.equivFun ⁻¹' freedCone i

theorem open_basisInterior (b : Basis (Fin n) ℝ E) : IsOpen (basisInterior b) :=
  open_positiveCone.preimage b.equivFunL.continuous

theorem open_basisFreed (b : Basis (Fin n) ℝ E) (i : Fin n) : IsOpen (basisFreed b i) :=
  (open_freedCone i).preimage b.equivFunL.continuous

/-- We use only the ray case of face-to-face compatibility: a generating
site which lies in a closed chamber must be a generator of that chamber.
Generators on a shared ray are represented by the same vector, as for unit sites. -/
structure IsCompleteFan (B : I → Basis (Fin n) ℝ E) : Prop where
  complete : ∀ x : E, ∃ c, ∀ j, 0 ≤ (B c).equivFun x j
  disjoint : Pairwise (fun c d => Disjoint (basisInterior (B c)) (basisInterior (B d)))
  ray_face : ∀ a i c, (∀ j, 0 ≤ (B c).equivFun (B a i) j) → ∃ k, B c k = B a i

namespace IsCompleteFan

variable {B : I → Basis (Fin n) ℝ E} {v x : E}

/-- An interior link direction enters the chamber after translation far
along the incident ray. -/
theorem eventually_interior {b : Basis (Fin n) ℝ E} {i : Fin n}
    (hv : b i = v) (hx : x ∈ basisFreed b i) :
    ∀ᶠ t : ℝ in atTop, x + t • v ∈ basisInterior b := by
  subst v
  filter_upwards [eventually_gt_atTop (-b.equivFun x i)] with t ht
  intro j
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Basis.equivFun_self]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, mul_one]
    linarith
  · rw [ite_eq_right hij, mul_zero, add_zero]
    exact hx j (Ne.symm hij)

/-- Two distinct incident chamber-coordinate pairs cannot share an open
link direction: a common translate would be in two chamber interiors. -/
theorem freed_unique (hf : IsCompleteFan B) {p q : I × Fin n}
    (hp : B p.1 p.2 = v ∧ x ∈ basisFreed (B p.1) p.2)
    (hq : B q.1 q.2 = v ∧ x ∈ basisFreed (B q.1) q.2) : p = q := by
  obtain ⟨a, i⟩ := p
  obtain ⟨c, j⟩ := q
  obtain ⟨t, ht, ht'⟩ := ((eventually_interior hp.1 hp.2).and
    (eventually_interior hq.1 hq.2)).exists
  have hac : a = c := by
    by_contra hne
    exact Set.disjoint_left.mp (hf.disjoint hne) ht ht'
  subst c
  exact Prod.ext rfl ((B a).injective (hp.1.trans hq.1.symm))

/-- For a finite family of bases, a sufficiently far translate in direction
`v` lies only in closed chambers which already contain `v`. -/
theorem eventually_ray [Finite I] (B : I → Basis (Fin n) ℝ E) (x v : E) :
    ∀ᶠ t : ℝ in atTop, ∀ c j, 0 ≤ (B c).equivFun (x + t • v) j →
      0 ≤ (B c).equivFun v j := by
  refine eventually_all.mpr fun c => eventually_all.mpr fun j => ?_
  by_cases h : 0 ≤ (B c).equivFun v j
  · exact Eventually.of_forall fun _ _ => h
  have hn := neg_pos.mpr (lt_of_not_ge h)
  filter_upwards [eventually_gt_atTop ((B c).equivFun x j / -(B c).equivFun v j)] with t ht
  intro hx
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
  linarith only [(div_lt_iff₀ hn).mp ht, hx]

/-- Off the coordinate hyperplanes, a ray perturbation selects an incident
chamber with all non-freed coordinates strictly positive. -/
theorem freed_exists [Finite I] (hf : IsCompleteFan B) (hv : ∃ a i, B a i = v)
    (hx : ∀ c j, (B c).equivFun x j ≠ 0) :
    ∃ p : I × Fin n, B p.1 p.2 = v ∧ x ∈ basisFreed (B p.1) p.2 := by
  obtain ⟨a, i, rfl⟩ := hv
  obtain ⟨t, ht⟩ := (eventually_ray B x (B a i)).exists
  obtain ⟨c, hc⟩ := hf.complete (x + t • B a i)
  obtain ⟨k, hk⟩ := hf.ray_face a i c (fun j => ht c j (hc j))
  refine ⟨(c, k), hk, ?_⟩
  change x ∈ basisFreed (B c) k
  intro j hj
  have h := hc j
  rw [← hk, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Basis.equivFun_self, ite_eq_right (Ne.symm hj), mul_zero, add_zero] at h
  exact lt_of_le_of_ne h (hx c j).symm

variable [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [ν.IsAddHaarMeasure]

/-- A coordinate kernel is a proper subspace since the coordinate takes
value one on its own generator. All such kernels are null simultaneously. -/
theorem ae_regular [Finite I] (B : I → Basis (Fin n) ℝ E) (hμ : μ ≪ ν) :
    ∀ᵐ x ∂μ, ∀ c j, (B c).equivFun x j ≠ 0 := by
  refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun j => ?_
  have : FiniteDimensional ℝ E := (B c).finiteDimensional_of_finite
  have hn : LinearMap.ker ((B c).coord j) ≠ ⊤ := by
    intro he
    have hm : B c j ∈ LinearMap.ker ((B c).coord j) := by rw [he]; trivial
    rw [LinearMap.mem_ker, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same] at hm
    exact one_ne_zero hm
  rw [ae_iff]
  apply hμ
  have he : {a | ¬ (B c).equivFun a j ≠ 0} = (LinearMap.ker ((B c).coord j) : Set E) := by
    ext a
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, Basis.coord_apply,
      Basis.equivFun_apply, not_not]
  rw [he]
  exact Measure.addHaar_submodule ν _ hn

theorem interior_partition [Finite I] (hf : IsCompleteFan B) (hμ : μ ≪ ν) :
    ∀ᵐ x ∂μ, ∃! c, x ∈ basisInterior (B c) := by
  filter_upwards [ae_regular B hμ] with x hx
  obtain ⟨c, hc⟩ := hf.complete x
  have hi : x ∈ basisInterior (B c) := fun j => lt_of_le_of_ne (hc j) (hx c j).symm
  exact ⟨c, hi, fun d hd => by_contra fun hne => Set.disjoint_left.mp (hf.disjoint hne) hd hi⟩

theorem freed_partition [Finite I] (hf : IsCompleteFan B) (hμ : μ ≪ ν)
    (hv : ∃ a i, B a i = v) :
    ∀ᵐ x ∂μ, ∃! p : I × Fin n, B p.1 p.2 = v ∧ x ∈ basisFreed (B p.1) p.2 := by
  filter_upwards [ae_regular B hμ] with x hx
  obtain ⟨p, hp⟩ := hf.freed_exists hv hx
  exact ⟨p, hp, fun _ hq => hf.freed_unique hq hp⟩

variable [Fintype I] [IsProbabilityMeasure μ]

omit [NormedSpace ℝ E] in
private theorem partition_sum {J : Type*} [Fintype J] (s : J → Set E)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) (ho : ∀ i, IsOpen (s i))
    (hp : ∀ᵐ x ∂μ, ∃! i, x ∈ s i) : ∑ i, μ.real (s i) = 1 := by
  have he : (⋃ i, s i) =ᵐ[μ] Set.univ := by
    filter_upwards [hp] with x hx
    exact iff_of_true (Set.mem_iUnion.mpr hx.exists) (Set.mem_univ x)
  rw [← measureReal_iUnion_fintype hd (fun i => (ho i).measurableSet),
    measureReal_congr he, probReal_univ]

theorem interior_sum (hf : IsCompleteFan B) (hμ : μ ≪ ν) :
    ∑ c, μ.real (basisInterior (B c)) = 1 :=
  partition_sum _ hf.disjoint (fun _ => open_basisInterior _) (hf.interior_partition hμ)

open scoped Classical in
/-- The freed cones count exactly one ambient probability mass at each site. -/
theorem freed_sum (hf : IsCompleteFan B) (hμ : μ ≪ ν) (hv : ∃ a i, B a i = v) :
    (∑ c, ∑ i, if B c i = v then μ.real (basisFreed (B c) i) else 0) = 1 := by
  let s (p : I × Fin n) := {x : E | B p.1 p.2 = v ∧ x ∈ basisFreed (B p.1) p.2}
  have hs (p : I × Fin n) : s p = if B p.1 p.2 = v then basisFreed (B p.1) p.2 else ∅ := by
    by_cases h : B p.1 p.2 = v <;> simp [s, h]
  have hd : Pairwise (fun p q => Disjoint (s p) (s q)) := by
    intro p q hne
    exact Set.disjoint_left.mpr fun _ hp hq => hne (hf.freed_unique hp hq)
  have ho (p : I × Fin n) : IsOpen (s p) := by
    rw [hs]
    split
    · exact open_basisFreed _ _
    · exact isOpen_empty
  have he := partition_sum s hd ho (hf.freed_partition hμ hv)
  rw [Fintype.sum_prod_type] at he
  simpa only [hs, apply_ite (μ.real), measureReal_empty] using he

end IsCompleteFan
end
end SphericalCovering
