module

public import CoverReduction
public import CoverStatement
public import RegularRidge
public import Triangulation

@[expose] public section

namespace SphericalCovering

open Module Finset Real
open scoped RealInnerProductSpace

variable {n : ℕ} {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : ι → E} {r K : ℝ}

/-- The integral normalization agrees coefficient by coefficient with that of
an actual chamber with constant off-diagonal inner product. -/
theorem RegularChamber.form_eq {b : Basis (Fin n) ℝ E} (h : RegularChamber b K) :
    basisForm b = regularForm n K := by
  let a := (K-1)/(n-1 : ℝ)
  have he (i j : Fin n) : ⟪b i, b j⟫ = (if j = i then 1-a else 0) + a := by
    rw [h i j]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij, a]
  funext x
  rw [basisForm, Basis.equivFun_symm_apply, siteGram_sum]
  simp only [regularForm, he, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, ← mul_assoc, ← sq]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  unfold a
  ring

/-- In particular this witness is a basis of actual sites, not an arbitrary
simplex in a cap. It need not be unique. -/
def LocalWitness (n : ℕ) (v : ι → E) (r : ℝ) : Prop :=
  ∃ b : Basis (Fin n) ℝ E, (∀ i, b i ∈ Set.range v) ∧ (∀ i, ‖b i‖ = 1) ∧
    SignedCondition b r ∧ ¬ RegularChamber b (capParameter n r) ∧
    price (basisForm b) ≤ regularPrice n (capParameter n r)

variable [Fintype ι] [Nonempty ι] [FiniteDimensional ℝ E]

/-- The unconditional geometric reduction: from any putative failure of
strictness, manufacture a *nonregular* counterexample to local comparison. -/
theorem UnitCapCover.local_witness (hc : UnitCapCover v r) (hd : finrank ℝ E = n)
    (hn : 41 ≤ n) (hr : r ∈ Set.Ioo 0 (π/2)) (hk : 1 < capParameter n r)
    (hfail : (Fintype.card ι : ℝ) ≤ regularPrice n (capParameter n r)) :
    LocalWitness n v r := by
  classical
  let _ := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hp := Real.pi_pos
  have hcos := Real.cos_pos_of_mem_Ioo (show r ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [hr.1], hr.2⟩)
  obtain ⟨m, B, hs⟩ := hc.exists_supported_fan (by linarith [hr.2]) hcos hd (by omega)
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ha := div_pos (sub_pos.mpr hk) (sub_pos.mpr hn')
  have hex : ∃ c, ¬ RegularChamber (B c) (capParameter n r) := by
    by_contra! hall
    exact hs.fan.regular_impossible hs.faces hn ha hall
  by_contra hnone
  have strict (c : Fin m) (h : ¬ RegularChamber (B c) (capParameter n r)) :
      regularPrice n (capParameter n r) < price (basisForm (B c)) := by
    apply lt_of_not_ge
    intro he
    apply hnone
    refine ⟨B c, hs.sites c, ?_, hs.signed hc ⟨hr.1.le, hr.2.le⟩ c, h, he⟩
    intro i
    obtain ⟨j, hj⟩ := hs.sites c i
    rw [← hj, hc.1]
  obtain ⟨c, h⟩ := hex
  apply hfail.not_gt
  refine hs.strict (fun d => ?_) ⟨c, strict c h⟩
  by_cases hd' : RegularChamber (B d) (capParameter n r)
  · rw [hd'.form_eq]
    exact le_rfl
  · exact (strict d hd').le

/-- Neither alternative assumes a local or a frame inequality. The split is
between domains, not a claim that every frame comparison holds chamberwise. -/
theorem UnitCapCover.failure_ranges (hc : UnitCapCover v r) (hd : finrank ℝ E = n)
    (hn : 41 ≤ n) (hr : r ∈ Set.Ioo 0 (π/2)) (hk : 1 < capParameter n r)
    (hfail : (Fintype.card ι : ℝ) ≤ regularPrice n (capParameter n r)) :
    (LocalRange n (capParameter n r) ∧ LocalWitness n v r) ∨ FrameRange n (capParameter n r) := by
  exact (radius_partition hn hk).imp_left fun h => ⟨h, hc.local_witness hd hn hr hk hfail⟩

end SphericalCovering
