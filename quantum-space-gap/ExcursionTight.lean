module
public import AcceptCap
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Excursion-count Lemma 4 and Hermitian boundary tightening.

1. `excursionValue_mono_b`: monotonicity of `excursionValue` in the per-excursion
   step budget `b` (in the PSD cone and in expectation).
2. `CappedInstrument.cut_packing_excursions` and `WorkMachine.cut_bound_excursions`:
   excursion-count Lemma 4 for instruments and machines using a common finite
   excursion-length truncation `B := Finset.univ.sup b`.
3. `HermBoundary`: restriction of the boundary space to Hermitian observables,
   with exact real dimension `d * q ^ 2 + 2`, yielding the tightened exponent
   `(d * q ^ 2 + 2) ^ 2` in `CappedInstrument.cut_packing_excursions_herm` and
   `WorkMachine.cut_bound_excursions_herm`. -/

@[expose] public section
namespace QuantumSpaceGap
open Matrix Finset ComplexOrder Module
open scoped Matrix.Norms.L2Operator
noncomputable section

/-! ## Monotonicity of `Renewal.Q` and `excursionValue` in the step budget `b` -/

namespace Renewal
variable {V : Type*} [AddCommGroup V] {C : AddSubmonoid V} {D O : V →+ V}

theorem Q_mono_b (hD : ∀ v ∈ C, D v ∈ C) (hO : ∀ v ∈ C, O v ∈ C)
    {u : V} (hu : u ∈ C) {b b' : ℕ} (hle : b ≤ b') (m : ℕ) :
    Q D O b' u m - Q D O b u m ∈ C := by
  induction m with
  | zero => simp [Q]
  | succ m ih =>
    let w' := u + O (Q D O b' u m)
    let w := u + O (Q D O b u m)
    have hw' : w' ∈ C := C.add_mem hu (hO _ (Q_mem hD hO hu b' m))
    have hdiff : w' = w + O (Q D O b' u m - Q D O b u m) := by
      simp only [w', w, map_sub]
      abel
    have split : Q D O b' u (m + 1) - Q D O b u (m + 1) =
        (N D w' b' - N D w' b) + N D (O (Q D O b' u m - Q D O b u m)) b := by
      have hN : N D w' b = N D w b + N D (O (Q D O b' u m - Q D O b u m)) b := by
        rw [hdiff, N_add]
      change N D w' b' - N D w b = _
      rw [hN]
      abel
    rw [split]
    exact C.add_mem (N_mono hD hw' hle) (N_mem hD (hO _ ih) b)

end Renewal

namespace CappedInstrument
variable {α : Type} {d q o k : ℕ} (C : CappedInstrument α d q o k)

/-- Increasing the per-excursion step budget `b` increases `excursionValue` in the PSD cone. -/
theorem excursionValue_mono_b (p z : List α) {b b' : ℕ} (hle : b ≤ b') (m : ℕ) :
    C.excursionValue p z b' m - C.excursionValue p z b m ∈ psd d q :=
  Renewal.Q_mono_b (fun _ hv => C.moveOp_mem _ _ hv) (fun _ hv => C.moveOp_mem _ _ hv)
    (C.exitObs_mem _) hle m

/-- Increasing the per-excursion step budget `b` increases the initial-state expectation
of `excursionValue`. -/
theorem excursionValue_trace_mono_b {ψ : Fin q → ℂ} (hψ : C.initial = vecMulVec ψ (star ψ))
    (p z : List α) {b b' : ℕ} (hle : b ≤ b') (m : ℕ) :
    (C.initial * C.excursionValue p z b m 0 C.start).trace.re ≤
      (C.initial * C.excursionValue p z b' m 0 C.start).trace.re :=
  C.pure_mono hψ (C.excursionValue_mono_b p z hle m)

private theorem excursionScore_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {start : E} {accept : E →L[ℝ] ℝ} {L R : E →L[ℝ] E}
    (hs : ‖start‖ ≤ 1) (ha : ‖accept‖ ≤ 1) (hl : ‖L‖ ≤ 1) (hr : ‖R‖ ≤ 1) (K : ℕ) :
    excursionScore start accept K L R ≤ 1 := by
  have contract {A : E →L[ℝ] E} (hA : ‖A‖ ≤ 1) (v : E) : ‖A v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using A.le_of_opNorm_le hA v
  have hpow (k : ℕ) : ‖((R * L) ^ k) start‖ ≤ 1 := by
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (contract hr _).trans ((contract hl _).trans ih)
  unfold excursionScore
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  simpa only [one_mul] using accept.le_of_opNorm_le_of_le ha (hpow K)

theorem excursionValue_trace_bddAbove {ψ : Fin q → ℂ} (hψ : C.initial = vecMulVec ψ (star ψ))
    (p z : List α) (K : ℕ) :
    BddAbove (Set.range fun b => (C.initial * C.excursionValue p z b (2 * K) 0 C.start).trace.re) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨b, rfl⟩
  dsimp only
  rw [← C.score_eq p z b K]
  exact excursionScore_le_one startVec_norm initCLM_norm
    (C.rightCLM_norm z b) (C.leftCLM_norm p hψ b) K

/-- **Excursion-count Lemma 4 for instruments** (over the full complex boundary space).
If each diagonal word `p i ++ z i` achieves exit probability at least `ε + η` in the
supremum over per-excursion step budgets `b` with `2 * K` excursions, and no crossed word
`p i ++ z j` ever exits with probability more than `ε`, then `|ι| ≤ (1 + 4 K / η) ^ (dim Boundary)²`. -/
theorem cut_packing_excursions {ι : Type*} [Fintype ι] {ψ : Fin q → ℂ}
    (hψ : C.initial = vecMulVec ψ (star ψ)) (p z : ι → List α) {K : ℕ} (hK : 0 < K)
    {ε η : ℝ} (hη : 0 < η)
    (diag : ∀ i, ε + η ≤ ⨆ b, (C.initial * C.excursionValue (p i) (z i) b (2 * K) 0 C.start).trace.re)
    (cross : ∀ i j, i ≠ j → ∀ T', ∑ t ∈ range T', C.exitMass (p i ++ z j) t ≤ ε) :
    (Fintype.card ι : ℝ) ≤ (1 + 4 * K / η) ^ (finrank ℝ (Boundary d q) ^ 2) := by
  have hD (u : List α) (ok : ℕ → ℕ → Prop) [DecidableRel ok] :
      ∀ v ∈ psd d q, C.moveOp u ok v ∈ psd d q := fun v hv => C.moveOp_mem u ok hv
  have hex : ∀ i, ∃ b, ε + η / 2 ≤
      (C.initial * C.excursionValue (p i) (z i) b (2 * K) 0 C.start).trace.re := by
    intro i
    have hlt : ε + η / 2 <
        ⨆ b, (C.initial * C.excursionValue (p i) (z i) b (2 * K) 0 C.start).trace.re :=
      lt_of_lt_of_le (by linarith) (diag i)
    obtain ⟨b, hb⟩ := exists_lt_of_lt_ciSup hlt
    exact ⟨b, hb.le⟩
  choose b hb using hex
  let B : ℕ := Finset.univ.sup b
  have hdiagB (i : ι) :
      ε + η / 2 ≤ excursionScore (startVec d q) (initCLM d q) K
        (C.rightCLM (z i) B) (C.leftCLM (p i) B) := by
    rw [C.score_eq]
    exact (hb i).trans (C.excursionValue_trace_mono_b hψ (p i) (z i)
      (Finset.le_sup (Finset.mem_univ i)) (2 * K))
  have hcrossB (i j : ι) (ne : i ≠ j) :
      excursionScore (startVec d q) (initCLM d q) K (C.rightCLM (z i) B) (C.leftCLM (p j) B) ≤ ε := by
    rw [C.score_eq]
    refine le_trans ?_ (cross j i ne.symm (2 * K * B))
    rw [C.cumulative_exit (p j ++ z i) (p j).length (2 * K * B)]
    exact C.pure_mono hψ (Renewal.excursions_le_steps (hD _ _) (hD _ _) (C.exitObs_mem _) B (2 * K))
  exact excursion_packing (fun i => C.rightCLM (z i) B) (fun i => C.leftCLM (p i) B)
    (startVec d q) (initCLM d q) hK hη
    (fun i => C.rightCLM_norm (z i) B) (fun i => C.leftCLM_norm (p i) hψ B)
    startVec_norm initCLM_norm hdiagB hcrossB

/-! ## Hermitian boundary space and exact dimension `d * q ^ 2 + 2` -/

/-- Real submodule of Hermitian `q × q` complex matrices. -/
def HermMat (q : ℕ) : Submodule ℝ (Matrix (Fin q) (Fin q) ℂ) where
  carrier := {A | A.IsHermitian}
  add_mem' hA hB := hA.add hB
  zero_mem' := isHermitian_zero
  smul_mem' r A hA := by
    change ((r : ℂ) • A).IsHermitian
    rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- Real submodule of `Fin d`-indexed Hermitian `q × q` complex matrices. -/
def HermEnsemble (d q : ℕ) : Submodule ℝ (Fin d → Matrix (Fin q) (Fin q) ℂ) where
  carrier := {X | ∀ c, (X c).IsHermitian}
  add_mem' hX hY c := (hX c).add (hY c)
  zero_mem' _ := isHermitian_zero
  smul_mem' r X hX c := by
    change ((r : ℂ) • X c).IsHermitian
    rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hX c).eq]

/-- Real linear equivalence between Hermitian `q × q` complex matrices and `q × q` real matrices:
store the real part on and above the diagonal, and the imaginary part strictly below. -/
def hermMatEquiv (q : ℕ) : HermMat q ≃ₗ[ℝ] Matrix (Fin q) (Fin q) ℝ where
  toFun A i j := if i ≤ j then (A.1 i j).re else (A.1 i j).im
  map_add' A B := by
    ext i j
    change (if i ≤ j then (A.1 i j + B.1 i j).re else (A.1 i j + B.1 i j).im) =
      (if i ≤ j then (A.1 i j).re else (A.1 i j).im) +
        (if i ≤ j then (B.1 i j).re else (B.1 i j).im)
    by_cases h : i ≤ j <;> simp [h]
  map_smul' r A := by
    ext i j
    change (if i ≤ j then ((r : ℂ) * A.1 i j).re else ((r : ℂ) * A.1 i j).im) =
      r * (if i ≤ j then (A.1 i j).re else (A.1 i j).im)
    by_cases h : i ≤ j <;> simp [h]
  invFun M :=
    ⟨Matrix.of fun i j =>
      if i < j then ⟨M i j, -M j i⟩
      else if i = j then ⟨M i i, 0⟩
      else ⟨M j i, M i j⟩, by
      ext i j
      simp only [conjTranspose_apply, Matrix.of_apply, Complex.star_def]
      by_cases h1 : i < j
      · have h2 : ¬ j < i := not_lt.mpr h1.le
        have h3 : j ≠ i := ne_of_gt h1
        apply Complex.ext <;> simp [h1, h2, h3]
      · by_cases h2 : i = j
        · subst h2
          apply Complex.ext <;> simp
        · have h3 : j < i := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
          apply Complex.ext <;> simp [h1, h2, h3]⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    have hH : ∀ a b, star (A.1 b a) = A.1 a b := fun a b => congrFun (congrFun A.2.eq a) b
    simp only [Matrix.of_apply]
    by_cases h1 : i < j
    · have hle : i ≤ j := h1.le
      have hgt : ¬ j ≤ i := not_le.mpr h1
      have him : (A.1 j i).im = -(A.1 i j).im := by
        have := congrArg Complex.im (hH j i)
        simpa [Complex.star_def] using this.symm
      simp only [h1, hle, hgt, ↓reduceIte, him, neg_neg, Complex.eta]
    · by_cases h2 : i = j
      · subst h2
        have him : (A.1 i i).im = 0 := by
          have := congrArg Complex.im (hH i i)
          simp only [Complex.star_def, Complex.conj_im] at this
          linarith
        simp only [lt_self_iff_false, le_refl, ↓reduceIte]
        exact Complex.ext rfl him.symm
      · have h3 : j < i := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        have hle : j ≤ i := h3.le
        have hgt : ¬ i ≤ j := not_le.mpr h3
        have hre : (A.1 j i).re = (A.1 i j).re := by
          have := congrArg Complex.re (hH j i)
          simpa [Complex.star_def] using this.symm
        simp only [h1, h2, hle, hgt, ↓reduceIte, hre, Complex.eta]
  right_inv M := by
    ext i j
    simp only [Matrix.of_apply]
    by_cases h1 : i < j
    · simp [h1, h1.le]
    · by_cases h2 : i = j
      · subst h2; simp
      · have h3 : j < i := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        simp [h1, h2, not_le.mpr h3]

theorem finrank_hermMat (q : ℕ) : finrank ℝ (HermMat q) = q ^ 2 := by
  rw [(hermMatEquiv q).finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one, sq]

/-- Real linear equivalence `HermEnsemble d q ≃ₗ[ℝ] (Fin d → HermMat q)`. -/
def hermEnsembleEquiv (d q : ℕ) : HermEnsemble d q ≃ₗ[ℝ] (Fin d → HermMat q) where
  toFun X c := ⟨X.1 c, X.2 c⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun c => (f c).1, fun c => (f c).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_hermEnsemble (d q : ℕ) : finrank ℝ (HermEnsemble d q) = d * q ^ 2 := by
  rw [(hermEnsembleEquiv d q).finrank_eq, Module.finrank_pi_fintype]
  simp only [finrank_hermMat, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The Hermitian boundary space: Hermitian observables at the cut, plus the exit and start
real coordinates. -/
def HermBoundary (d q : ℕ) : Type :=
  {X : Fin d → Matrix (Fin q) (Fin q) ℂ // ∀ c, (X c).IsHermitian} × ℝ × ℝ

instance (d q : ℕ) : NormedAddCommGroup (HermBoundary d q) :=
  inferInstanceAs (NormedAddCommGroup (HermEnsemble d q × ℝ × ℝ))

instance (d q : ℕ) : NormedSpace ℝ (HermBoundary d q) :=
  inferInstanceAs (NormedSpace ℝ (HermEnsemble d q × ℝ × ℝ))

instance (d q : ℕ) : FiniteDimensional ℝ (HermBoundary d q) :=
  inferInstanceAs (FiniteDimensional ℝ (HermEnsemble d q × ℝ × ℝ))

/-- Exact real dimension of `HermBoundary d q`: `d * q ^ 2 + 2` (matching `D + 2` in Lemma 4). -/
theorem finrank_hermBoundary (d q : ℕ) : Module.finrank ℝ (HermBoundary d q) = d * q ^ 2 + 2 := by
  change finrank ℝ (HermEnsemble d q × ℝ × ℝ) = _
  rw [Module.finrank_prod, Module.finrank_prod, finrank_hermEnsemble, Module.finrank_self]

namespace HermBoundary

def toBoundary {d q : ℕ} (x : HermBoundary d q) : Boundary d q :=
  Boundary.mk x.1.1 x.2.1 x.2.2

theorem toBoundary_norm {d q : ℕ} (x : HermBoundary d q) : ‖x.toBoundary‖ = ‖x‖ := rfl

theorem toBoundary_add {d q : ℕ} (x y : HermBoundary d q) :
    (x + y).toBoundary = x.toBoundary + y.toBoundary := rfl

theorem toBoundary_smul {d q : ℕ} (r : ℝ) (x : HermBoundary d q) :
    (r • x).toBoundary = r • x.toBoundary := rfl

theorem ext {d q : ℕ} {x y : HermBoundary d q} (h : x.toBoundary = y.toBoundary) : x = y := by
  rcases x with ⟨⟨x1, hx1⟩, x2, x3⟩
  rcases y with ⟨⟨y1, hy1⟩, y2, y3⟩
  change (x1, x2, x3) = (y1, y2, y3) at h
  cases h
  rfl

def startVec (d q : ℕ) : HermBoundary d q :=
  (⟨0, fun _ => isHermitian_zero⟩, 1, 0)

theorem startVec_toBoundary (d q : ℕ) :
    (HermBoundary.startVec d q).toBoundary = CappedInstrument.startVec d q := rfl

theorem startVec_norm (d q : ℕ) : ‖HermBoundary.startVec d q‖ ≤ 1 := by
  rw [← toBoundary_norm, startVec_toBoundary]
  exact CappedInstrument.startVec_norm

def initCLM (d q : ℕ) : HermBoundary d q →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x.2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem initCLM_apply {d q : ℕ} (x : HermBoundary d q) :
    HermBoundary.initCLM d q x = CappedInstrument.initCLM d q x.toBoundary := rfl

theorem initCLM_norm (d q : ℕ) : ‖HermBoundary.initCLM d q‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, initCLM_apply, ← toBoundary_norm]
    simpa only [one_mul] using (CappedInstrument.initCLM d q).le_of_opNorm_le
      CappedInstrument.initCLM_norm x.toBoundary

end HermBoundary

/-! ## Preservation of Hermiticity by `pull`, `regionVal`, `leftCLM`, and `rightCLM` -/

theorem exitObs_isHermitian (u : List α) (i : ℕ) (c : Fin d) :
    (C.exitObs u i c).IsHermitian :=
  (C.exitObs_mem u i c).isHermitian

theorem pull_isHermitian (s : Cell α) (c : Fin d) {v : Action d → Density q}
    (hv : ∀ r, (v r).IsHermitian) : (C.pull s c v).IsHermitian := by
  unfold pull
  refine Finset.sum_induction _ (fun A : Density q => A.IsHermitian)
    (fun _ _ h1 h2 => h1.add h2) isHermitian_zero fun a _ => ?_
  refine Finset.sum_induction _ (fun A : Density q => A.IsHermitian)
    (fun _ _ h1 h2 => h1.add h2) isHermitian_zero fun b _ => ?_
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (hv _).eq, Matrix.mul_assoc]

theorem regLook_isHermitian (inR : ℕ → Prop) [DecidablePred inR] (bd : ℕ)
    {B : Fin d → Density q} {e : Density q} {Z : Obs d q}
    (hB : ∀ c, (B c).IsHermitian) (he : e.IsHermitian) (hZ : ∀ i c, (Z i c).IsHermitian)
    (i : ℕ) (r : Action d) : (regLook inR bd B e Z i r).IsHermitian := by
  cases r with
  | move m c' =>
    cases h : target i m with
    | none => simp [regLook, h]
    | some t =>
      simp only [regLook, h, Option.elim_some]
      split_ifs
      · exact hZ t c'
      · exact hB c'
      · exact isHermitian_zero
  | exit => exact he
  | halt => exact isHermitian_zero

theorem regionVal_isHermitian (v : List α) (inR : ℕ → Prop) [DecidablePred inR] (bd : ℕ)
    {B : Fin d → Density q} {e : Density q}
    (hB : ∀ c, (B c).IsHermitian) (he : e.IsHermitian) (j i : ℕ) (c : Fin d) :
    (C.regionVal v inR bd B e j i c).IsHermitian := by
  induction j generalizing i c with
  | zero => exact isHermitian_zero
  | succ j ih =>
    change (if inR i then C.pull _ _ _ else 0).IsHermitian
    split
    · exact C.pull_isHermitian _ _ (regLook_isHermitian inR bd hB he ih i)
    · exact isHermitian_zero

private theorem real_smul_one_isHermitian (r : ℝ) : ((r : ℂ) • (1 : Density q)).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_one]

theorem leftCLM_isHermitian (p : List α) (b : ℕ) {x : Boundary d q}
    (hx : ∀ c, (x.obs c).IsHermitian) (c : Fin d) :
    ((C.leftCLM p b x).obs c).IsHermitian :=
  C.regionVal_isHermitian p (fun i => i ≤ p.length) (p.length + 1) hx
    (real_smul_one_isHermitian x.exit) b p.length c

theorem rightCLM_isHermitian (z : List α) (b : ℕ) {x : Boundary d q}
    (hx : ∀ c, (x.obs c).IsHermitian) (c : Fin d) :
    ((C.rightCLM z b x).obs c).IsHermitian :=
  C.regionVal_isHermitian z (fun i => 1 ≤ i ∧ i ≤ z.length + 1) 0 hx
    (real_smul_one_isHermitian x.exit) b 1 c

/-- Restriction of `C.leftCLM p b` to `HermBoundary d q`. -/
def leftCLMHerm (p : List α) (b : ℕ) : HermBoundary d q →L[ℝ] HermBoundary d q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        (⟨(C.leftCLM p b x.toBoundary).obs, C.leftCLM_isHermitian p b x.1.2⟩,
          (C.leftCLM p b x.toBoundary).exit,
          (C.leftCLM p b x.toBoundary).init)
      map_add' := fun x y => by
        apply HermBoundary.ext
        change C.leftCLM p b (x + y).toBoundary =
          C.leftCLM p b x.toBoundary + C.leftCLM p b y.toBoundary
        rw [HermBoundary.toBoundary_add, map_add]
      map_smul' := fun r x => by
        apply HermBoundary.ext
        change C.leftCLM p b (r • x).toBoundary = r • C.leftCLM p b x.toBoundary
        rw [HermBoundary.toBoundary_smul, map_smul] }

/-- Restriction of `C.rightCLM z b` to `HermBoundary d q`. -/
def rightCLMHerm (z : List α) (b : ℕ) : HermBoundary d q →L[ℝ] HermBoundary d q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        (⟨(C.rightCLM z b x.toBoundary).obs, C.rightCLM_isHermitian z b x.1.2⟩,
          (C.rightCLM z b x.toBoundary).exit,
          (C.rightCLM z b x.toBoundary).init)
      map_add' := fun x y => by
        apply HermBoundary.ext
        change C.rightCLM z b (x + y).toBoundary =
          C.rightCLM z b x.toBoundary + C.rightCLM z b y.toBoundary
        rw [HermBoundary.toBoundary_add, map_add]
      map_smul' := fun r x => by
        apply HermBoundary.ext
        change C.rightCLM z b (r • x).toBoundary = r • C.rightCLM z b x.toBoundary
        rw [HermBoundary.toBoundary_smul, map_smul] }

theorem leftCLMHerm_toBoundary (p : List α) (b : ℕ) (x : HermBoundary d q) :
    (C.leftCLMHerm p b x).toBoundary = C.leftCLM p b x.toBoundary := rfl

theorem rightCLMHerm_toBoundary (z : List α) (b : ℕ) (x : HermBoundary d q) :
    (C.rightCLMHerm z b x).toBoundary = C.rightCLM z b x.toBoundary := rfl

theorem rightCLMHerm_norm (z : List α) (b : ℕ) : ‖C.rightCLMHerm z b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, ← HermBoundary.toBoundary_norm, rightCLMHerm_toBoundary,
      ← HermBoundary.toBoundary_norm x]
    simpa only [one_mul] using (C.rightCLM z b).le_of_opNorm_le (C.rightCLM_norm z b) x.toBoundary

theorem leftCLMHerm_norm (p : List α) {ψ : Fin q → ℂ} (hψ : C.initial = vecMulVec ψ (star ψ))
    (b : ℕ) : ‖C.leftCLMHerm p b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, ← HermBoundary.toBoundary_norm, leftCLMHerm_toBoundary,
      ← HermBoundary.toBoundary_norm x]
    simpa only [one_mul] using (C.leftCLM p b).le_of_opNorm_le (C.leftCLM_norm p hψ b) x.toBoundary

theorem score_herm_eq (p z : List α) (b K : ℕ) :
    excursionScore (HermBoundary.startVec d q) (HermBoundary.initCLM d q) K
        (C.rightCLMHerm z b) (C.leftCLMHerm p b) =
      (C.initial * C.excursionValue p z b (2 * K) 0 C.start).trace.re := by
  have hiter (k : ℕ) :
      (((C.leftCLMHerm p b * C.rightCLMHerm z b) ^ k) (HermBoundary.startVec d q)).toBoundary =
        ((C.leftCLM p b * C.rightCLM z b) ^ k) (startVec d q) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        mul_apply_eq_comp, mul_apply_eq_comp,
        leftCLMHerm_toBoundary, rightCLMHerm_toBoundary, ih]
  rw [← C.score_eq p z b K]
  unfold excursionScore
  rw [HermBoundary.initCLM_apply, hiter K]

/-- **Tightened excursion-count Lemma 4 for instruments** over `HermBoundary d q`,
achieving the exact exponent `(d * q ^ 2 + 2) ^ 2` (`(D + 2)²`). -/
theorem cut_packing_excursions_herm {ι : Type*} [Fintype ι] {ψ : Fin q → ℂ}
    (hψ : C.initial = vecMulVec ψ (star ψ)) (p z : ι → List α) {K : ℕ} (hK : 0 < K)
    {ε η : ℝ} (hη : 0 < η)
    (diag : ∀ i, ε + η ≤ ⨆ b, (C.initial * C.excursionValue (p i) (z i) b (2 * K) 0 C.start).trace.re)
    (cross : ∀ i j, i ≠ j → ∀ T', ∑ t ∈ range T', C.exitMass (p i ++ z j) t ≤ ε) :
    (Fintype.card ι : ℝ) ≤ (1 + 4 * K / η) ^ ((d * q ^ 2 + 2) ^ 2) := by
  have hD (u : List α) (ok : ℕ → ℕ → Prop) [DecidableRel ok] :
      ∀ v ∈ psd d q, C.moveOp u ok v ∈ psd d q := fun v hv => C.moveOp_mem u ok hv
  have hex : ∀ i, ∃ b, ε + η / 2 ≤
      (C.initial * C.excursionValue (p i) (z i) b (2 * K) 0 C.start).trace.re := by
    intro i
    have hlt : ε + η / 2 <
        ⨆ b, (C.initial * C.excursionValue (p i) (z i) b (2 * K) 0 C.start).trace.re :=
      lt_of_lt_of_le (by linarith) (diag i)
    obtain ⟨b, hb⟩ := exists_lt_of_lt_ciSup hlt
    exact ⟨b, hb.le⟩
  choose b hb using hex
  let B : ℕ := Finset.univ.sup b
  have hdiagB (i : ι) :
      ε + η / 2 ≤ excursionScore (HermBoundary.startVec d q) (HermBoundary.initCLM d q) K
        (C.rightCLMHerm (z i) B) (C.leftCLMHerm (p i) B) := by
    rw [C.score_herm_eq]
    exact (hb i).trans (C.excursionValue_trace_mono_b hψ (p i) (z i)
      (Finset.le_sup (Finset.mem_univ i)) (2 * K))
  have hcrossB (i j : ι) (ne : i ≠ j) :
      excursionScore (HermBoundary.startVec d q) (HermBoundary.initCLM d q) K
        (C.rightCLMHerm (z i) B) (C.leftCLMHerm (p j) B) ≤ ε := by
    rw [C.score_herm_eq]
    refine le_trans ?_ (cross j i ne.symm (2 * K * B))
    rw [C.cumulative_exit (p j ++ z i) (p j).length (2 * K * B)]
    exact C.pure_mono hψ (Renewal.excursions_le_steps (hD _ _) (hD _ _) (C.exitObs_mem _) B (2 * K))
  have key := excursion_packing (fun i => C.rightCLMHerm (z i) B) (fun i => C.leftCLMHerm (p i) B)
    (HermBoundary.startVec d q) (HermBoundary.initCLM d q) hK hη
    (fun i => C.rightCLMHerm_norm (z i) B) (fun i => C.leftCLMHerm_norm (p i) hψ B)
    (HermBoundary.startVec_norm d q) (HermBoundary.initCLM_norm d q) hdiagB hcrossB
  rwa [finrank_hermBoundary] at key

end CappedInstrument

/-! ## Machine-level excursion-count Lemma 4 (full and Hermitian-tightened) -/

namespace WorkMachine
variable {α : Type} [Fintype α] (M : WorkMachine α)

/-- **Excursion-count Lemma 4 for machines** (over `Boundary`). -/
theorem cut_bound_excursions {ι : Type*} [Fintype ι] (S : ℕ) (hS : 1 ≤ S)
    (p z : ι → List α) {K : ℕ} (hK : 0 < K) {ε η : ℝ} (hη : 0 < η)
    (diag : ∀ i, ε + η ≤ ⨆ b, ((M.capAccept S hS).initial *
      (M.capAccept S hS).excursionValue (p i) (z i) b (2 * K) 0 (M.capAccept S hS).start).trace.re)
    (cross : ∀ i j, i ≠ j → ∀ T', M.acceptBy (p i ++ z j) T' ≤ ε) :
    (Fintype.card ι : ℝ) ≤
      (1 + 4 * K / η) ^ (finrank ℝ (CappedInstrument.Boundary (M.d S) (M.q S)) ^ 2) := by
  refine CappedInstrument.cut_packing_excursions (M.capAccept S hS)
    (ψ := (Wave.start M.register).restrict S) (pure_start M.register S).symm p z hK hη diag ?_
  intro i j ne T'
  simp only [capAccept_exitMass]
  rw [← acceptWithin_eq]
  exact (M.acceptWithin_le _ S T').trans (cross i j ne T')

/-- **Tightened excursion-count Lemma 4 for machines** over `HermBoundary`,
with exact exponent `(M.d S * M.q S ^ 2 + 2) ^ 2`. -/
theorem cut_bound_excursions_herm {ι : Type*} [Fintype ι] (S : ℕ) (hS : 1 ≤ S)
    (p z : ι → List α) {K : ℕ} (hK : 0 < K) {ε η : ℝ} (hη : 0 < η)
    (diag : ∀ i, ε + η ≤ ⨆ b, ((M.capAccept S hS).initial *
      (M.capAccept S hS).excursionValue (p i) (z i) b (2 * K) 0 (M.capAccept S hS).start).trace.re)
    (cross : ∀ i j, i ≠ j → ∀ T', M.acceptBy (p i ++ z j) T' ≤ ε) :
    (Fintype.card ι : ℝ) ≤ (1 + 4 * K / η) ^ ((M.d S * M.q S ^ 2 + 2) ^ 2) := by
  refine CappedInstrument.cut_packing_excursions_herm (M.capAccept S hS)
    (ψ := (Wave.start M.register).restrict S) (pure_start M.register S).symm p z hK hη diag ?_
  intro i j ne T'
  simp only [capAccept_exitMass]
  rw [← acceptWithin_eq]
  exact (M.acceptWithin_le _ S T').trans (cross i j ne T')

end WorkMachine

end
end QuantumSpaceGap
