module

public import Guard7Solve
public import GuardList

@[expose] public section

/-!
# Explicit projections and perturbation signs

The perturbation parameter is never chosen numerically. For each independent
row set and each key the multipliers and the projected point are rational
polynomials in the parameter, computed once by elimination on the Gram system.
Their signs for all sufficiently small positive parameters are read off the
first nonzero coefficient, which is exactly what the guards and the residual
answer tables need. Evaluating the polynomials at a parameter reproduces an
honest projection of the perturbed system, so the explicit signs agree with
the answers of that system.
-/

namespace ThresholdCounting.Guard7
open Finset Filter Topology Polynomial
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
noncomputable section

variable {ι D : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

/-- Rational bit encoding, matching `bitVector`. -/
def bitQ (x : D → Bool) (j : D) : ℚ := if x j then 1 else 0

omit [Fintype D] [DecidableEq D] in
theorem bitQ_cast (x : D → Bool) (j : D) : ((bitQ x j : ℚ) : ℝ) = bitVector x j := by
  unfold bitQ bitVector
  split <;> simp

/-- The offsets of the unperturbed system, over the rationals. -/
def offQ (E : ι → D → ℚ) (θ : ι → ℚ) (x : D → Bool) (i : ι) : ℚ := θ i - E i ⬝ᵥ bitQ x

omit [DecidableEq D] [Fintype ι] [DecidableEq ι] in
theorem offQ_cast (E : ι → D → ℚ) (θ : ι → ℚ) (x : D → Bool) (i : ι) :
    ((offQ E θ x i : ℚ) : ℝ) = sparseOffsets (realRows E) (realVec θ) x i := by
  unfold offQ sparseOffsets dotProduct realVec realRows
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [bitQ_cast]

/-- The fixed injective numbering of the rows used for the exponents. -/
def num (i : ι) : ℕ := (Fintype.equivFin ι i).val

omit [DecidableEq ι] in
theorem num_injective : Function.Injective (num : ι → ℕ) :=
  Fin.val_injective.comp (Fintype.equivFin ι).injective

section Explicit
variable (L E : ι → D → ℚ) (θ : ι → ℚ)

/-- The constant part of a selected offset, read from the key alone. -/
def keyOff (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (i : ↥I.val) : ℚ :=
  offQ E θ (extendBits (keySupport (realRows E) I.val) a) i

/-- The offset of one row as a polynomial in the perturbation parameter. -/
def rhoP (x : D → Bool) (i : ι) : ℚ[X] := C (offQ E θ x i) - X ^ (num i + 1)

/-- The multipliers of the Gram system, as polynomials. One elimination on the
constant part and one on each selected unit vector. -/
def lamP (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (j : ↥I.val) : ℚ[X] :=
  C (solve L I.val (keyOff L E θ I a) j) -
    ∑ i : I.val, C (solve L I.val (Pi.single i 1 : ↥I.val → ℚ) j) * X ^ (num i.val + 1)

/-- The projected point, as a polynomial vector. -/
def ptP (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val) (k : D) : ℚ[X] :=
  ∑ j : I.val, lamP L E θ I a j * C (L j k)

/-- The value of one row at the projected point, as a polynomial. -/
def dotP (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val) (j : ι) : ℚ[X] :=
  ∑ j' : I.val, lamP L E θ I a j' * C (L j ⬝ᵥ L j')

variable {L E θ}

theorem dotP_eq (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val) (j : ι) :
    dotP L E θ I a j = ∑ k, C (L j k) * ptP L E θ I a k := by
  unfold dotP ptP
  symm
  calc ∑ k, C (L j k) * ∑ j' : I.val, lamP L E θ I a j' * C (L j' k)
      = ∑ k, ∑ j' : I.val, lamP L E θ I a j' * (C (L j k) * C (L j' k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j' _ => by ring
    _ = ∑ j' : I.val, lamP L E θ I a j' * ∑ k, (C (L j k) * C (L j' k)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j' _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ j' : I.val, lamP L E θ I a j' * C (L j ⬝ᵥ L j') := by
        refine Finset.sum_congr rfl fun j' _ => ?_
        congr 1
        rw [dotProduct, map_sum]
        exact Finset.sum_congr rfl fun k _ => (map_mul C _ _).symm

/-- The polynomial multipliers solve the perturbed projection equations. -/
theorem lam_gram (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (i' : ↥I.val) :
    dotP L E θ I a i'.val =
      rhoP E θ (extendBits (keySupport (realRows E) I.val) a) i'.val := by
  have ind := indep_rat I.property
  have h0 := solve_spec ind (keyOff L E θ I a) i'
  have h1 : ∀ i : ↥I.val, ∑ j : I.val, solve L I.val (Pi.single i 1 : ↥I.val → ℚ) j *
      (L i' ⬝ᵥ L j) = (Pi.single i 1 : ↥I.val → ℚ) i' := fun i => solve_spec ind _ i'
  unfold dotP lamP rhoP
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [show (C (offQ E θ (extendBits (keySupport (realRows E) I.val) a) i'.val) : ℚ[X])
        = C (keyOff L E θ I a i') from rfl, ← h0, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_mul C _ _).symm
  · have expand : ∀ j : ↥I.val,
        (∑ i : I.val, C (solve L I.val (Pi.single i 1 : ↥I.val → ℚ) j) * X ^ (num i.val + 1)) *
          C (L i' ⬝ᵥ L j) =
        ∑ i : I.val, C (solve L I.val (Pi.single i 1 : ↥I.val → ℚ) j * (L i' ⬝ᵥ L j)) *
          X ^ (num i.val + 1) := by
      intro j
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
    rw [Finset.sum_congr rfl fun j _ => expand j, Finset.sum_comm]
    have inner : ∀ i : ↥I.val,
        (∑ j : I.val, C (solve L I.val (Pi.single i 1 : ↥I.val → ℚ) j * (L i' ⬝ᵥ L j)) *
          X ^ (num i.val + 1)) = C ((Pi.single i 1 : ↥I.val → ℚ) i') * X ^ (num i.val + 1) := by
      intro i
      rw [← Finset.sum_mul, ← map_sum, h1 i]
    rw [Finset.sum_congr rfl fun i _ => inner i,
      Finset.sum_eq_single i' (fun i _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ i') h)]
    simp

omit [DecidableEq D] [DecidableEq ι] in
theorem rhoP_eval (x : D → Bool) (i : ι) (t : ℝ) :
    evalR t (rhoP E θ x i) =
      perturb num (fun _ => true) (sparseOffsets (realRows E) (realVec θ) x) t i := by
  unfold rhoP perturb
  rw [evalR_sub, evalR_C, evalR_X_pow, offQ_cast]
  simp [sub_eq_add_neg]

theorem dot_eval (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (t : ℝ) (j : ι) :
    realRows L j ⬝ᵥ (fun k => evalR t (ptP L E θ I a k)) = evalR t (dotP L E θ I a j) := by
  rw [dotP_eq, evalR_sum, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [evalR_mul, evalR_C]; rfl

variable (L E θ)

/-- The projections used by the algorithm: evaluate the polynomial solution of
the Gram system at the perturbation parameter. -/
def projS (t : ℝ) :
    SparseProjections (realRows L) (realRows E) (realVec θ) num (fun _ => true) t 0 :=
  fun I a =>
  { point := fun k => evalR t (ptP L E θ I a k)
    coeff := fun i => if h : i ∈ I.val then evalR t (lamP L E θ I a ⟨i, h⟩) else 0
    normal := by
      funext k
      rw [Pi.sub_apply, Pi.zero_apply, sub_zero, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_coe_sort I.val (fun i =>
        (if h : i ∈ I.val then evalR t (lamP L E θ I a ⟨i, h⟩) else 0) * realRows L i k)]
      rw [ptP, evalR_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [evalR_mul, evalR_C, dite_eq_left j.property]
      rfl
    onRow := by
      intro i hi
      rw [show (fun k => evalR t (ptP L E θ I a k)) = (fun k => evalR t (ptP L E θ I a k)) from rfl,
        dot_eval, lam_gram I a ⟨i, hi⟩, rhoP_eval] }

/-- The guard orientation, decided by the first nonzero coefficient. -/
def orientX (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (i : ↥I.val) : Bool := polySign (lamP L E θ I a i)

/-- The residual answer table, decided by the first nonzero coefficient. -/
def ansX (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val) (j : ι)
    (u : rowSupport (realRows E) j → Bool) : Bool :=
  polySign (dotP L E θ I a j - rhoP E θ (extendBits (rowSupport (realRows E) j) u) j)

variable {L E θ}

theorem lamP_coeff (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (j' : ↥I.val) (m : ℕ) :
    (lamP L E θ I a j').coeff (m + 1) =
      - ∑ i : I.val, if m + 1 = num i.val + 1 then
          solve L I.val (Pi.single i 1 : ↥I.val → ℚ) j' else 0 := by
  unfold lamP
  rw [coeff_sub, coeff_C, ite_eq_right (Nat.succ_ne_zero m), zero_sub, finsetSum_coeff]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_X_pow]
  split <;> simp

/-- A selected multiplier is nonzero: its own perturbation survives, by
positive definiteness of the inverse Gram matrix. -/
theorem lamP_ne_zero (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    (i : ↥I.val) : lamP L E θ I a i ≠ 0 := by
  intro hz
  have hc := lamP_coeff (θ := θ) I a i (num i.val)
  rw [hz, coeff_zero] at hc
  rw [Finset.sum_eq_single i (fun i' _ hne => by
      refine ite_eq_right fun h => hne ?_
      exact Subtype.ext (num_injective (by omega)))
    (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl] at hc
  exact absurd hc.symm (neg_ne_zero.mpr (solve_single_pos (indep_rat I.property) i).ne')

/-- An unselected row misses the projected point: its own perturbation has an
exponent that no selected multiplier contributes. -/
theorem ansP_ne_zero (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val)
    {j : ι} (hj : j ∉ I.val) (u : rowSupport (realRows E) j → Bool) :
    dotP L E θ I a j - rhoP E θ (extendBits (rowSupport (realRows E) j) u) j ≠ 0 := by
  have hlam : ∀ j' : ↥I.val, (lamP L E θ I a j').coeff (num j + 1) = 0 := by
    intro j'
    rw [lamP_coeff (θ := θ) I a j' (num j)]
    simp only [neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hj ?_
    have : j = i.val := num_injective (by omega)
    rw [this]
    exact i.property
  have hdot : (dotP L E θ I a j).coeff (num j + 1) = 0 := by
    unfold dotP
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun j' _ => by rw [coeff_mul_C, hlam j', zero_mul]
  have hrho : (rhoP E θ (extendBits (rowSupport (realRows E) j) u) j).coeff (num j + 1) = -1 := by
    unfold rhoP
    rw [coeff_sub, coeff_C, ite_eq_right (Nat.succ_ne_zero _), coeff_X_pow, ite_eq_left rfl, zero_sub]
  intro hz
  have := congrArg (fun P : ℚ[X] => P.coeff (num j + 1)) hz
  simp only [coeff_sub, hdot, hrho, coeff_zero] at this
  norm_num at this

/-- One parameter decides every guard and every residual answer. The explicit
signs are the answers of the perturbed system. -/
theorem eventually_explicit :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∀ (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val) (i : ↥I.val),
        (projS L E θ t I a).orientation i.val = orientX L E θ I a i) ∧
      (∀ (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val) (j : ι),
        j ∉ I.val → ∀ u, answerTable (projS L E θ t) I a j u = ansX L E θ I a j u) := by
  have horient : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (I : IndependentSet (realRows L))
      (a : SparseKey (realRows E) I.val) (i : ↥I.val),
      (projS L E θ t I a).orientation i.val = orientX L E θ I a i := by
    refine eventually_all.mpr fun I => eventually_all.mpr fun a => eventually_all.mpr fun i => ?_
    filter_upwards [eventually_polySign (lamP_ne_zero (θ := θ) I a i)] with t ht
    have hco : (projS L E θ t I a).coeff i.val = evalR t (lamP L E θ I a i) := by
      show (if h : i.val ∈ I.val then evalR t (lamP L E θ I a ⟨i.val, h⟩) else 0) = _
      rw [dite_eq_left i.property]
    simp only [orientX, Projection.orientation, hco]
    exact ht
  have hans : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (I : IndependentSet (realRows L))
      (a : SparseKey (realRows E) I.val) (j : ι), j ∉ I.val → ∀ u,
      answerTable (projS L E θ t) I a j u = ansX L E θ I a j u := by
    refine eventually_all.mpr fun I => eventually_all.mpr fun a => eventually_all.mpr fun j =>
      eventually_all.mpr fun hj => eventually_all.mpr fun u => ?_
    filter_upwards [eventually_polySign (ansP_ne_zero (θ := θ) I a hj u)] with t ht
    simp only [ansX]
    rw [← ht, answerTable]
    refine Bool.decide_congr ?_
    rw [show (projS L E θ t I a).point = fun k => evalR t (ptP L E θ I a k) from rfl,
      dot_eval, evalR_sub, rhoP_eval]
    exact (sub_pos (a := evalR t (dotP L E θ I a j))).symm
  filter_upwards [horient, hans] with t h1 h2
  exact ⟨h1, h2⟩

end Explicit
end
end ThresholdCounting.Guard7
