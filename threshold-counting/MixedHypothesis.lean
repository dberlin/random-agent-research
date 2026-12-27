module

public import ParityScope
public import ClockModel
public import RationalLoop

@[expose] public section

/-!
# The mean hypothesis of Theorem 6

Paper, section "Local tables and long parities", paragraph *Mean hypothesis*:

> For each fixed integer `R ≥ 1` suppose we have the following deterministic algorithm. On
> independent bits `X` with explicit rational one-probabilities in `[0,1]`, give it a list of masks
> `a_j` and binary-encoded rational turns `u_j` in units of `π`. Each coordinate occurs in at most
> `R` masks, counting occurrences in the supplied coordinates. For rational `0 < ξ ≤ 1/2` it returns
> a complex rational `z` with `|z - E ∏_j exp(i π u_j χ_{a_j}(X))| ≤ ξ` in `(N + 1/ξ)^{O_R(1)}` bit
> operations, where `N ≥ 2` charges the number of bits of `X` and all explicit data including `ξ`.

Formal reading (`MeanOracle R`): a function `run` returning a `Counted` complex rational (a pair of
rationals) for every request on `v` bits, a numeral exponent `expo`, and, for every *valid* request
(probabilities in `[0,1]`, read at most `R`, `0 < ξ ≤ 1/2`):

* `accurate`: the value is within `ξ` of the mean;
* `cost`: the charged bit operations are at most `(N + ⌈1/ξ⌉)^expo`, with `N = Request.size`;
* `output`: the binary length of the returned rational pair is at most the charged cost. In the
  `Counted` model writing the output is not charged by itself; an algorithm running in a given number
  of bit operations cannot emit more bits than that, and this field records exactly that.

There is no bound on mask length, on the sum of squared turns, and no word is returned.
`MeanHypothesis` is the family over all `R ≥ 1`.
-/


namespace ThresholdCounting.Mixed
open Finset ParityScope ProductPanel

/-- Product law of independent bits with the given one-probabilities. -/
def bitLaw {I : Type} (p : I → ℚ) (i : I) (b : Bool) : ℚ := if b then p i else 1 - p i

lemma bitLaw_nonneg {I : Type} {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (i : I) (b : Bool) :
    0 ≤ bitLaw p i b := by
  cases b <;> simp [bitLaw] <;> linarith [hp i]

lemma bitLaw_total {I : Type} (p : I → ℚ) (i : I) : ∑ b, bitLaw p i b = 1 := by
  simp [bitLaw]

/-- The factor `exp(i π u χ_a(x))`. -/
noncomputable def rotFactor {I : Type} (a : Finset I) (u : ℚ) (x : Bits I) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi : ℂ) * (u : ℂ) * (chi a x : ℂ)))

/-- The same factor in full turns: `exp(i π u χ) = turn (u/2 · χ)`. -/
lemma rotFactor_eq_turn {I : Type} (a : Finset I) (u : ℚ) (x : Bits I) :
    rotFactor a u x = turn (((Rotation.angle ⟨a, u⟩ x : ℚ)) : ℝ) := by
  unfold rotFactor turn Rotation.angle
  congr 1
  push_cast
  ring

/-- A request to the mean algorithm: one-probabilities, a list of (mask, turn in units of `π`)
pairs (repetitions and empty masks allowed), and the tolerance `ξ`. -/
structure Request (v : ℕ) where
  prob : Fin v → ℚ
  rots : List (Finset (Fin v) × ℚ)
  xi : ℚ

namespace Request
variable {v : ℕ}

/-- `E ∏_j exp(i π u_j χ_{a_j}(X))` under the product law. -/
noncomputable def mean (r : Request v) : ℂ :=
  ∑ x : Bits (Fin v), (wordMass (bitLaw r.prob) x : ℂ) *
    (r.rots.map fun t => rotFactor t.1 t.2 x).prod

/-- Number of supplied masks containing coordinate `i`, counting repetitions. -/
def read (r : Request v) (i : Fin v) : ℕ := r.rots.countP fun t => decide (i ∈ t.1)

/-- The premises of the mean hypothesis at read bound `R`. -/
structure Valid (R : ℕ) (r : Request v) : Prop where
  prob : ∀ i, 0 ≤ r.prob i ∧ r.prob i ≤ 1
  read : ∀ i, r.read i ≤ R
  pos : 0 < r.xi
  le : r.xi ≤ 1 / 2

/-- Bits of one coordinate index. -/
def indexBits (v : ℕ) : ℕ := Nat.log 2 v + 1

/-- The input-size measure `N ≥ 2`: two framing units, the number of bits `v`, every probability,
every mask (each element as an index of `indexBits v` bits) and turn, and `ξ`. -/
def size (r : Request v) : ℕ :=
  2 + v + (∑ i, scalarBits (r.prob i)) +
    (r.rots.map fun t => t.1.card * indexBits v + scalarBits t.2 + 1).sum + scalarBits r.xi

lemma two_le_size (r : Request v) : 2 ≤ r.size := by unfold size; omega

end Request

/-- **Mean hypothesis at read bound `R`** (see the module docstring). -/
structure MeanOracle (R : ℕ) where
  run : (v : ℕ) → Request v → Counted (ℚ × ℚ)
  expo : ℕ
  accurate : ∀ v (r : Request v), r.Valid R → ‖phaseValue (run v r).val - r.mean‖ ≤ r.xi
  cost : ∀ v (r : Request v), r.Valid R → (run v r).cost ≤ (r.size + ⌈1 / r.xi⌉₊) ^ expo
  output : ∀ v (r : Request v), r.Valid R →
    scalarBits (run v r).val.1 + scalarBits (run v r).val.2 ≤ (run v r).cost

/-- **The mean hypothesis**: for each fixed `R ≥ 1` a mean algorithm with its own exponent. -/
def MeanHypothesis : Type := (R : ℕ) → 1 ≤ R → MeanOracle R

/-! ### Relabeling coordinates through an explicit order -/

section Relabel
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The enumeration of the coordinates given by an explicit order. -/
def orderEquiv (io : Order I) : Fin io.items.length ≃ I :=
  List.Nodup.getEquivOfForallMemList io.items io.unique io.all

/-- A request about coordinates `I`, transported to `Fin v` along the order. -/
def orderRequest (io : Order I) (p : I → ℚ) (rots : List (Finset I × ℚ)) (ξ : ℚ) :
    Request io.items.length where
  prob k := p (orderEquiv io k)
  rots := rots.map fun t => (t.1.map (orderEquiv io).symm.toEmbedding, t.2)
  xi := ξ

omit [Fintype I] [DecidableEq I] in
lemma chi_equiv {n : ℕ} (e : Fin n ≃ I) (a : Finset I) (x : Bits I) :
    chi (a.map e.symm.toEmbedding) (fun k => x (e k)) = chi a x := by
  unfold chi
  rw [prod_map]
  refine prod_congr rfl fun i _ => ?_
  have h : x (e (e.symm i)) = x i := congrArg (x : I → Bool) (e.apply_symm_apply i)
  show (fun b : Bool => if b = true then (-1 : ℤ) else 1) (x (e (e.symm i))) =
    (fun b : Bool => if b = true then (-1 : ℤ) else 1) (x i)
  rw [h]

omit [Fintype I] in
lemma chi_map (io : Order I) (a : Finset I) (x : Bits I) :
    chi (a.map (orderEquiv io).symm.toEmbedding) (fun k => x (orderEquiv io k)) = chi a x :=
  chi_equiv _ a x

lemma orderRequest_mean (io : Order I) (p : I → ℚ) (rots : List (Finset I × ℚ)) (ξ : ℚ) :
    (orderRequest io p rots ξ).mean = ∑ x : Bits I, (wordMass (bitLaw p) x : ℂ) *
      (rots.map fun t => rotFactor t.1 t.2 x).prod := by
  let e : Bits I ≃ Bits (Fin io.items.length) := Equiv.arrowCongr (orderEquiv io).symm (Equiv.refl Bool)
  unfold Request.mean
  rw [← e.sum_comp]
  refine sum_congr rfl fun x _ => ?_
  have hx (k : Fin io.items.length) : e x k = x (orderEquiv io k) := by
    simp [e]
  congr 1
  · congr 1
    unfold wordMass
    rw [← (orderEquiv io).prod_comp]
    refine prod_congr rfl fun k _ => ?_
    simp only [orderRequest, hx]
    rfl
  · simp only [orderRequest, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp, rotFactor]
    rw [show e x = fun k => x (orderEquiv io k) from funext hx, chi_map]

omit [Fintype I] in
lemma orderRequest_read (io : Order I) (p : I → ℚ) (rots : List (Finset I × ℚ)) (ξ : ℚ)
    (k : Fin io.items.length) :
    (orderRequest io p rots ξ).read k = rots.countP fun t => decide (orderEquiv io k ∈ t.1) := by
  simp only [Request.read, orderRequest, List.countP_map]
  congr 1
  funext t
  simp [Function.comp]

end Relabel

end ThresholdCounting.Mixed
