module

public import GuardSparse
public import Mathlib.Topology.Algebra.Order.Polynomial

@[expose] public section

/-!
# Tools for the sparse-difference extension of Theorem 7

Three independent ingredients, none of which touches the row-sparsity
hypothesis of `GuardSparse.lean`.

* `Sparse2.cellMass` and `Sparse2.cell_decompose` repeat the conditioning
  bookkeeping of `Keys.mass`/`Keys.decompose` for an arbitrary cell map.  The
  sparse-difference construction cannot recover the selected offsets from the
  conditioned bits, so it cannot supply a `Keys` structure; only the cell map
  survives.
* `Sparse2.centre` is the paper's centre `(T, T^2, …, T^v)`.  A nonzero vector
  pairs with it in a way that eventually dominates any bounded constant, which
  is how the leading power of `T` fixes a sign independently of the input.
* `Sparse2.coeff_eq_dual` and `Sparse2.row_slack` split a multiplier, and the
  slack of an arbitrary row, into a part depending on the offsets alone and a
  part depending on the centre alone.
-/

namespace ThresholdCounting.ProjectionGuard
namespace Sparse2

open Finset Filter Topology Polynomial
open scoped Classical
noncomputable section

/-! ## Conditioning on an arbitrary cell map -/

section Split

variable {X Ω T : Type} [Fintype X] [Fintype Ω] [DecidableEq Ω] [Fintype T]
variable {A : T → Type} [∀ z, Fintype (A z)] [∀ z, DecidableEq (A z)]

/-- The weight of a conditioning cell. -/
def cellMass (w : X → ℝ) (key : ∀ z : T, X → A z) (z : T) (a : A z) : ℝ :=
  ∑ x, if key z x = a then w x else 0

/-- The conditional expectation of `g` on a cell; zero mass gives junk. -/
def cellLaw (w : X → ℝ) (key : ∀ z : T, X → A z) (g : T → X → Ω → ℝ)
    (z : T) (a : A z) (o : Ω) : ℝ :=
  (∑ x, if key z x = a then w x * g z x o else 0) / cellMass w key z a

omit [Fintype Ω] [DecidableEq Ω] [Fintype T] [∀ z, Fintype (A z)] in
theorem cell_uncondition (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (key : ∀ z : T, X → A z)
    (g : T → X → Ω → ℝ) (z : T) (a : A z) (o : Ω) :
    cellMass w key z a * cellLaw w key g z a o =
      ∑ x, if key z x = a then w x * g z x o else 0 := by
  unfold cellLaw
  by_cases h : cellMass w key z a = 0
  · rw [h, zero_mul]
    symm
    refine sum_eq_zero fun x hx => ?_
    split
    next he =>
      have le : w x ≤ cellMass w key z a := by
        unfold cellMass
        simpa only [ite_eq_left he] using single_le_sum
          (f := fun i => if key z i = a then w i else 0)
          (fun i _ => by split; exact hw i; exact le_rfl) hx
      rw [le_antisymm (le.trans h.le) (hw x), zero_mul]
    next => rfl
  · exact mul_div_cancel₀ _ h

omit [Fintype Ω] in
/-- A signed pointwise expansion whose signs depend on the input only through
the cell gives the exact mixture required by `SignedLaw.estimate_spec`. -/
theorem cell_decompose (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (key : ∀ z : T, X → A z)
    (neg : ∀ z : T, A z → Bool) (g : T → X → Ω → ℝ) (out : X → Ω)
    (expand : ∀ x o, (if out x = o then (1 : ℝ) else 0) =
      ∑ z : T, (if neg z (key z x) then -1 else 1) * g z x o) :
    SignedLaw.mixture (cellMass w key) neg (cellLaw w key g) =
      fun o => ∑ x, if out x = o then w x else 0 := by
  funext o
  unfold SignedLaw.mixture
  calc
    _ = ∑ z : T, ∑ a : A z, ∑ x, if key z x = a then
          w x * ((if neg z a then -1 else 1) * g z x o) else 0 := by
      refine sum_congr rfl fun z _ => sum_congr rfl fun a _ => ?_
      cases h : neg z a
      · simp [cell_uncondition w hw]
      · simp only [ite_true, neg_mul, cell_uncondition w hw, ← sum_neg_distrib]
        refine sum_congr rfl fun x _ => ?_
        split <;> simp
    _ = ∑ x, w x * ∑ z : T, (if neg z (key z x) then -1 else 1) * g z x o := by
      simp only [mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_comm]
      simp
    _ = _ := by simp_rw [← expand]; simp

end Split

/-! ## The centre with distinct powers -/

section Centre

variable {D : Type} [Fintype D] {m : D → ℕ}

/-- The paper's centre, before the small perturbation. -/
def centre (m : D → ℕ) (T : ℝ) : D → ℝ := fun j => T ^ (m j + 1)

private def centrePoly (m : D → ℕ) (v : D → ℝ) : ℝ[X] :=
  ∑ j : D, C (v j) * X ^ (m j + 1)

private theorem centrePoly_eval (m : D → ℕ) (v : D → ℝ) (T : ℝ) :
    (centrePoly m v).eval T = v ⬝ᵥ centre m T := by
  simp [centrePoly, centre, dotProduct, eval_finsetSum]

private theorem centrePoly_coeff (hm : Function.Injective m) (v : D → ℝ) (j : D) :
    (centrePoly m v).coeff (m j + 1) = v j := by
  rw [centrePoly, finsetSum_coeff, sum_eq_single j]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro k _ hk
    have hne : m j ≠ m k := fun h => hk (hm h).symm
    simp [coeff_C_mul, coeff_X_pow, hne]
  · simp

private theorem centrePoly_coeff_zero (m : D → ℕ) (v : D → ℝ) :
    (centrePoly m v).coeff 0 = 0 := by
  rw [centrePoly, finsetSum_coeff]
  exact sum_eq_zero fun k _ => by simp [coeff_X_pow]

/-- Pairing with the centre is unbounded for every nonzero vector. -/
theorem centre_abs_tendsto (hm : Function.Injective m) {v : D → ℝ} (hv : v ≠ 0) :
    Tendsto (fun T : ℝ => |v ⬝ᵥ centre m T|) atTop atTop := by
  have hne : centrePoly m v ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    intro h
    exact hj (by rw [← centrePoly_coeff hm v j, h, coeff_zero]; rfl)
  have hdeg : 0 < (centrePoly m v).degree := by
    rw [← natDegree_pos_iff_degree_pos]
    rcases Nat.eq_zero_or_pos (centrePoly m v).natDegree with h | h
    · exact absurd (by
        rw [eq_C_of_natDegree_eq_zero h, centrePoly_coeff_zero, map_zero]) hne
    · exact h
  simpa only [centrePoly_eval] using (centrePoly m v).abs_tendsto_atTop hdeg

/-- For large `T` the pairing dominates every constant of bounded size, so the
sign of the sum is the sign of the pairing alone. -/
theorem eventually_dominate (hm : Function.Injective m) {v : D → ℝ} (hv : v ≠ 0) (M : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, |a| ≤ M →
      ((0 < a + v ⬝ᵥ centre m T) ↔ (0 < v ⬝ᵥ centre m T)) ∧ a + v ⬝ᵥ centre m T ≠ 0 := by
  filter_upwards [(centre_abs_tendsto hm hv).eventually_gt_atTop M] with T hT a ha
  set P := v ⬝ᵥ centre m T with hP
  have hlt : |a| < |P| := lt_of_le_of_lt ha hT
  have h1 : -|P| < a := by
    have := neg_abs_le a
    linarith [neg_lt_neg hlt]
  have h2 : a < |P| := lt_of_le_of_lt (le_abs_self a) hlt
  have hnn : (0:ℝ) ≤ |a| := abs_nonneg a
  rcases abs_cases P with ⟨he, hpos⟩ | ⟨he, hneg⟩
  · rw [he] at h1 h2 hlt
    refine ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, by intro h; linarith⟩
  · rw [he] at h1 h2 hlt
    constructor
    · constructor
      · intro h; linarith
      · intro h; linarith
    · intro h; linarith

/-- The same, for a finite family of constants. -/
theorem eventually_dominate_family {α : Type*} [Finite α] (hm : Function.Injective m)
    {v : D → ℝ} (hv : v ≠ 0) (A : α → ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ a : α,
      ((0 < A a + v ⬝ᵥ centre m T) ↔ (0 < v ⬝ᵥ centre m T)) ∧ A a + v ⬝ᵥ centre m T ≠ 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ a, |A a| ≤ M := by
    rcases isEmpty_or_nonempty α with hα | hα
    · exact ⟨0, fun a => (hα.false a).elim⟩
    · obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => |A a|
      exact ⟨|A a₀|, ha₀⟩
  filter_upwards [eventually_dominate hm hv M] with T hT a using hT (A a) (hM a)

end Centre

/-! ## Splitting multipliers and slacks by the centre -/

section Rows

variable {ι D : Type*} [Fintype D] {L : ι → D → ℝ} {I : Finset ι}

/-- The projection solving the unit offsets at `i`; its point is the vector of
the selected row span dual to the `i`-th multiplier. -/
def dualPoint (L : ι → D → ℝ) (ind : LinearIndependent ℝ (fun i : I => L i)) (i : ι) :
    Projection L (fun k => if k = i then (1 : ℝ) else 0) 0 I :=
  Classical.choice (projection_exists ind _ 0)

theorem dualPoint_ne_zero (ind : LinearIndependent ℝ (fun i : I => L i)) {i : ι} (hi : i ∈ I) :
    (dualPoint L ind i).point ≠ 0 := by
  intro h
  have := (dualPoint L ind i).onRow i hi
  rw [h, dotProduct_zero] at this
  simp at this

/-- A multiplier is an offset functional minus a centre functional. The centre
part does not involve the offsets at all. -/
theorem coeff_eq_dual (ind : LinearIndependent ℝ (fun i : I => L i)) {i : ι} (hi : i ∈ I)
    (b : ι → ℝ) (c : D → ℝ) (p : Projection L b c I) :
    p.coeff i =
      (∑ k ∈ I, (dualPoint L ind i).coeff k * b k) - (dualPoint L ind i).point ⬝ᵥ c := by
  set q := dualPoint L ind i with hq
  have hrow : ∀ k ∈ I, q.point ⬝ᵥ L k = if k = i then (1 : ℝ) else 0 := by
    intro k hk
    rw [dotProduct_comm]
    exact q.onRow k hk
  have hsplit : q.point ⬝ᵥ (p.point - c) = p.coeff i := by
    rw [p.normal, dotProduct_sum]
    have : ∀ j ∈ I, q.point ⬝ᵥ (p.coeff j • L j) = if j = i then p.coeff i else 0 := by
      intro j hj
      rw [dotProduct_smul, smul_eq_mul, hrow j hj]
      split
      next h => subst h; ring
      next => ring
    rw [sum_congr rfl this, sum_ite_eq' I i]
    simp [hi]
  have hpoint : q.point ⬝ᵥ p.point = ∑ k ∈ I, q.coeff k * b k := by
    have hn : q.point = ∑ k ∈ I, q.coeff k • L k := by
      simpa using q.normal
    rw [hn, sum_dotProduct]
    exact sum_congr rfl fun k hk => by rw [smul_dotProduct, smul_eq_mul, p.onRow k hk]
  rw [← hsplit, dotProduct_sub, hpoint]

/-- The slack of an arbitrary row at the projection splits into an offset part
and a centre part, with coefficients independent of both. -/
theorem row_slack (ind : LinearIndependent ℝ (fun i : I => L i)) (j : ι) :
    ∃ α : ι → ℝ, ∀ (b : ι → ℝ) (c : D → ℝ) (p : Projection L b c I),
      L j ⬝ᵥ p.point - b j =
        ((∑ i ∈ I, α i * b i) - b j) + (L j - ∑ i ∈ I, α i • L i) ⬝ᵥ c := by
  obtain ⟨α, hα⟩ := projection_row_affine ind j
  refine ⟨α, fun b c p => ?_⟩
  rw [hα b c p, sub_dotProduct, sum_dotProduct]
  have : ∀ i ∈ I, (α i • L i) ⬝ᵥ c = α i * (L i ⬝ᵥ c) := fun i _ => by
    rw [smul_dotProduct, smul_eq_mul]
  rw [sum_congr rfl this]
  have hexp : ∀ i ∈ I, α i * (b i - L i ⬝ᵥ c) = α i * b i - α i * (L i ⬝ᵥ c) :=
    fun i _ => by ring
  rw [sum_congr rfl hexp, sum_sub_distrib]
  ring

end Rows

end
end Sparse2
end ThresholdCounting.ProjectionGuard
