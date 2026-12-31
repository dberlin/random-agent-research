module

public import GuardSparse2

@[expose] public section

/-!
# The joint estimate under the sparse-difference hypothesis

`SparseGuard.joint` is the analogue of `GuardSparse.sparseJoint`: conditional
estimates of the selected bottom comparisons together with the patched top
answers, taken on the pinned product laws, assemble into a probability vector
within `A δ` of the true joint answer law on every event, where `A` counts the
signed terms.  `SparseGuard.call_card_le` bounds the number of conditional
calls by `2 ^ (d r) A`, exactly as in the row-sparse case.

The difference from `GuardSparse.lean` is entirely in the hypothesis: here the
residual rows may be dense, and only the differences along dependencies are
sparse after pinning.  Everything the estimate needs is supplied by
`Sparse2.exists_sparseGuard`.
-/

namespace ThresholdCounting.ProjectionGuard
namespace Sparse2

open Finset Filter Topology
open scoped Classical
noncomputable section

variable {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
  [Fintype Ω] [DecidableEq Ω]
variable {L E : ι → D → ℝ} {θ : ι → ℝ} {e : ι → ℕ} {weak : ι → Bool} {d : ℕ}

/-- The pinned mass is the mass of the cell. -/
theorem keyMass_eq_sum {μ : D → Bool → ℝ} (total : ∀ j, ∑ b, μ j b = 1)
    (S : Finset D) (a : S → Bool) :
    (∑ x, if restrictBits S x = a then bitLaw μ x else 0) = keyMass μ S a := by
  calc
    _ = ∑ x, keyMass μ S a * bitLaw (pinBits μ S a) x :=
      sum_congr rfl fun x _ => (keyMass_mul_pin μ S a x).symm
    _ = _ := by rw [← mul_sum, bitLaw_total (pinBits_total total _ _), mul_one]

namespace SparseGuard

variable (G : SparseGuard L E θ e weak d)

/-- The guard orientation; by construction it does not depend on the input. -/
def orientAt (I : IndependentSet L) (i : ι) : Bool :=
  (G.proj I (fun _ => false)).orientation i

omit [Fintype ι] [DecidableEq ι] [DecidableEq D] in
theorem orient_eq (I : IndependentSet L) (x : D → Bool) {i : ι} (hi : i ∈ I.val) :
    (G.proj I x).orientation i = G.orientAt I i := G.orient I x _ i hi

/-- The signed weight of a patched pattern. -/
def wt (I : IndependentSet L) (η : I.val → Bool) : ℝ :=
  ∏ i : I.val, if η i = G.orientAt I i then (1 : ℝ) else -1

omit [Fintype ι] [DecidableEq ι] [DecidableEq D] in
theorem weight_eq (I : IndependentSet L) (x : D → Bool) (η : I.val → Bool) :
    (G.proj I x).weight η = G.wt I η :=
  prod_congr rfl fun i _ => by rw [G.orient_eq I x i.property]

omit [Fintype ι] [DecidableEq ι] [DecidableEq D] in
theorem wt_unit (I : IndependentSet L) (η : I.val → Bool) :
    G.wt I η = if decide (G.wt I η = -1) then -1 else 1 := by
  have h : (G.wt I η) ^ 2 = 1 := by
    unfold wt
    rw [← prod_pow]
    exact prod_eq_one fun i _ => by split <;> norm_num
  rcases sq_eq_one_iff.mp h with he | he <;> simp [he]

/-- Selected rows become constants; every other answer is its local table. -/
def patchBits (z : Term L) (a : G.pin z.1 → Bool) (x : D → Bool) (i : ι) : Bool :=
  if h : i ∈ z.1.val then z.2 ⟨i, h⟩
  else G.table z.1 a i (restrictBits (G.scope z.1 i) x)

omit [Fintype ι] [DecidableEq D] in
theorem patchBits_eq (z : Term L) (x : D → Bool) :
    G.patchBits z (restrictBits (G.pin z.1) x) x = (G.proj z.1 x).patch z.2 := by
  funext i
  simp only [patchBits, Projection.patch]
  split
  · rfl
  · next h => exact G.table_eq z.1 x i h

/-- Joint answers before discarding the guard failures. -/
def patchTest (top : (ι → Bool) → Ω) (z : Term L) (a : G.pin z.1 → Bool)
    (x : D → Bool) : (z.1.val → Bool) × Ω :=
  (restrictBits z.1.val (originalAnswer weak (L + E) θ (bitVector x)),
    top (G.patchBits z a x))

def patchOK (I : IndependentSet L) (v : (I.val → Bool) × Ω) : Bool :=
  decide (∀ i : I.val, v.1 i = G.orientAt I i)

omit [DecidableEq D] [Fintype Ω] [DecidableEq Ω] in
theorem guard_ok (I : IndependentSet L) (x : D → Bool) (u : ι → Bool) (o : Ω) :
    (G.proj I x).guard u = if G.patchOK I (restrictBits I.val u, o) then 1 else 0 := by
  have hiff : (∀ i ∈ I.val, u i = (G.proj I x).orientation i) ↔
      (G.patchOK I (restrictBits I.val u, o) = true) := by
    simp only [patchOK, decide_eq_true_eq, restrictBits, Subtype.forall]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [G.orient_eq I x hi]
  unfold Projection.guard
  by_cases h : ∀ i ∈ I.val, u i = (G.proj I x).orientation i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun hc => h (hiff.mpr hc))]

/-- The exact signed summand at one input. -/
def guarded (top : (ι → Bool) → Ω) (z : Term L) (x : D → Bool) (o : Ω) : ℝ :=
  (G.proj z.1 x).guard (originalAnswer weak (L + E) θ (bitVector x)) *
    (if top ((G.proj z.1 x).patch z.2) = o then 1 else 0)

omit [DecidableEq D] [Fintype Ω] in
theorem guarded_eq (top : (ι → Bool) → Ω) (z : Term L) (x : D → Bool) (o : Ω) :
    G.guarded top z x o =
      (if G.patchOK z.1 (G.patchTest top z (restrictBits (G.pin z.1) x) x) ∧
        (G.patchTest top z (restrictBits (G.pin z.1) x) x).2 = o then 1 else 0) := by
  unfold guarded
  rw [G.guard_ok z.1 x _ (top ((G.proj z.1 x).patch z.2)), ite_mul, one_mul, zero_mul,
    ite_and]
  refine if_congr ?_ (if_congr ?_ rfl rfl) rfl
  · simp only [patchTest, G.patchBits_eq z x]
  · simp only [patchTest, G.patchBits_eq z x]

omit [Fintype Ω] [DecidableEq D] in
/-- The signed expansion of every output indicator, at every input. -/
theorem expand (top : (ι → Bool) → Ω) (x : D → Bool) (o : Ω) :
    (if top (originalAnswer weak (L + E) θ (bitVector x)) = o then (1 : ℝ) else 0) =
      ∑ z : Term L, (if decide (G.wt z.1 z.2 = -1) then -1 else 1) * G.guarded top z x o := by
  have key := interpolation (L := L) (b := perturb e weak (sparseOffsets E θ x) G.param)
    (c := G.base) (fun I h => G.proj ⟨I, h⟩ x) (fun I h => G.offSet ⟨I, h⟩ x)
    (originalAnswer weak (L + E) θ (bitVector x)) (bitVector x) (G.realized x)
    (fun u => if top u = o then (1 : ℝ) else 0)
  refine key.trans ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun I _ => ?_
  rw [Projection.difference, mul_sum]
  refine sum_congr rfl fun η _ => ?_
  rw [← G.wt_unit I η, ← G.weight_eq I x η]
  unfold guarded
  ring

omit [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] in
theorem cellMass_pin {μ : D → Bool → ℝ} (total : ∀ j, ∑ b, μ j b = 1)
    (z : Term L) (a : G.pin z.1 → Bool) :
    cellMass (bitLaw μ) (fun (z : Term L) (x : D → Bool) => restrictBits (G.pin z.1) x) z a
      = keyMass μ (G.pin z.1) a := by
  unfold cellMass
  exact keyMass_eq_sum total _ a

omit [Fintype Ω] in
/-- Conditioning on a positive pinned cell is exactly pinning those
coordinates.  The guard-success mass is retained, not renormalized. -/
theorem conditional_eq {μ : D → Bool → ℝ} (total : ∀ j, ∑ b, μ j b = 1)
    (top : (ι → Bool) → Ω) (z : Term L) (a : G.pin z.1 → Bool)
    (ha : 0 < keyMass μ (G.pin z.1) a) :
    cellLaw (bitLaw μ) (fun (z : Term L) (x : D → Bool) => restrictBits (G.pin z.1) x)
        (G.guarded top) z a =
      SignedLaw.guarded (bitLaw (pinBits μ (G.pin z.1) a))
        (G.patchTest top z a) (G.patchOK z.1) Prod.snd := by
  funext o
  unfold cellLaw
  rw [G.cellMass_pin total z a, div_eq_iff ha.ne', mul_comm, SignedLaw.guarded, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_ite, keyMass_mul_pin, mul_zero, G.guarded_eq top z x o]
  by_cases h : restrictBits (G.pin z.1) x = a
  · subst h; simp
  · simp [h]

/-- The total pinned mass of each term is one. -/
theorem keyMass_total {μ : D → Bool → ℝ} (total : ∀ j, ∑ b, μ j b = 1) (S : Finset D) :
    ∑ a : S → Bool, keyMass μ S a = 1 := by
  simp only [← keyMass_eq_sum total S]
  rw [sum_comm]
  simp [bitLaw_total total]

/-- **The joint estimate.**  Conditional estimates of the selected bottom
comparisons and the patched top answers on the pinned product laws give one
probability vector within `A δ` of the true joint answer law on every event. -/
theorem joint {μ : D → Bool → ℝ} (hw : ∀ j b, 0 ≤ μ j b) (total : ∀ j, ∑ b, μ j b = 1)
    (top : (ι → Bool) → Ω) (δ : ℝ)
    (v : ∀ z : Term L, (G.pin z.1 → Bool) → (z.1.val → Bool) × Ω → ℝ)
    (err : ∀ (z : Term L) (a : G.pin z.1 → Bool), 0 < keyMass μ (G.pin z.1) a →
      ∀ event : (z.1.val → Bool) × Ω → Bool,
        |(∑ u, if event u then v z a u else 0) -
          ∑ x, if event (G.patchTest top z a x) then
            bitLaw (pinBits μ (G.pin z.1) a) x else 0| ≤ δ)
    (small : (Fintype.card (Term L) : ℝ) * δ < 1) :
    let est := SignedLaw.estimate
      (fun (z : Term L) (a : G.pin z.1 → Bool) => keyMass μ (G.pin z.1) a)
      (fun (z : Term L) (_ : G.pin z.1 → Bool) => decide (G.wt z.1 z.2 = -1))
      (fun z a => SignedLaw.guarded (v z a) id (G.patchOK z.1) Prod.snd)
    (∀ o, 0 ≤ est o) ∧ (∑ o, est o = 1) ∧ SignedLaw.Close est
      (fun o => ∑ x, if top (originalAnswer weak (L + E) θ (bitVector x)) = o then
        bitLaw μ x else 0) ((Fintype.card (Term L) : ℝ) * δ) := by
  intro est
  have hlaw : ∀ x : D → Bool, (0 : ℝ) ≤ bitLaw μ x :=
    fun x => prod_nonneg fun j _ => hw j (x j)
  have hmass : ∀ (z : Term L) (a : G.pin z.1 → Bool),
      cellMass (bitLaw μ) (fun (z : Term L) (x : D → Bool) => restrictBits (G.pin z.1) x) z a
        = keyMass μ (G.pin z.1) a := fun z a => G.cellMass_pin total z a
  have hmassfun : cellMass (bitLaw μ)
      (fun (z : Term L) (x : D → Bool) => restrictBits (G.pin z.1) x)
      = fun (z : Term L) (a : G.pin z.1 → Bool) => keyMass μ (G.pin z.1) a :=
    funext fun z => funext fun a => hmass z a
  have hdec := cell_decompose (bitLaw μ) hlaw
    (fun (z : Term L) (x : D → Bool) => restrictBits (G.pin z.1) x)
    (fun (z : Term L) (_ : G.pin z.1 → Bool) => decide (G.wt z.1 z.2 = -1))
    (G.guarded top) (fun x => top (originalAnswer weak (L + E) θ (bitVector x)))
    (fun x o => G.expand top x o)
  rw [hmassfun] at hdec
  refine SignedLaw.estimate_spec
    (fun (z : Term L) (a : G.pin z.1 → Bool) => keyMass μ (G.pin z.1) a)
    (fun (z : Term L) (_ : G.pin z.1 → Bool) => decide (G.wt z.1 z.2 = -1))
    (q := fun (z : Term L) (a : G.pin z.1 → Bool) =>
      cellLaw (bitLaw μ) (fun (z : Term L) (x : D → Bool) => restrictBits (G.pin z.1) x)
        (G.guarded top) z a)
    (fun z a => prod_nonneg fun j _ => hw j (a j))
    (fun z => keyMass_total total _) ?_ hdec ?_ ?_ small
  · intro z a ha
    rw [G.conditional_eq total top z a ha]
    exact SignedLaw.guarded_error _ _ id _ _ _ (err z a ha)
  · exact fun o => sum_nonneg fun x _ => by split; exact hlaw x; exact le_rfl
  · rw [sum_comm]
    simp [bitLaw_total total]

/-- At most `2 ^ (d r)` pinned cells per signed term. -/
theorem call_card_le :
    Fintype.card (Σ z : Term L, (G.pin z.1 → Bool)) ≤
      2 ^ (d * Module.finrank ℝ (Submodule.span ℝ (Set.range L))) * Fintype.card (Term L) := by
  rw [Fintype.card_sigma, Nat.mul_comm, ← card_univ, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun z _ => ?_
  have h1 : Fintype.card (G.pin z.1 → Bool) = 2 ^ (G.pin z.1).card := by simp
  rw [h1]
  refine Nat.pow_le_pow_right (by decide) ((G.pin_card z.1).trans
    (Nat.mul_le_mul_left _ ?_))
  have ind : LinearIndependent ℝ (fun i : z.1.val =>
      (⟨L i, Submodule.subset_span (Set.mem_range_self i.val)⟩ :
        Submodule.span ℝ (Set.range L))) :=
    z.1.property.codRestrict (Submodule.span ℝ (Set.range L)) _
  simpa only [Fintype.card_coe] using ind.fintype_card_le_finrank

end SparseGuard

/-- **Theorem 7, sparse-difference extension.**  Only the differences along
dependencies need be sparse after pinning at most `d |I|` coordinates; the
individual residual rows may be dense.  The deterministic data of Theorem 7 is
still available: at most `2 ^ (d r) A` conditional calls, each on a pinned
product law, each reading the pinned bits and at most `d` further bits per
remaining answer, and the resulting signed mixture repairs to a probability
vector within `A δ` of the joint answer law on every event. -/
theorem sparse_difference_joint (L E : ι → D → ℝ) (θ : ι → ℝ) (weak : ι → Bool) {d : ℕ}
    (H : SparseDiff L E d) {e : ι → ℕ} (inj : Function.Injective e)
    {μ : D → Bool → ℝ} (hw : ∀ j b, 0 ≤ μ j b) (total : ∀ j, ∑ b, μ j b = 1)
    (top : (ι → Bool) → Ω) :
    ∃ G : SparseGuard L E θ e weak d,
      Fintype.card (Σ z : Term L, (G.pin z.1 → Bool)) ≤
        2 ^ (d * Module.finrank ℝ (Submodule.span ℝ (Set.range L))) * Fintype.card (Term L) ∧
      ∀ (δ : ℝ) (v : ∀ z : Term L, (G.pin z.1 → Bool) → (z.1.val → Bool) × Ω → ℝ),
        (∀ (z : Term L) (a : G.pin z.1 → Bool), 0 < keyMass μ (G.pin z.1) a →
          ∀ event : (z.1.val → Bool) × Ω → Bool,
            |(∑ u, if event u then v z a u else 0) -
              ∑ x, if event (G.patchTest top z a x) then
                bitLaw (pinBits μ (G.pin z.1) a) x else 0| ≤ δ) →
        (Fintype.card (Term L) : ℝ) * δ < 1 →
        let est := SignedLaw.estimate
          (fun (z : Term L) (a : G.pin z.1 → Bool) => keyMass μ (G.pin z.1) a)
          (fun (z : Term L) (_ : G.pin z.1 → Bool) => decide (G.wt z.1 z.2 = -1))
          (fun z a => SignedLaw.guarded (v z a) id (G.patchOK z.1) Prod.snd)
        (∀ o, 0 ≤ est o) ∧ (∑ o, est o = 1) ∧ SignedLaw.Close est
          (fun o => ∑ x, if top (originalAnswer weak (L + E) θ (bitVector x)) = o then
            bitLaw μ x else 0) ((Fintype.card (Term L) : ℝ) * δ) := by
  obtain ⟨G⟩ := exists_sparseGuard L E θ weak H inj
  exact ⟨G, G.call_card_le, fun δ v err small => G.joint hw total top δ v err small⟩

end
end Sparse2
end ThresholdCounting.ProjectionGuard


