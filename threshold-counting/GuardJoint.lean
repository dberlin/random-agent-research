module

public import GuardPerturb
public import GuardSpan
public import SignedLaw

@[expose] public section

/-! One common perturbation for the entire finite input law. Each signed
term uses a projection computed from its selected offsets alone. -/
namespace ThresholdCounting.ProjectionGuard
open Finset Filter Topology
open scoped Classical
noncomputable section

variable {ι D X Ω : Type} [Fintype D] [Fintype ι] [DecidableEq ι]
    [Fintype X] [Fintype Ω] [DecidableEq Ω]

abbrev Term (L : ι → D → ℝ) := Σ I : IndependentSet L, I.val → Bool

/-- A key records enough of the input to reconstruct the selected offsets.
No information about an unselected offset is required by `recover`. -/
structure Keys (L : ι → D → ℝ) (b : X → ι → ℝ) where
  A : IndependentSet L → Type
  finite : ∀ I, Fintype (A I)
  key : ∀ I, X → A I
  recover : ∀ I, A I → ι → ℝ
  agree : ∀ I x i, i ∈ I.val → recover I (key I x) i = b x i

attribute [local instance] Keys.finite

variable {L : ι → D → ℝ} {b : X → ι → ℝ}

/-- Transport the same point and multipliers to the actual offset vector. -/
def Keys.atInput (K : Keys L b) {e : ι → ℕ} {weak : ι → Bool} {t : ℝ} {c : D → ℝ}
    (I : IndependentSet L) (x : X)
    (p : Projection L (perturb e weak (K.recover I (K.key I x)) t) c I.val) :
    Projection L (perturb e weak (b x) t) c I.val where
  point := p.point
  coeff := p.coeff
  normal := p.normal
  onRow i hi := by rw [p.onRow i hi]; simp only [perturb, K.agree I x i hi]

omit [Fintype ι] [DecidableEq ι] in
/-- Signs are fixed once the key is known. -/
private theorem unitWeight {b' : ι → ℝ} {c : D → ℝ} {I : Finset ι}
    (p : Projection L b' c I) (η : I → Bool) :
    p.weight η = if decide (p.weight η = -1) then -1 else 1 := by
  have h : (p.weight η)^2 = 1 := by
    unfold Projection.weight
    rw [← prod_pow]
    apply prod_eq_one
    intro i _
    split <;> norm_num
  rcases sq_eq_one_iff.mp h with e|e <;> simp [e]

/-- At every input the signed patches reproduce every statistic of the
original answers, including ties. The common parameter can be arbitrarily small. -/
theorem Keys.expand (K : Keys L b) (weak : ι → Bool) (c : D → ℝ) (y : X → D → ℝ)
    {e : ι → ℕ} (inj : Function.Injective e) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ p : ∀ I : IndependentSet L, ∀ a : K.A I,
        Projection L (perturb e weak (K.recover I a) t) c I.val,
      ∀ x (f : (ι → Bool) → ℝ),
        let u := originalAnswer weak L (b x) (y x)
        f u = ∑ z : Term L,
          let q := K.atInput z.1 x (p z.1 (K.key z.1 x))
          q.weight z.2 * (q.guard u * f (q.patch z.2)) := by
  filter_upwards [eventually_perturb_family weak L c inj b y zero_lt_one] with t ht
  let p (I : IndependentSet L) (a : K.A I) := Classical.choice
    (projection_exists I.property (perturb e weak (K.recover I a) t) c)
  refine ⟨p, fun x f => ?_⟩
  let q (I : IndependentSet L) := K.atInput I x (p I (K.key I x))
  refine (interpolation (fun I h => q ⟨I,h⟩) (fun I h => (ht x).2 I h _)
    (originalAnswer weak L (b x) (y x)) (y x) (fun i => ((ht x).1 i).2) f).trans ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun I _ => ?_
  rw [Projection.difference, mul_sum]
  exact sum_congr rfl fun η _ => mul_left_comm _ _ _

/-- Partition weights and conditional expectations. Empty or zero-mass keys
return zero and impose no accuracy obligation. -/
def Keys.mass (K : Keys L b) (w : X → ℝ) (z : Term L) (a : K.A z.1) : ℝ :=
  ∑ x, if K.key z.1 x = a then w x else 0

def Keys.conditional (K : Keys L b) (w : X → ℝ) (g : Term L → X → Ω → ℝ)
    (z : Term L) (a : K.A z.1) (o : Ω) : ℝ :=
  (∑ x, if K.key z.1 x = a then w x * g z x o else 0) / K.mass w z a

omit [Fintype D] [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω] in
private theorem Keys.uncondition (K : Keys L b) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (g : Term L → X → Ω → ℝ) (z : Term L) (a : K.A z.1) (o : Ω) :
    K.mass w z a * K.conditional w g z a o =
      ∑ x, if K.key z.1 x = a then w x * g z x o else 0 := by
  unfold conditional
  by_cases h : K.mass w z a = 0
  · rw [h, zero_mul]
    symm
    refine sum_eq_zero fun x hx => ?_
    split
    next he =>
      have le : w x ≤ K.mass w z a := by
        unfold mass
        simpa only [ite_eq_left he] using single_le_sum
          (f := fun i => if K.key z.1 i = a then w i else 0)
          (fun i _ => by split; exact hw i; exact le_rfl) hx
      rw [le_antisymm (le.trans h.le) (hw x), zero_mul]
    next => rfl
  · exact mul_div_cancel₀ _ h

omit [Fintype D] [Fintype Ω] in
/-- A signed pointwise expansion gives the exact mixture required by
`SignedLaw.estimate_spec`, not just agreement of the total masses. -/
theorem Keys.decompose (K : Keys L b) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (neg : ∀ z : Term L, K.A z.1 → Bool) (g : Term L → X → Ω → ℝ) (out : X → Ω)
    (expand : ∀ x o, (if out x = o then (1 : ℝ) else 0) =
      ∑ z : Term L, (if neg z (K.key z.1 x) then -1 else 1) * g z x o) :
    SignedLaw.mixture (K.mass w) neg (K.conditional w g) =
      fun o => ∑ x, if out x = o then w x else 0 := by
  funext o
  unfold SignedLaw.mixture
  calc
    _ = ∑ z : Term L, ∑ a : K.A z.1, ∑ x, if K.key z.1 x = a then
          w x * ((if neg z a then -1 else 1) * g z x o) else 0 := by
      refine sum_congr rfl fun z _ => sum_congr rfl fun a _ => ?_
      cases h : neg z a
      · simp [K.uncondition w hw]
      · simp only [ite_true, neg_mul, K.uncondition w hw, ← sum_neg_distrib]
        refine sum_congr rfl fun x _ => ?_
        split <;> simp
    _ = ∑ x, w x * ∑ z : Term L, (if neg z (K.key z.1 x) then -1 else 1) * g z x o := by
      simp only [mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_comm]
      simp
    _ = _ := by simp_rw [← expand]; simp

/-- Conditional estimates on the actual selected projections give a positive
joint law with the signed term count as the only accuracy loss. -/
theorem Keys.joint (K : Keys L b) (weak : ι → Bool) (c : D → ℝ) (y : X → D → ℝ)
    {e : ι → ℕ} (inj : Function.Injective e) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (total : ∑ x, w x = 1) (top : (ι → Bool) → Ω) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ p : ∀ I : IndependentSet L, ∀ a : K.A I,
        Projection L (perturb e weak (K.recover I a) t) c I.val,
      let u := fun x => originalAnswer weak L (b x) (y x)
      let neg := fun (z : Term L) (a : K.A z.1) => decide ((p z.1 a).weight z.2 = -1)
      let g := fun (z : Term L) x o =>
        let q := K.atInput z.1 x (p z.1 (K.key z.1 x))
        q.guard (u x) * (if top (q.patch z.2) = o then (1 : ℝ) else 0)
      ∀ (δ : ℝ) (v : ∀ z : Term L, K.A z.1 → Ω → ℝ),
        (∀ z a, 0 < K.mass w z a → SignedLaw.Close (v z a) (K.conditional w g z a) δ) →
        Fintype.card (Term L) * δ < 1 →
        let est := SignedLaw.estimate (K.mass w) neg v
        (∀ o, 0 ≤ est o) ∧ (∑ o, est o = 1) ∧ SignedLaw.Close est
          (fun o => ∑ x, if top (u x) = o then w x else 0) (Fintype.card (Term L) * δ) := by
  filter_upwards [K.expand weak c y inj] with t ht
  obtain ⟨p,hp⟩ := ht
  refine ⟨p, ?_⟩
  intro u neg g δ v err small
  have splitLaw := K.decompose w hw neg g (fun x => top (u x)) (by
    intro x o
    refine (hp x (fun a => if top a = o then 1 else 0)).trans ?_
    refine sum_congr rfl fun z _ => ?_
    exact congrArg (· * g z x o) (unitWeight (p z.1 (K.key z.1 x)) z.2))
  refine SignedLaw.estimate_spec (K.mass w) neg ?_ ?_ err splitLaw ?_ ?_ small
  · intro z a
    exact sum_nonneg fun x _ => by split; exact hw x; exact le_rfl
  · intro z
    unfold mass
    rw [sum_comm]
    simp [total]
  · intro o
    exact sum_nonneg fun x _ => by split; exact hw x; exact le_rfl
  · rw [sum_comm]
    simp [total]

end
end ThresholdCounting.ProjectionGuard
