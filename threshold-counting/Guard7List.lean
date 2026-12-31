module

public import Guard7Proj

@[expose] public section

/-!
# The explicit single-family list of Theorem 7

The estimator is rewritten with the guards and residual answer tables supplied
as explicit Boolean data, so that no perturbation parameter occurs anywhere in
the construction. The signs computed from first nonzero coefficients are the
answers of the perturbed system for every sufficiently small positive
parameter, which turns the existing accuracy proof into a statement about the
explicit algorithm.
-/

namespace ThresholdCounting.Guard7
open Finset Filter Topology ProductPanel
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.GuardList
open scoped Classical
noncomputable section

variable {ι D K : Type} [DecidableEq D] [Fintype D] [DecidableEq ι] [Fintype ι]
    [Fintype K] [DecidableEq K] {d : ℕ} {L E : ι → D → ℝ}
    (W : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (hd : ∀ i, (rowSupport E i).card ≤ d)
    (orient : ∀ I : IndependentSet L, SparseKey E I.val → ↥I.val → Bool)
    (ans : ∀ I : IndependentSet L, SparseKey E I.val → ∀ j : ι,
      (rowSupport E j → Bool) → Bool)

/-- The patched answers from explicit data: selected rows are the term's own
assignment, every other row reads its residual table. -/
def gpatchTable (z : Term L) (a : SparseKey E z.1.val) (i : ι)
    (u : rowSupport E i → Bool) : Bool :=
  if h : i ∈ z.1.val then z.2 ⟨i, h⟩ else ans z.1 a i u

def gpatchBits (z : Term L) (a : SparseKey E z.1.val) (x : D → Bool) (i : ι) : Bool :=
  gpatchTable ans z a i (restrictBits (rowSupport E i) x)

/-- The same integer panel instance as in Theorem 7's estimate, with the
explicit tables substituted into the top comparisons. -/
def gtables (z : Term L) (a : SparseKey E z.1.val) :
    ∀ k : Label z.1.val K, column D k → LocalScore (fun _ : D => Bool) (max 1 d)
  | .inl i => substitute W θ (fun j => {j}) (fun _ => by simp) id
      (fun j _ _ h => h j (mem_singleton_self j)) i.val
  | .inr l => substitute β τ (rowSupport E) (fun i => (hd i).trans (le_max_right ..))
      (gpatchBits ans z a) (fun i x y h => by
        have eq : restrictBits (rowSupport E i) x = restrictBits (rowSupport E i) y :=
          funext fun j => h j j.property
        rw [gpatchBits, gpatchBits, eq]) l

def gpatchOK (z : Term L) (a : SparseKey E z.1.val)
    (v : (z.1.val → Bool) × (K → Bool)) : Bool :=
  decide (∀ i : z.1.val, v.1 i = orient z.1 a i)

/-- The alternating sign of one term, as a rational product of units. -/
def gweight (z : Term L) (a : SparseKey E z.1.val) : ℚ :=
  ∏ i : z.1.val, if z.2 i = orient z.1 a i then (1 : ℚ) else -1

variable {δ : ℚ}

def gjointLaw (μ : D → Bool → ℚ) (hδ : 0 < δ) (z : Term L) (a : SparseKey E z.1.val) :=
  runLaw (pinQ μ (keySupport E z.1.val) a) (panelBits W β τ θ z.1.val) hδ
    (gtables W θ β τ hd ans z a) decode

/-- The signed, clipped and normalized estimate, from explicit data only. -/
def gestimate (μ : D → Bool → ℚ) (hδ : 0 < δ) :=
  SignedLaw.estimate
    (fun (z : Term L) (a : SparseKey E z.1.val) => ∏ j : keySupport E z.1.val, μ j (a j))
    (fun z a => decide (gweight orient z a = -1))
    (fun z a => SignedLaw.guarded (gjointLaw W θ β τ hd ans μ hδ z a) id
      (gpatchOK orient z a) Prod.snd)

/-- Replacing the projections by any data with the same guards and the same
residual answers does not change the estimate. -/
theorem gestimate_eq {e : ι → ℕ} {t : ℝ} {u : D → ℝ}
    (p : SparseProjections L E (realVec θ) e (fun _ => true) t u)
    (horient : ∀ (I : IndependentSet L) (a : SparseKey E I.val) (i : ↥I.val),
      (p I a).orientation i.val = orient I a i)
    (hans : ∀ (I : IndependentSet L) (a : SparseKey E I.val) (j : ι), j ∉ I.val →
      ∀ v, answerTable p I a j v = ans I a j v)
    (μ : D → Bool → ℚ) (hδ : 0 < δ) :
    gestimate W θ β τ hd orient ans μ hδ = estimate W β τ hd p μ hδ := by
  have bits_eq : ∀ (z : Term L) (a : SparseKey E z.1.val),
      gpatchBits ans z a = patchBits p z a := by
    intro z a
    funext x i
    simp only [gpatchBits, patchBits, gpatchTable, patchTable]
    by_cases h : i ∈ z.1.val
    · simp [h]
    · simp only [dite_eq_right h]
      exact (hans z.1 a i h _).symm
  have htab : ∀ (z : Term L) (a : SparseKey E z.1.val),
      gtables W θ β τ hd ans z a = tables W β τ hd p z a := by
    intro z a
    funext k
    cases k with
    | inl => rfl
    | inr l =>
      simp only [gtables, GuardPanel.tables]
      congr 1
      exact bits_eq z a
  have hok : ∀ (z : Term L) (a : SparseKey E z.1.val),
      gpatchOK (K := K) orient z a = patchOK (Ω := K → Bool) p z a := by
    intro z a
    funext v
    simp only [gpatchOK, patchOK, horient]
  have hwt : ∀ (z : Term L) (a : SparseKey E z.1.val),
      (p z.1 a).weight z.2 = ((gweight orient z a : ℚ) : ℝ) := by
    intro z a
    unfold Projection.weight gweight
    rw [Rat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [horient]; split <;> simp
  have hneg : ∀ (z : Term L) (a : SparseKey E z.1.val),
      decide ((p z.1 a).weight z.2 = -1) = decide (gweight orient z a = -1) := by
    intro z a
    refine Bool.decide_congr ?_
    rw [hwt z a]
    constructor <;> intro h <;> exact_mod_cast h
  have hjoint : ∀ (z : Term L) (a : SparseKey E z.1.val),
      gjointLaw W θ β τ hd ans μ hδ z a = jointLaw W β τ hd p μ hδ z a := by
    intro z a
    unfold gjointLaw jointLaw
    rw [htab z a]
  unfold gestimate estimate
  simp only [hjoint, hok, hneg]

/-- Two projections of the same perturbed system give the same estimate. -/
theorem estimate_same {e₁ e₂ : ι → ℕ} {t₁ t₂ : ℝ} {u₁ u₂ : D → ℝ}
    (p : SparseProjections L E (realVec θ) e₁ (fun _ => true) t₁ u₁)
    (q : SparseProjections L E (realVec θ) e₂ (fun _ => true) t₂ u₂)
    (horient : ∀ (I : IndependentSet L) (a : SparseKey E I.val) (i : ↥I.val),
      (p I a).orientation i.val = (q I a).orientation i.val)
    (hans : ∀ (I : IndependentSet L) (a : SparseKey E I.val) (j : ι), j ∉ I.val →
      ∀ v, answerTable p I a j v = answerTable q I a j v)
    (μ : D → Bool → ℚ) (hδ : 0 < δ) :
    estimate W β τ hd p μ hδ = estimate W β τ hd q μ hδ := by
  rw [← gestimate_eq W θ β τ hd (fun I a i => (q I a).orientation i.val)
      (fun I a j v => answerTable q I a j v) p horient hans μ hδ,
    ← gestimate_eq W θ β τ hd (fun I a i => (q I a).orientation i.val)
      (fun I a j v => answerTable q I a j v) q (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) μ hδ]

omit [DecidableEq D] [Fintype ι] in
/-- Projections of one and the same perturbed system agree on everything the
estimate reads. -/
theorem data_congr {b : ι → ℝ} {c : D → ℝ} {I : Finset ι}
    (p q : Projection L b c I) (ind : LinearIndependent ℝ (fun i : I => L i)) :
    p.point = q.point ∧ ∀ i ∈ I, p.orientation i = q.orientation i := by
  have hco := p.coeff_unique q ind
  refine ⟨?_, fun i hi => by simp only [Projection.orientation, hco i hi]⟩
  have h : p.point - c = q.point - c := by
    rw [p.normal, q.normal]
    exact Finset.sum_congr rfl fun i hi => by rw [hco i hi]
  exact sub_left_inj.mp h

end

section Theorem7
noncomputable section

variable {ι D K : Type} [DecidableEq D] [Fintype D] [DecidableEq ι] [Fintype ι]
    [Fintype K] [DecidableEq K] {d : ℕ}
    (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d) (μ : D → Bool → ℚ)

/-- Theorem 7's repaired joint estimate, computed from the explicit guards and
residual tables. No perturbation parameter occurs. -/
def estimateX {δ : ℚ} (ν : D → Bool → ℚ) (hδ : 0 < δ) :=
  gestimate (K := K) (L + E) θ β τ sparse (orientX L E θ) (ansX L E θ) ν hδ

/-- The conditional law under a supported prefix, from explicit data. -/
def prefixLawX {ξ : ℚ} (hξ : 0 < ξ) (s : Finset D) (x : D → Bool) :=
  estimateX L E θ β τ sparse (fixed μ s x) (perCall_pos (realRows L) hξ)

theorem prefixLawX_eq :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (ξ : ℚ) (hξ : 0 < ξ) (s : Finset D) (x : D → Bool),
      prefixLawX L E θ β τ sparse μ hξ s x =
        prefixLaw L E θ β τ sparse μ t hξ s x := by
  filter_upwards [eventually_explicit (L := L) (E := E) (θ := θ)] with t ht
  intro ξ hξ s x
  rw [prefixLawX, estimateX,
    gestimate_eq (L + E) θ β τ sparse (orientX L E θ) (ansX L E θ) (projS L E θ t) ht.1 ht.2]
  refine estimate_same (L + E) θ β τ sparse (projS L E θ t) (projections L E θ t) ?_ ?_ _ _
  · intro I a i
    exact (data_congr (projS L E θ t I a) (projections L E θ t I a) I.property).2 i.val i.property
  · intro I a j _ v
    unfold answerTable
    rw [(data_congr (projS L E θ t I a) (projections L E θ t I a) I.property).1]
    rfl

include sparse in
/-- The guard estimator, free of any perturbation parameter: at every prefix
it returns a probability vector within `3ξ/4` in total variation of the true
conditional law of the joint answer. -/
theorem prefixLawX_spec (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    (ξ : ℚ) (hξ : 0 < ξ) (h1 : ξ ≤ 1) (s : Finset D) (x : D → Bool) :
    let w := prefixLawX L E θ β τ sparse μ hξ s x
    (∀ o, 0 ≤ w o) ∧ (∑ o, w o = 1) ∧
      SignedLaw.Close w (atom (fixed μ s x) (answer L E θ β τ)) (3 * ξ / 4) := by
  obtain ⟨t, hspec, heq⟩ :=
    ((prefixLaw_spec L E θ β τ sparse μ hw total).and
      (prefixLawX_eq L E θ β τ sparse μ)).exists
  rw [show prefixLawX L E θ β τ sparse μ hξ s x = prefixLaw L E θ β τ sparse μ t hξ s x from
    heq ξ hξ s x]
  exact hspec s x ξ hξ h1

/-- The explicit list: one supported word per drawn label, with the label law
estimated from the explicit guards. -/
def constructX {ε : ℚ} (he : 0 < ε) :=
  GuardList.sample (GuardList.labelTable K).val μ (prefixLawX L E θ β τ sparse μ (GuardList.accuracy_pos D (K → Bool) he))
    (GuardList.length (K → Bool) ε)

theorem constructX_eq :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (ε : ℚ) (he : 0 < ε),
      constructX L E θ β τ sparse μ he = construct L E θ β τ sparse μ t he := by
  filter_upwards [prefixLawX_eq L E θ β τ sparse μ] with t ht
  intro ε he
  have hv : prefixLawX L E θ β τ sparse μ (GuardList.accuracy_pos D (K → Bool) he) =
      prefixLaw L E θ β τ sparse μ t (GuardList.accuracy_pos D (K → Bool) he) := by
    funext s x
    exact ht _ _ s x
  unfold constructX construct
  rw [hv]

include sparse in
/-- Theorem 7, single family, with the list produced by the explicit
algorithm: projections by rational elimination and perturbation signs read
from first nonzero coefficients. The length is `⌈2 · 2^k / ε⌉`. -/
theorem rational_list_explicit (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1)
    {ε : ℚ} (he : 0 < ε) (h1 : ε ≤ 1) :
    0 < GuardList.length (K → Bool) ε ∧
    (∀ j, 0 < wordMass (A := fun _ : D => Bool) μ (constructX L E θ β τ sparse μ he j)) ∧
    ∀ event : (K → Bool) → Bool,
      let f := fun x => event (test β τ (test (L + E) θ x))
      eventFrequency (A := fun _ : D => Bool) (constructX L E θ β τ sparse μ he) f ∈
          Set.Icc (0 : ℚ) 1 ∧
        |eventFrequency (A := fun _ : D => Bool) (constructX L E θ β τ sparse μ he) f -
          eventMass (A := fun _ : D => Bool) μ f| ≤ ε := by
  obtain ⟨t, hspec, heq⟩ :=
    ((construct_spec L E θ β τ sparse μ hw total).and
      (constructX_eq L E θ β τ sparse μ)).exists
  have hx := hspec ε he h1
  rw [← heq ε he] at hx
  exact ⟨GuardList.length_pos _ he, hx.1, hx.2⟩

end
end Theorem7
end ThresholdCounting.Guard7
