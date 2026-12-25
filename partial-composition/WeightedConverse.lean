module
public import WeightedRealFormula
public import WeightedAverage
public import WeightedBlock
public import WeightedCenter
public import WeightedPrices
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open scoped Classical

variable {n : ℕ} {μ γ : Fin n → ℝ} {B : ℝ} {P : (Fin n → ℝ) → ℝ}
  {f : Promise (Cube (Fin n))}

/-- We retain the unit bound everywhere but test the margin only when every
sign is specified. The weaker margin 1/3 already suffices for the converse. -/
def Known (f : Promise (Cube (Fin n))) (γ : Fin n → ℝ) (P : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ t, (∀ i, |t i| ≤ 1) → |P t| ≤ 1) ∧ ∀ t, (∀ i, |t i| ≤ 1) →
    ∀ z b, f z = some b → (∀ i, γ i ≤ sgn (z i) * t i) → 1/3 ≤ sgn b * P t

theorem Robust.known (h : Robust f γ P) : Known f γ P := by
  refine ⟨h.1,fun t ht z b hz e => (by norm_num : (1:ℝ)/3 ≤ 3/5).trans (h.2 t b ⟨ht,?_⟩)⟩
  intro y hy
  exact (congrArg f (funext fun i => hy i (z i) (e i))).trans hz

private theorem substitute {J : Fin n → Type} [∀ i, Fintype (J i)]
    (g : ∀ i, Promise (Cube (J i))) (t : ∀ i, Cube (J i) → ℝ)
    (unit : ∀ i x, |t i x| ≤ 1)
    (legal : ∀ i x b, g i x = some b → γ i ≤ sgn b * t i x)
    {L : ℝ} (hl : 0 ≤ L) (price : ∀ i, ∃ k : ℕ, (k : ℝ) ≤ L * μ i ∧ Deg bit k (t i))
    (hp : Cost μ B P) (good : Known f γ P) :
    (degree (blocks J) (composition f g) : ℝ) ≤ L * B := by
  let a (x : Blocks J) (i : Fin n) := t i (x i)
  have inner (i) : ∃ k : ℕ, (k : ℝ) ≤ L * μ i ∧ Deg (blocks J).coord k (fun x => a x i) := by
    obtain ⟨k,cap,hk⟩ := price i
    refine ⟨k,cap,?_⟩
    have e := hk.subst (y:=(blocks J).coord) (fun x => x i) (a:=1)
      (fun j => Deg.var (x:=(blocks J).coord) (Sigma.mk i j))
    rwa [mul_one] at e
  obtain ⟨k,cap,hd⟩ := hp.subst a hl inner
  have bounded (x : Blocks J) (i) : |a x i| ≤ 1 := unit _ _
  refine le_trans (Nat.cast_le.mpr (minimum (p:=fun x => P (a x))
    ⟨hd,fun x => good.1 _ (bounded x),?_⟩)) cap
  intro x b hx
  unfold composition at hx
  split at hx
  · rename_i h
    exact good.2 _ (bounded x) h.choose b hx (fun i => legal i _ _ (h.choose_spec i))
  · contradiction

private theorem lower_of_substitution {J : Fin n → Type} [∀ i, Fintype (J i)]
    (g : ∀ i, Promise (Cube (J i))) (t : ∀ i, Cube (J i) → ℝ)
    (unit : ∀ i x, |t i x| ≤ 1)
    (legal : ∀ i x b, g i x = some b → γ i ≤ sgn b * t i x)
    {L : ℝ} (hl : 0 < L) (lp : 0 < lowerPrice)
    (price : ∀ i, ∃ k : ℕ, (k : ℝ) ≤ (2*(4*lowerPrice)*L) * μ i ∧ Deg bit k (t i))
    (pos : ∀ i, 0 < μ i / γ i) (order : Antitone (fun i => bdeg (g i)))
    (lo : ∀ i, L * (μ i / γ i) ≤ (bdeg (g i) : ℝ))
    (hp : Cost μ B P) (good : Known f γ P) :
    realFormula f (fun i => μ i / γ i) ≤ 8 * lowerPrice^2 * B := by
  have dg (i) : 0 < bdeg (g i) :=
    (Nat.cast_pos (α:=ℝ)).mp ((mul_pos hl (pos i)).trans_le (lo i))
  have lower := (formula_le_pair f g dg order).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pairDegree_le f g)) lp.le)
  have top := scale_formula f hl (fun i => (pos i).le) lo
  rw [realFormula_nat] at top
  have bound := substitute g t unit legal (by positivity) price hp good
  apply le_of_mul_le_mul_left _ hl
  exact ((top.trans lower).trans (mul_le_mul_of_nonneg_left bound lp.le)).trans_eq (by ring)

/-- Align degrees exactly by choosing parity lengths after determining the
central-layer degrees. No permutation or comparison across reordered ties is needed. -/
theorem Known.lower (good : Known f γ P) (hp : Cost μ B P)
    (hμ : ∀ i, 0 < μ i) (hg : ∀ i, 0 < γ i) (one : ∀ i, γ i ≤ 1)
    (ord : Antitone (fun i => μ i / γ i)) :
    realFormula f (fun i => μ i / γ i) ≤ 8 * lowerPrice^2 * B := by
  have lp : 0 < lowerPrice := by unfold lowerPrice incidencePrice; positivity
  obtain ⟨p,hp',fits,near⟩ := exists_price_indices γ hg one
  let F (i : Fin n) := twoLayers (2*p i-1) (p i-1) (p i) false
  let d (i : Fin n) := bdeg (F i)
  have pay (i) : 1 ≤ 4 * lowerPrice * γ i * d i := by
    have e : (p i : ℝ) ≤ lowerPrice * d i := center_price _ (hp' i)
    exact (near i).trans ((mul_le_mul_of_nonneg_left e
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hg i).le)).trans_eq (by ring))
  obtain ⟨L,k,hl,hk,order,lo,hi⟩ := exists_price_scale μ γ hμ hg ord d _ (by positivity) pay
  let J (i : Fin n) := Fin (2*p i-1) × Fin (k i)
  let g (i : Fin n) : Promise (Cube (J i)) := parityBlock (F i) (k i)
  have same : (fun i => bdeg (g i)) = fun i => k i * d i :=
    funext fun i => parityBlock_degree (F i) _ (hk i)
  refine lower_of_substitution g (fun i => parityAverage (p i) (k i))
    (fun i => abs_parityAverage_le_one (hp' i)) ?_ hl lp
    (fun i => ⟨k i,hi i,deg_parityAverage _ _⟩) (fun i => div_pos (hμ i) (hg i))
    (by rw [same]; exact order) ?_ hp good
  · intro i x b e
    rw [sgn_mul_parityAverage (hp' i) x b e]
    have hpi := hp' i
    rw [le_div_iff₀ (Nat.cast_pos.mpr (show 0 < 2*p i-1 by omega)),mul_comm]
    exact fits i
  · intro i
    rw [congrFun same i]
    exact lo i

#check Robust.known
#print axioms Robust.known
#check Known.lower
#print axioms Known.lower
end PartialComposition.Weighted
