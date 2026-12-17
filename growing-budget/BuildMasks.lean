module

public import CellLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Finset

/-- Input for the fair-mask argument. No completions, layers or good masks
are supplied. `slack` involves only total correlation and numerical sizes. -/
structure Eligible {m r w : ℕ} {L : Lists m r w} (μ : Law L) (R : Finset (Fin r))
    (s : Scale) (E : Finset (Input m)) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  anchors : ℕ
  γ : ℝ
  pos : 0 < γ
  live : a ≤ μ.live.card
  Y : Finset (Input m)
  eligible : Y ⊆ μ.X
  outside : Disjoint Y E
  many : ∀ x ∈ Y, (a:ℝ) ≤ γ * (μ.high R γ x).card
  red : ∀ x ∈ Y, a + (μ.live ∩ R.biUnion (L.touched x)).card ≤ c
  t : ℝ
  tpos : 0 < t
  slack : (∑ x ∈ μ.X, -log (μ.reference R x)) +
      exp t * (μ.X.card * exp (-(1-log 2)*a) + d * (μ.X.card / (2:ℝ)^a)) ≤
      ((Y.card:ℝ)-anchors)*t
  margins : Margins μ.live.card a b c d anchors
  lower : exp (-(3 * (s.H:ℝ) * log 2)) * s.p * m ≤ a
  order : a ≤ b
  upper : (b:ℝ) ≤ 2 * s.p * m
  ratio : b ≤ 2^17 * s.H * a

namespace Eligible
variable {m r w : ℕ} {L : Lists m r w} {μ : Law L} {R : Finset (Fin r)}
    {s : Scale} {E : Finset (Input m)} (D : Eligible μ R s E)

abbrev B (z : ↥μ.X) := μ.layer R D.γ D.pos.le z

def key (z : ↥μ.X) (f : Input m) :=
  if D.a ≤ ((D.B z).fair f).card then (D.B z).fair f else μ.live

lemma key_bounds (z : ↥μ.X) (f : Input m) : D.key z f ⊆ μ.live ∧ D.a ≤ (D.key z f).card := by
  unfold key
  split
  · exact ⟨(filter_subset _ _).trans (filter_subset _ _), by assumption⟩
  · exact ⟨Subset.rfl,D.live⟩

def A (z : ↥μ.X) (f : Input m) := (exists_subset_card_eq (D.key_bounds z f).2).choose

lemma A_spec (z : ↥μ.X) (f : Input m) : D.A z f ⊆ D.key z f ∧ (D.A z f).card = D.a :=
  (exists_subset_card_eq (D.key_bounds z f).2).choose_spec

lemma fair (z : ↥μ.X) (f : Input m) (h : D.a ≤ ((D.B z).fair f).card) :
    D.A z f ⊆ (D.B z).fair f := by simpa [key,h] using (D.A_spec z f).1

def layerSet (z : ↥μ.X) (f y : Input m) :=
  D.Y.filter fun x => x ∈ μ.block R z ∧ D.a ≤ ((D.B z).fair f).card ∧
    ∀ j ∉ D.A z f, y j = x j

def fail (z : ↥μ.X) (f x : Input m) :=
  if (D.a:ℝ) ≤ D.γ * (μ.high R D.γ z).card ∧ ((D.B z).fair f).card < D.a then
    (D.B z).prob f x else 0

def short (x : Input m) := ∑ z, ∑ f, D.fail z f x

lemma fail_nonneg (z : ↥μ.X) (f x : Input m) : 0 ≤ D.fail z f x := by
  unfold fail; split; exact (D.B z).prob_nonneg ..; exact le_rfl

lemma short_bound : ∑ x ∈ D.Y, D.short x ≤ μ.X.card * exp (-(1-log 2)*D.a) := by
  have per (z : ↥μ.X) : (∑ x ∈ D.Y, ∑ f, D.fail z f x) ≤ exp (-(1-log 2)*D.a) := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
      sum_nonneg (fun f _ => D.fail_nonneg z f x))).trans
    rw [sum_comm]
    by_cases h : (D.a:ℝ) ≤ D.γ * (μ.high R D.γ z).card
    · apply le_trans _ ((D.B z).shortage D.a h)
      apply sum_le_sum
      intro f _
      by_cases hf : ((D.B z).fair f).card < D.a <;> simp [fail,h,hf,BernoulliLayer.mass]
    · simp [fail,h,(exp_pos _).le]
  unfold short
  rw [sum_comm]
  exact (sum_le_sum fun z _ => per z).trans (by simp)

abbrev Index (μ : Law L) := ↥μ.X × Input m × Input m

def weight (i : Index μ) := (D.B i.1).prob i.2.1 i.2.2 / 2^D.a

def members (i : Index μ) := D.layerSet i.1 i.2.1 i.2.2

theorem weight_sum : (∑ i, D.weight i) * (2:ℝ)^D.a = μ.X.card := by
  unfold weight
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [mul_assoc,inv_mul_cancel₀ (by positivity),mul_one,Fintype.sum_prod_type]
  have he (z : ↥μ.X) : ∑ p : Input m × Input m, (D.B z).prob p.1 p.2 = 1 := by
    rw [Fintype.sum_prod_type]; exact (D.B z).normalized
  simp [he]

lemma cover (x : Input m) (hx : x ∈ D.Y) :
    μ.reference R x ≤ D.short x + ∑ i, if x ∈ D.members i then D.weight i else 0 := by
  classical
  rw [μ.reference_mixture R D.pos.le x (D.eligible hx),Fintype.sum_prod_type]
  unfold short
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  by_cases hz : x ∈ μ.block R z
  · rw [ite_eq_left hz]
    apply sum_le_sum
    intro f _
    have hhi : (D.a:ℝ) ≤ D.γ * (μ.high R D.γ z).card := by
      rw [μ.high_eq R hz]; exact D.many x hx
    by_cases hf : D.a ≤ ((D.B z).fair f).card
    · have he := (D.B z).cover (x := x) (D.fair z f hf)
      rw [(D.A_spec z f).2] at he
      apply le_add_of_nonneg_of_le (D.fail_nonneg ..)
      simpa [members,layerSet,hx,hz,hf,weight] using he
    · simp [members,layerSet,hf,fail,hhi,lt_of_not_ge hf]
  · rw [ite_eq_right hz]
    apply sum_nonneg
    intro f _
    apply add_nonneg (D.fail_nonneg ..)
    exact sum_nonneg fun y _ => by
      split
      · exact div_nonneg ((D.B z).prob_nonneg f y) (by positivity)
      · exact le_rfl

/-- Construct the actual reference packing, integrating over all masks
and exterior assignments, without assuming their existence. -/
def packing : Packing μ R s E := by
  classical
  let e := (Fintype.equivFin (Index μ)).symm
  refine {
    a := D.a, b := D.b, c := D.c, d := D.d, anchors := D.anchors
    Y := D.Y, eligible := D.eligible, outside := D.outside
    n := Fintype.card (Index μ)
    mask := fun i => D.A (e i).1 (e i).2.1
    members := fun i => D.members (e i)
    sub := fun _ => filter_subset _ _
    size := fun i => ⟨(D.A_spec _ _).1.trans (D.key_bounds _ _).1,(D.A_spec _ _).2⟩
    posterior := ?_, same := ?_, red := ?_
    weight := fun i => D.weight (e i)
    nonneg := fun _ => div_nonneg (BernoulliLayer.prob_nonneg ..) (by positivity)
    short := D.short
    short_nonneg := fun x _ => sum_nonneg fun z _ => sum_nonneg fun f _ => D.fail_nonneg z f x
    cover := ?_, mass := μ.reference_mass R, weights := ?_
    t := D.t, tpos := D.tpos, slack := ?_, margins := D.margins
    lower := D.lower, order := D.order, upper := D.upper, ratio := D.ratio }
  · intro i x hx j hj
    obtain ⟨_,hz,hf,_⟩ := mem_filter.mp hx
    have hh : j ∈ μ.high R D.γ (e i).1 := (mem_filter.mp (D.fair _ _ hf hj)).1
    rw [μ.high_eq R hz] at hh
    exact D.pos.trans_le (mem_filter.mp hh).2
  · intro i x hx y hy
    obtain ⟨_,hx,_,ex⟩ := mem_filter.mp hx
    obtain ⟨_,hy,_,ey⟩ := mem_filter.mp hy
    rw [μ.block_eq R hx] at hy
    exact ⟨((μ.mem_block R).mp hy).2,fun j hj => (ey j hj).symm.trans (ex j hj)⟩
  · intro i x hx
    apply (card_union_le _ _).trans
    rw [(D.A_spec _ _).2]
    exact D.red x (mem_filter.mp hx).1
  · intro x hx
    rw [e.sum_comp (fun i => if x ∈ D.members i then D.weight i else 0)]
    exact D.cover x hx
  · rw [e.sum_comp D.weight]
    exact D.weight_sum.le
  · apply le_trans _ D.slack
    gcongr
    exact D.short_bound

#print axioms packing
end Eligible
end GrowingBudget
