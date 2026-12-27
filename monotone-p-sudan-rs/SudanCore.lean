module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Expectations on finite sample spaces. A law is given in its linear-functional
presentation; in particular it need not be uniform on its support. -/
noncomputable section
open Finset
open scoped Classical
namespace Sudan

structure Law (α : Type) where
  E : (α → ℝ) → ℝ
  const : ∀ c, E (fun _ => c) = c
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  scale : ∀ c f, E (fun x => c * f x) = c * E f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → E f ≤ E g

def hit (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem hit_true {P : Prop} (h : P) : hit P = 1 := ite_eq_left h
@[simp] theorem hit_false {P : Prop} (h : ¬P) : hit P = 0 := ite_eq_right h

theorem hit_nonneg (P : Prop) : 0 ≤ hit P := by unfold hit; split <;> norm_num

theorem hit_mono {P Q : Prop} (h : P → Q) : hit P ≤ hit Q := by
  by_cases hp : P
  · rw [hit_true hp, hit_true (h hp)]
  · rw [hit_false hp]; exact hit_nonneg _

namespace Law
variable {α β : Type} (D : Law α)

def pr (f : α → Prop) : ℝ := D.E (fun x => hit (f x))

def point (x : α) : Law α where
  E f := f x
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono h := h x

def map (f : α → β) : Law β where
  E g := D.E (fun x => g (f x))
  const := D.const
  add g h := D.add (fun x => g (f x)) (fun x => h (f x))
  scale c g := D.scale c (fun x => g (f x))
  mono h := D.mono fun _ => h _

def mix (R : Law α) (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : Law α where
  E f := p * D.E f + (1-p) * R.E f
  const c := by rw [D.const, R.const]; ring
  add f g := by rw [D.add, R.add]; ring
  scale c f := by rw [D.scale, R.scale]; ring
  mono h := add_le_add (mul_le_mul_of_nonneg_left (D.mono h) hp)
    (mul_le_mul_of_nonneg_left (R.mono h) (sub_nonneg.mpr h1))

def uniform [Fintype α] [Nonempty α] : Law α where
  E f := (∑ i, f i) / Fintype.card α
  const c := by
    have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
    simp [mul_div_cancel_left₀ _ h]
  add f g := by rw [sum_add_distrib, add_div]
  scale c f := by rw [← mul_sum, mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem uniform_pr [Fintype α] [Nonempty α] (f : α → Prop) [DecidablePred f] :
    (uniform (α := α)).pr f = ((univ.filter f).card : ℝ) / Fintype.card α := by
  change (∑ i, hit (f i)) / _ = _
  have eq (x : α) : hit (f x) = if f x then 1 else 0 := by
    by_cases h : f x <;> simp [h]
  simp_rw [eq]
  rw [← sum_filter]
  simp

theorem sum (s : Finset β) (f : β → α → ℝ) :
    D.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, D.E (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [D.const]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [D.add, ih]

theorem pr_mono {f g : α → Prop} (h : ∀ x, f x → g x) : D.pr f ≤ D.pr g :=
  D.mono fun x => hit_mono (h x)

theorem pr_nonneg (f : α → Prop) : 0 ≤ D.pr f := by
  exact (D.const 0).symm.le.trans (D.mono fun x => hit_nonneg (f x))

theorem pr_one (f : α → Prop) : D.pr f ≤ 1 := by
  refine le_trans (D.mono (g := fun _ => 1) ?_) (D.const _).le
  intro x; dsimp [hit]; split <;> norm_num

theorem pr_all {f : α → Prop} (h : ∀ x, f x) : D.pr f = 1 := by
  simp [pr, h, D.const]

theorem pr_none {f : α → Prop} (h : ∀ x, ¬f x) : D.pr f = 0 := by
  simp [pr, h, D.const]

theorem pr_compl (f : α → Prop) : D.pr (fun x => ¬ f x) + D.pr f = 1 := by
  unfold pr
  rw [← D.add]
  convert D.const 1 using 2
  funext x; by_cases h : f x <;> simp [h]

theorem pr_or {f g h : α → Prop} (split : ∀ x, f x → g x ∨ h x) :
    D.pr f ≤ D.pr g + D.pr h := by
  unfold pr
  rw [← D.add]
  refine D.mono fun x => ?_
  by_cases hx : f x
  · rw [hit_true hx]
    rcases split x hx with a | a
    · rw [hit_true a]; exact le_add_of_nonneg_right (hit_nonneg _)
    · rw [hit_true a]; exact le_add_of_nonneg_left (hit_nonneg _)
  · rw [hit_false hx]; exact add_nonneg (hit_nonneg _) (hit_nonneg _)

theorem union {f : α → Prop} (s : Finset β) (g : β → α → Prop)
    (cover : ∀ x, f x → ∃ i ∈ s, g i x) : D.pr f ≤ ∑ i ∈ s, D.pr (g i) := by
  unfold pr
  rw [← D.sum s (fun i x => hit (g i x))]
  refine D.mono fun x => ?_
  by_cases hx : f x
  · obtain ⟨i, hi, h⟩ := cover x hx
    exact (hit_mono (fun _ => h)).trans (single_le_sum (f := fun j => hit (g j x))
      (fun j _ => hit_nonneg _) hi)
  · rw [hit_false hx]; exact sum_nonneg fun _ _ => hit_nonneg _

theorem commute [Fintype α] (R : Law β) (f : α → β → ℝ) :
    D.E (fun x => R.E (f x)) = R.E (fun y => D.E (fun x => f x y)) := by
  have decomp (g : α → ℝ) : D.E g = ∑ i, D.E (fun x => hit (x = i)) * g i := by
    have he : g = fun x => ∑ i, g i * hit (x = i) := by funext x; simp [hit]
    conv => lhs; rw [he, D.sum]
    simp only [D.scale, mul_comm]
  rw [decomp]
  simp_rw [decomp (fun x => f x _)]
  rw [R.sum]
  simp only [R.scale]

end Law

variable {V : Type} [DecidableEq V]

/-- Joint all-ones events characterize the independent Bernoulli product law. -/
def ProductLaw (p : ℝ) (D : Law (Finset V)) : Prop :=
  ∀ A : Finset V, D.pr (fun x => A ⊆ x) = p^A.card

/-- Generate an independent coin at each coordinate; no normalization factor. -/
theorem product_exists [Fintype V] {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ D : Law (Finset V), ProductLaw p D := by
  suffices h : ∀ s : Finset V, ∃ D : Law (Finset V), ∀ A : Finset V,
      D.pr (fun x => A ⊆ x) = if A ⊆ s then p^A.card else 0 by
    obtain ⟨D, hD⟩ := h univ
    exact ⟨D, fun A => by simpa using hD A⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Law.point ∅, fun A => ?_⟩
    change hit (A ⊆ ∅) = _
    by_cases ha : A = ∅ <;> simp [ha, hit]
  | @insert i s hi ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨(D.map (insert i)).mix D p hp h1, fun A => ?_⟩
    change p * D.pr (fun x => A ⊆ insert i x) + (1-p) * D.pr (fun x => A ⊆ x) = _
    have eq (x : Finset V) : A ⊆ insert i x ↔ A.erase i ⊆ x := by
      constructor
      · intro h j hj
        exact (mem_insert.mp (h (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      · intro h j hj
        by_cases e : j = i
        · simp [e]
        · exact mem_insert_of_mem (h (mem_erase.mpr ⟨e,hj⟩))
    simp_rw [eq, hD]
    by_cases ha : i ∈ A
    · have hn : ¬ A ⊆ s := fun hs => hi (hs ha)
      rw [ite_eq_right hn]
      split
      · rw [← card_erase_add_one ha, pow_succ]; ring
      · ring
    · rw [erase_eq_of_notMem ha]; split <;> ring

end Sudan
