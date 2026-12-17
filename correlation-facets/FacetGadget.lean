module
public import CorrelationFacets
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
namespace CorrelationFacets
open Finset

/-- Diagonal pairs encode the linear terms. `none` is the affine coordinate. -/
abbrev Col (X : Type) := Option (Sym2 X)
abbrev Form (X A : Type) := Col X → A
variable {X A : Type} [AddCommGroup A]

def coeff (f : Form X A) (x y : X) := f (some s(x,y))
omit [AddCommGroup A] in
theorem swap (f : Form X A) (x y : X) : coeff f x y = coeff f y x := by
  unfold coeff; rw [Sym2.eq_swap]

def eval (f : Form X A) (S : Finset X) := f none + ∑ e ∈ S.sym2, f (some e)
@[simp] theorem eval_empty (f : Form X A) : eval f ∅ = f none := by simp [eval]

theorem eval_insert [DecidableEq X] (f : Form X A) {S : Finset X} {x : X} (hx : x ∉ S) :
    eval f (insert x S) = eval f S + coeff f x x + ∑ y ∈ S, coeff f x y := by
  unfold eval
  rw [← cons_eq_insert x S hx, sym2_cons, sum_disjUnion, sum_map, cons_eq_insert,
    sum_insert hx]
  change f none + (coeff f x x + ∑ y ∈ S, coeff f x y + _) = _
  abel

@[simp] theorem eval_one (f : Form X A) (x : X) : eval f {x} = f none + coeff f x x := by
  simp [eval, coeff, Sym2.diag]

theorem eval_free (f : Form X A) (S : Finset X)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → coeff f x y = 0) :
    eval f S = f none + ∑ x ∈ S, coeff f x x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [eval_insert f hx, ih (fun a ha b hb => h a (by simp [ha]) b (by simp [hb])),
      sum_eq_zero (fun y hy => h x (by simp) y (by simp [hy]) (by rintro rfl; contradiction)),
      sum_insert hx]; abel

structure Graph (V : Type) where
  adj : V → V → Bool
  symm : ∀ i j, adj i j = adj j i
  loop : ∀ i, adj i i = false

variable {V H : Type}
def Clique (g : Graph V) (S : Finset V) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → g.adj i j = true
def Upper (g : Graph V) (k : ℤ) := ∀ S, Clique g S → (S.card : ℤ) ≤ k
def Maximum (g : Graph V) (k : ℤ) := Upper g k ∧ ∃ S, Clique g S ∧ (S.card : ℤ) = k

structure Helpers (g : Graph V) (H : Type) where
  star : V
  block : H → Finset V
  cover : V → H
  hub : ∀ a, star ∈ block a
  tie : ∀ i, i ∈ block (cover i)
  independent : ∀ a i, i ∈ block a → ∀ j, j ∈ block a → g.adj i j = false
  extend : ∀ i j, g.adj i j = false → ∃ a, i ∈ block a ∧ j ∈ block a
  maximal : ∀ a i, i ∉ block a → ∃ j ∈ block a, g.adj i j = true

abbrev Item (V H : Type) := V ⊕ H
abbrev Bit (V H : Type) := Bool ⊕ Item V H
abbrev ctl (b : Bool) : Bit V H := .inl b
abbrev item (i : Item V H) : Bit V H := .inr i
abbrev ord (v : V) : Item V H := .inl v
abbrev aux (a : H) : Item V H := .inr a

variable [DecidableEq V] [DecidableEq H] {g : Graph V} (P : Helpers g H)

def wt (k : ℤ) : Item V H → ℤ
  | .inl _ => 1
  | .inr _ => k - 1

def charge (k : ℤ) : Item V H → Item V H → ℤ
  | .inl i, .inl j => if g.adj i j then 0 else 1
  | .inl i, .inr a | .inr a, .inl i => if i ∈ P.block a then 0 else 1
  | .inr _, .inr _ => k - 1

omit [DecidableEq H] in
theorem charge_swap (k : ℤ) (x y : Item V H) : charge P k x y = charge P k y x := by
  cases x <;> cases y <;> simp [charge, g.symm]

def entry (k : ℤ) : Bit V H → Bit V H → ℤ
  | .inl a, .inl b => if a = b then 0 else k
  | .inl _, .inr i | .inr i, .inl _ => -wt k i
  | .inr i, .inr j => if i = j then wt k i else charge P k i j

theorem entry_swap (k : ℤ) (x y : Bit V H) : entry P k x y = entry P k y x := by
  cases x <;> cases y <;> simp [entry, eq_comm, charge_swap]
  split <;> simp_all

def normal (k : ℤ) : Form (Bit V H) ℤ
  | none => 0
  | some e => Sym2.lift ⟨entry P k, entry_swap P k⟩ e

@[simp] theorem normal_coeff (k : ℤ) (x y : Bit V H) :
    coeff (normal P k) x y = entry P k x y := rfl

@[simp] theorem normal_const (k : ℤ) : normal P k none = 0 := rfl

def Six (k : ℤ) (z : ℤ) := z = 0 ∨ z = 1 ∨ z = -1 ∨ z = k - 1 ∨ z = 1 - k ∨ z = k

theorem normal_six (k : ℤ) (c : Col (Bit V H)) : Six k (normal P k c) := by
  cases c with
  | none => exact Or.inl rfl
  | some e =>
    induction e using Sym2.ind with
    | _ x y =>
      change Six k (entry P k x y)
      rcases x with a|i|i <;> rcases y with b|j|j <;>
        simp only [entry, wt, charge, Six] <;> (try split_ifs) <;> simp

/-- Separate the two controls from the selected item set. -/
def base (S : Finset (Item V H)) : Finset (Bit V H) := S.image item
def mix (b : Bool) (S : Finset (Item V H)) := insert (ctl b) (base S)
def both (S : Finset (Item V H)) := insert (ctl true) (mix false S)

@[simp] theorem ctl_not_base (b : Bool) (S : Finset (Item V H)) : ctl b ∉ base S := by
  simp [base, ctl, item]

@[simp] theorem item_mem_base (x : Item V H) (S : Finset (Item V H)) :
    item x ∈ base S ↔ x ∈ S := by simp [base, item]

theorem sum_base (f : Bit V H → A) (S : Finset (Item V H)) :
    ∑ x ∈ base S, f x = ∑ i ∈ S, f (item i) := sum_image (fun _ _ _ _ h => Sum.inr.inj h)

theorem eval_mix (f : Form (Bit V H) A) (b : Bool) (S : Finset (Item V H)) :
    eval f (mix b S) = eval f (base S) + coeff f (ctl b) (ctl b) +
      ∑ i ∈ S, coeff f (ctl b) (item i) := by
  rw [mix, eval_insert _ (ctl_not_base _ _), sum_base]

theorem eval_both (f : Form (Bit V H) A) (S : Finset (Item V H)) :
    eval f (both S) = eval f (mix false S) + coeff f (ctl true) (ctl true) +
      (coeff f (ctl true) (ctl false) + ∑ i ∈ S, coeff f (ctl true) (item i)) := by
  rw [both, eval_insert _ (show ctl true ∉ mix false S by simp [mix, ctl, base, item]),
    mix, sum_insert (ctl_not_base _ _), sum_base]

theorem eval_base_insert (f : Form (Bit V H) A) {S : Finset (Item V H)} {x : Item V H}
    (hx : x ∉ S) : eval f (base (insert x S)) = eval f (base S) +
      coeff f (item x) (item x) + ∑ y ∈ S, coeff f (item x) (item y) := by
  rw [show base (insert x S) = insert (item x) (base S) by simp [base],
    eval_insert _ (by simpa only [item_mem_base] using hx), sum_base]

def score (k : ℤ) (S : Finset (Item V H)) := -eval (normal P k) (both S) + k

theorem score_insert (k : ℤ) {S : Finset (Item V H)} {x : Item V H} (hx : x ∉ S) :
    score P k (insert x S) = score P k S + wt k x - ∑ y ∈ S, charge P k x y := by
  have he : ∑ y ∈ S, coeff (normal P k) (item x) (item y) = ∑ y ∈ S, charge P k x y := by
    exact sum_congr rfl (fun y hy => ite_eq_right (show x ≠ y by rintro rfl; contradiction))
  unfold score
  rw [eval_both, eval_mix, eval_base_insert _ hx, he, sum_insert hx, sum_insert hx,
    eval_both, eval_mix]
  simp only [normal_coeff, item, ctl, entry, ite_true]; abel

@[simp] theorem score_empty (k : ℤ) : score P k ∅ = 0 := by
  simp [score, eval_both, eval_mix, base, ctl, entry]

omit [DecidableEq H] in
theorem charge_nonneg {k : ℤ} (hk : 1 ≤ k) (x y : Item V H) : 0 ≤ charge P k x y := by
  cases x <;> cases y <;> simp only [charge] <;> (try split_ifs) <;> omega

theorem mixed_nonneg {k : ℤ} (hk : 1 ≤ k) (S : Finset (Item V H)) :
    0 ≤ eval (normal P k) (base S) ∧ ∀ b, 0 ≤ eval (normal P k) (mix b S) := by
  induction S using Finset.induction_on with
  | empty => simp [eval_mix, base, ctl, entry]
  | @insert x S hx ih =>
    have hw : 0 ≤ wt k x := by cases x <;> simp [wt, hk]
    have hq : 0 ≤ ∑ y ∈ S, coeff (normal P k) (item x) (item y) := by
      apply sum_nonneg; intro y hy
      simpa only [normal_coeff, item, entry, ite_eq_right (show x ≠ y by rintro rfl; contradiction)]
        using charge_nonneg P hk x y
    constructor
    · rw [eval_base_insert _ hx, normal_coeff, show entry P k (item x) (item x) = wt k x from ite_eq_left rfl]
      exact add_nonneg (add_nonneg ih.1 hw) hq
    · intro b
      have h := ih.2 b
      rw [eval_mix] at h
      rw [eval_mix, eval_base_insert _ hx, sum_insert hx]
      simp only [normal_coeff, item, ctl, entry, ite_true] at h hq ⊢
      linarith

theorem free_score (k : ℤ) (S : Finset (Item V H))
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → charge P k i j = 0) :
    score P k S = ∑ x ∈ S, wt k x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [score_insert _ _ hi, sum_insert hi,
      ih (fun x hx y hy => h x (by simp [hx]) y (by simp [hy])),
      sum_eq_zero (fun y hy => h i (by simp) y (by simp [hy]) (by rintro rfl; contradiction))]
    omega

def vertices (D : Finset V) : Finset (Item V H) := D.image ord

theorem clique_score (k : ℤ) {D : Finset V} (h : Clique g D) :
    score P k (vertices D) = (D.card : ℤ) := by
  rw [free_score, vertices, sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  · simp [wt]
  · intro i hi j hj hij
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact ite_eq_left (h _ hx _ hy (fun e => hij (congrArg ord e)))

/-- A charged pair always pays for deleting one endpoint, including in the
    helper layers. This avoids counting the intersection of all helpers. -/
theorem score_bound {k : ℤ} (hk : 1 ≤ k) (hu : Upper g k) (S : Finset (Item V H)) :
    score P k S ≤ k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases bad : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ wt k i ≤ charge P k i j
    · obtain ⟨i,hi,j,hj,hij,hle⟩ := bad
      have h := ih _ (erase_ssubset hi)
      have hcost := single_le_sum (f := charge P k i) (fun y _ => charge_nonneg P hk i y)
        (mem_erase.mpr ⟨hij.symm,hj⟩)
      rw [← insert_erase hi, score_insert _ _ (notMem_erase i S)]
      omega
    push Not at bad
    have hc : Clique g S.toLeft := by
      intro i hi j hj hij
      have h := bad _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj) (by simpa)
      simp [wt, charge] at h; split at h <;> first | assumption | omega
    by_cases hh : ∃ a : H, aux a ∈ S
    · obtain ⟨a,ha⟩ := hh
      have ha' : ∀ b : H, aux b ∈ S → b = a := by
        intro b hb; by_contra hba
        exact lt_irrefl _ (bad _ hb _ ha (fun e => hba (Sum.inr.inj e)))
      have inside (i : V) (hi : ord i ∈ S) : i ∈ P.block a := by
        have h := bad _ hi _ ha (by simp [ord, aux])
        simp [wt, charge] at h; split at h <;> first | assumption | omega
      have hsmall : (S.erase (aux a)).card ≤ 1 := by
        apply card_le_one.mpr
        rintro (i|b) hi (j|c) hj
        · by_contra hne
          have hi' := (mem_erase.mp hi).2
          have hj' := (mem_erase.mp hj).2
          have h := hc i (mem_toLeft.mpr hi') j (mem_toLeft.mpr hj') (fun e => hne (congrArg Sum.inl e))
          rw [P.independent a i (inside i hi') j (inside j hj')] at h; contradiction
        · exact False.elim ((mem_erase.mp hj).1 (congrArg aux (ha' c (mem_erase.mp hj).2)))
        · exact False.elim ((mem_erase.mp hi).1 (congrArg aux (ha' b (mem_erase.mp hi).2)))
        · exact False.elim ((mem_erase.mp hi).1 (congrArg aux (ha' b (mem_erase.mp hi).2)))
      have hrest : score P k (S.erase (aux a)) ≤ 1 := by
        obtain ⟨x,hx⟩ | h := (S.erase (aux a)).eq_empty_or_nonempty.symm
        · have e := eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => card_le_one.mp hsmall _ hy _ hx⟩
          rw [e, free_score P k _ (by simp), sum_singleton]
          cases x with
          | inl => simp [wt]
          | inr b => exact False.elim ((mem_erase.mp hx).1 (congrArg aux (ha' b (mem_erase.mp hx).2)))
        · simp [h]
      have hn := sum_nonneg (s := S.erase (aux a)) (fun y _ => charge_nonneg P hk (aux a) y)
      rw [← insert_erase ha, score_insert _ _ (notMem_erase _ _), show wt k (aux a : Item V H) = k-1 from rfl]
      omega
    · have he : S = vertices (H := H) S.toLeft := by
        ext x; cases x with
        | inl i => simp [vertices, ord]
        | inr a => simp [vertices, ord, show Sum.inr a ∉ S from fun h => hh ⟨a,h⟩]
      exact (congrArg (score P k) he).trans (clique_score P k hc) |>.le.trans (hu _ hc)

def Valid (f : Form X ℤ) := ∀ S, 0 ≤ eval f S

theorem valid_iff {k : ℤ} (hk : 1 ≤ k) : Valid (normal P k) ↔ Upper g k := by
  constructor
  · intro h D hd
    have hs := clique_score P k hd
    unfold score at hs
    have := h (both (vertices D)); omega
  · intro hu T
    let S := T.toRight
    have hb := mixed_nonneg P hk S
    have hs := score_bound P hk hu S
    unfold score at hs
    by_cases h : ctl true ∈ T <;> by_cases h' : ctl false ∈ T
    · have e : T = both S := by
        ext x; rcases x with (b|i)
        · cases b <;> simp [both, mix, h, h', ctl] at *
        · simp [both, mix, base, item, ctl, S]
      rw [e]; omega
    · have e : T = mix true S := by
        ext x; rcases x with (b|i)
        · cases b <;> simp [mix, base, item, ctl] at h h' ⊢ <;> assumption
        · simp [mix, base, item, ctl, S]
      rw [e]; exact hb.2 true
    · have e : T = mix false S := by
        ext x; rcases x with (b|i)
        · cases b <;> simp [mix, base, item, ctl] at h h' ⊢ <;> assumption
        · simp [mix, base, item, ctl, S]
      rw [e]; exact hb.2 false
    · have e : T = base S := by
        ext x; rcases x with (b|i)
        · cases b <;> simp [base, item, ctl] at h h' ⊢ <;> assumption
        · simp [base, item, S]
      rw [e]; exact hb.1

#print axioms valid_iff
end CorrelationFacets
