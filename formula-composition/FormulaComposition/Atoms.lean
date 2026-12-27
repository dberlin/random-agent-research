module

public import FormulaComposition.ClusterDecomp
public import FormulaComposition.ConjunctionAndCorrelation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition

variable {α β : Type} {s : ℕ}

/-- A port of the outer formula carries an actual bounded inner formula. -/
abbrev Atom (α : Type) (s : ℕ) := {f : Formula α // f.leaves ≤ s}

def Formula.gate (b : Bool) (l r : Formula α) : Formula α :=
  if b then .and l r else .or l r

@[simp] theorem Formula.leaves_gate (b : Bool) (l r : Formula α) :
    (gate b l r).leaves = l.leaves + r.leaves := by cases b <;> rfl

/-- Monotone binary tree. The names of the variables are *positions*, not labels:
identical labels at two leaves still have two different ports. -/
inductive Skeleton (α : Type) (s : ℕ) where
  | leaf (v : Atom α s)
  | fork (b : Bool) (l r : Skeleton α s)

namespace Skeleton

def size : Skeleton α s → ℕ
  | leaf _ => 1
  | fork _ l r => l.size + r.size

def Port : Skeleton α s → Type
  | leaf _ => Unit
  | fork _ l r => l.Port ⊕ r.Port

def label : (t : Skeleton α s) → t.Port → Atom α s
  | leaf v => fun _ => v
  | fork _ l r => Sum.elim l.label r.label

/-- The disjoint injections give fresh inputs at every fork. -/
def outer : (t : Skeleton α s) → (t.Port → β) → Formula β
  | leaf _ => fun i => .lit (i ()) true
  | fork b l r => fun i => .gate b (l.outer (fun j => i (.inl j))) (r.outer (fun j => i (.inr j)))

theorem leaves_outer (t : Skeleton α s) (i : t.Port → β) : (t.outer i).leaves = t.size := by
  induction t with
  | leaf => rfl
  | fork b l r hl hr => simp only [outer, Formula.leaves_gate, hl, hr, size]

def run (x : α → Bool) : Skeleton α s → Bool
  | leaf v => v.val.eval x
  | fork b l r => if b then l.run x && r.run x else l.run x || r.run x

theorem eval_outer (t : Skeleton α s) (x : α → Bool) (i : t.Port → β) (y : β → Bool)
    (h : ∀ j, y (i j) = (t.label j).val.eval x) : (t.outer i).eval y = t.run x := by
  induction t with
  | leaf => exact h ()
  | fork b l r hl hr =>
    have el := hl (fun j => i (.inl j)) (fun j => h (.inl j))
    have er := hr (fun j => i (.inr j)) (fun j => h (.inr j))
    cases b <;> simp only [outer, Formula.gate, run, Formula.eval, Bool.false_eq_true,
      ite_true, ite_false, el, er]

/-- Pay two new ports for the two evaluations of a one-hole cluster. -/
def close (t : Skeleton α s) (C : Context α) (h : C.leavesCtx ≤ s) : Skeleton α s :=
  let v : Bool → Skeleton α s := fun b => leaf ⟨C.plug (.const b), by
    rw [Context.leaves_plug_const]; exact h⟩
  fork false (v false) (fork true (v true) t)

@[simp] theorem size_close (t : Skeleton α s) (C : Context α) (h : C.leavesCtx ≤ s) :
    (t.close C h).size = 1 + (1 + t.size) := rfl

@[simp] theorem run_close (t : Skeleton α s) (C : Context α) (h : C.leavesCtx ≤ s)
    (x : α → Bool) : (t.close C h).run x = C.evalCtx x (t.run x) := by
  simp only [close, run, Bool.false_eq_true, ite_false, ite_true, Context.eval_plug, Formula.eval]
  exact (Context.monotone_context_decomp x C (t.run x)).symm

end Skeleton

private def Packed (s : ℕ) (f : Formula α) : Prop :=
  ∃ (C : Context α) (t : Skeleton α s), C.leavesCtx ≤ s ∧
    (t.size + 4) * (s + 1) + 3 * C.leavesCtx ≤ 6 * f.leaves ∧
    ∀ x, f.eval x = C.evalCtx x (t.run x)

private theorem packRoot (f : Formula α) (t : Skeleton α s)
    (cost : (t.size + 4) * (s + 1) ≤ 6 * f.leaves)
    (eq : ∀ x, f.eval x = t.run x) : Packed s f :=
  ⟨.hole, t, Nat.zero_le _, by simpa [Context.leavesCtx] using cost, eq⟩

private theorem packSide (b : Bool) (f g : Formula α) (hf : Packed s f) (hg : g.leaves ≤ s) :
    Packed s (Formula.gate b f g) := by
  obtain ⟨C, t, hc, cost, eq⟩ := hf
  by_cases h : C.leavesCtx + g.leaves ≤ s
  · refine ⟨if b then .andL C g else .orL C g, t, ?_, ?_, ?_⟩
    · cases b <;> exact h
    · rw [Formula.leaves_gate]
      cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, Context.leavesCtx] <;> omega
    · intro x
      cases b <;> simp [Formula.gate, Formula.eval, Context.evalCtx, eq]
  · apply packRoot _ (.fork b (t.close C hc) (.leaf ⟨g, hg⟩))
    · simp only [Skeleton.size, Skeleton.size_close, Formula.leaves_gate, Nat.add_mul,
        Nat.one_mul] at cost ⊢
      omega
    · intro x
      cases b <;> simp [Formula.gate, Formula.eval, Skeleton.run, eq]

private theorem packGate (b : Bool) (f g : Formula α)
    (hf : s < f.leaves → Packed s f) (hg : s < g.leaves → Packed s g)
    (h : s < (Formula.gate b f g).leaves) : Packed s (Formula.gate b f g) := by
  by_cases lf : f.leaves ≤ s
  · by_cases lg : g.leaves ≤ s
    · apply packRoot _ (.fork b (.leaf ⟨f, lf⟩) (.leaf ⟨g, lg⟩))
      · simp only [Skeleton.size]; omega
      · intro x; cases b <;> rfl
    · obtain ⟨C, t, hc, cost, eq⟩ := packSide b g f (hg (by omega)) lf
      refine ⟨C, t, hc, ?_, fun x => ?_⟩
      · rw [Formula.leaves_gate, Nat.add_comm f.leaves, ← Formula.leaves_gate b]; exact cost
      · rw [← eq]; cases b <;> simp [Formula.gate, Formula.eval, Bool.and_comm, Bool.or_comm]
  · by_cases lg : g.leaves ≤ s
    · exact packSide b f g (hf (by omega)) lg
    obtain ⟨C, t, hc, ct, et⟩ := hf (by omega)
    obtain ⟨D, u, hd, cu, eu⟩ := hg (by omega)
    apply packRoot _ (.fork b (t.close C hc) (u.close D hd))
    · simp only [Skeleton.size, Skeleton.size_close, Formula.leaves_gate, Nat.add_mul,
        Nat.one_mul] at ct cu ⊢
      omega
    · intro x; cases b <;> simp [Formula.gate, Formula.eval, Skeleton.run, et, eu]

/-- Lemma 2.1, including the wiring and the pointwise identity. The invariant
keeps an open path above a finished tree. An overflow pays for closing the path
and starting a fresh one; a branch pays for closing both child paths. -/
theorem cluster_decomposition (f : Formula α) (hs : 1 ≤ s) :
    ∃ t : Skeleton α s, (∀ x, f.eval x = t.run x) ∧
      ((f.leaves ≤ s ∧ t.size = 1) ∨ (s < f.leaves ∧ (t.size + 1) * (s + 1) ≤ 6 * f.leaves)) := by
  by_cases h : f.leaves ≤ s
  · exact ⟨.leaf ⟨f, h⟩, fun _ => rfl, .inl ⟨h, rfl⟩⟩
  have aux : ∀ g : Formula α, s < g.leaves → Packed s g := by
    intro g
    induction g with
    | const => simp [Formula.leaves]
    | lit => simp [Formula.leaves]; omega
    | and l r hl hr => exact packGate true l r hl hr
    | or l r hl hr => exact packGate false l r hl hr
  obtain ⟨C, t, hc, cost, eq⟩ := aux f (by omega)
  refine ⟨t.close C hc, fun x => by rw [Skeleton.run_close, eq], .inr ⟨by omega, ?_⟩⟩
  simp only [Skeleton.size_close, Nat.add_mul, Nat.one_mul] at cost ⊢
  omega


/-- A forest is an ordered list of genuine atoms. Its character is the sign
of their XOR, with the empty list representing the constant one. -/
abbrev Forest (α : Type) (s : ℕ) := List (Atom α s)

def forestSign (L : Forest α s) (x : α → Bool) : ℝ :=
  (L.map fun v => boolSign (v.val.eval x)).prod

@[simp] theorem forestSign_nil (x : α → Bool) : forestSign ([] : Forest α s) x = 1 := rfl

@[simp] theorem forestSign_cons (v : Atom α s) (L : Forest α s) (x : α → Bool) :
    forestSign (v :: L) x = boolSign (v.val.eval x) * forestSign L x := rfl

@[simp] theorem abs_forestSign (L : Forest α s) (x : α → Bool) : |forestSign L x| = 1 := by
  induction L with
  | nil => simp
  | cons v L ih => rw [forestSign_cons, abs_mul, abs_boolSign, ih, one_mul]

/-- Simultaneous degree and norm bounds at a fixed approximation accuracy. -/
def ApproxAt (ε C : ℝ) : Prop :=
  ∀ (ι : Type) (H : Formula ι) (out : Bool → ℝ), out = boolSign ∨ out = boolInd →
    ∃ (I : Finset (Finset ι)) (c : Finset ι → ℝ),
      (∀ T ∈ I, (T.card : ℝ) ≤ C * Real.sqrt H.leaves) ∧
      (∑ T ∈ I, |c T|) ≤ Real.exp (C * Real.sqrt H.leaves) ∧
      ∀ x, |out (H.eval x) - ∑ T ∈ I, c T * ∏ j ∈ T, boolSign (x j)| ≤ ε

/-- Wang, *Approximating polynomials for De Morgan formulas with optimal
coefficient ℓ₁-norm bounds*, ECCC TR26-127 (2026), simultaneous approximant.
Only the finite set of variables occurring in the formula matters. The common
constant dominates the degree constant and the natural logarithm of the norm base.
Both encodings of a Boolean output are included. -/
def Wang : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 1 ≤ C ∧ ApproxAt ε C

variable {X : Type} [Fintype X] [Nonempty X]

theorem expUnif_le_const {F : X → ℝ} {b : ℝ} (h : ∀ x, F x ≤ b) : expUnif F ≤ b := by
  have hc : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [expUnif, div_le_iff₀ hc, mul_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)

/-- Transfer to a labelled formula. This also applies without clustering, with
raw input coordinates as labels. -/
theorem transfer_approx {ι : Type} {ε C D η : ℝ} (ha : ApproxAt ε C)
    (H : Formula ι) (y : X → ι → Bool) (G : X → Bool)
    (hD : C * Real.sqrt H.leaves ≤ D) (hη : 0 ≤ η)
    (hcorr : ∀ T : Finset ι, (T.card : ℝ) ≤ D →
      |expUnif (fun x => (∏ j ∈ T, boolSign (y x j)) * boolSign (G x))| ≤ η) :
    |expUnif (fun x => boolInd (H.eval (y x)) * boolSign (G x))| ≤ ε + Real.exp D * η := by
  obtain ⟨I, c, hd, hn, he⟩ := ha ι H boolInd (.inr rfl)
  apply le_trans (l1_approx_correlation_bound (fun x => H.eval (y x)) G I c
    (fun T x => ∏ j ∈ T, boolSign (y x j)) ε η
    (expUnif_le_const fun x => he (y x)) (fun T h => hcorr T ((hd T h).trans hD)))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hn.trans (Real.exp_le_exp.mpr hD)) hη)

theorem forestSign_mapped {ι : Type} (v : ι → Atom α s) (T : Finset ι) (x : α → Bool) :
    forestSign (T.toList.map v) x = ∏ j ∈ T, boolSign ((v j).val.eval x) := by
  rw [forestSign, List.map_map, Finset.prod, ← Finset.coe_toList]
  simp only [Function.comp_def, Multiset.map_coe, Multiset.prod_coe]

/-- All monomials arising from all decompositions lie in a common bounded
forest family. No union over choices of the outer formula is necessary. -/
theorem transfer_cluster {ε C D η : ℝ} (ha : ApproxAt ε C) (hC : 0 ≤ C)
    (f : Formula α) (a : X → α → Bool) (G : X → Bool) (hs : 1 ≤ s)
    (hc : C ≤ D) (hL : 6 * (f.leaves : ℝ) * C ^ 2 ≤ D ^ 2 * (s + 1 : ℝ)) (hη : 0 ≤ η)
    (hcorr : ∀ L : Forest α s, (L.length : ℝ) ≤ D →
      |expUnif (fun x => forestSign L (a x) * boolSign (G x))| ≤ η) :
    |expUnif (fun x => boolInd (f.eval (a x)) * boolSign (G x))| ≤ ε + Real.exp D * η := by
  obtain ⟨t, eq, ht⟩ := cluster_decomposition f hs
  let y : X → t.Port → Bool := fun x j => (t.label j).val.eval (a x)
  have e : ∀ x, f.eval (a x) = (t.outer id).eval (y x) := fun x =>
    (eq _).trans (t.eval_outer _ id (y x) (fun _ => rfl)).symm
  simp_rw [e]
  apply transfer_approx ha _ _ _ _ hη
  · intro T hT
    have hh := hcorr (T.toList.map t.label) (by simpa using hT)
    simpa only [forestSign_mapped, y] using hh
  · rw [Skeleton.leaves_outer]
    rcases ht with h | h
    · simpa [h.2] using hc
    have hsize : (t.size : ℝ) * (s + 1 : ℝ) ≤ 6 * (f.leaves : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right (s + 1) (Nat.le_succ t.size)).trans h.2
    have hh : (C * Real.sqrt t.size) ^ 2 ≤ D ^ 2 := by
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < s + 1 by positivity)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsize (sq_nonneg C)).trans (by rwa [mul_comm (C ^ 2)])
    nlinarith [hC.trans hc]

end FormulaComposition
