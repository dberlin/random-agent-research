module

public import Counting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap
open Finset Classical

-- Keep the equality decision used by `Program` and `Fits` even when the
-- input type is finite; do not reduce pointwise equality of truth tables.
local instance tableEq {D : Type} : DecidableEq (Table D) := inferInstance

/-! ## Section 1: Core Definitions and Elementary Analytic Inequalities -/

/-- An all-gates set of size `s` on `D` (which has `Fintype.card D + 1` inputs):
    `s` distinct noninput functions that can be computed jointly in `s` gates. -/
def AllGatesSet {D : Type} (T : Finset (Table D)) (s : ℕ) : Prop :=
  T.card = s ∧ (∀ f ∈ T, ¬ Free f) ∧ Fits T s

/-- Any all-gates set of size `s` has exact joint cost `s` (cannot fit in `s - 1` gates). -/
theorem allGatesSet_exact {D : Type} {T : Finset (Table D)} {s : ℕ}
    (hT : AllGatesSet T s) {k : ℕ} (hk : Fits T k) : s ≤ k := by
  obtain ⟨l, _, hlen, hcov⟩ := hk
  have hsub : T ⊆ l.toFinset := fun f hf => by
    rcases hcov f hf with hfree | hmem
    · exact absurd hfree (hT.2.1 f hf)
    · exact hmem
  calc s = T.card := hT.1.symm
    _ ≤ l.toFinset.card := card_le_card hsub
    _ ≤ l.length := List.toFinset_card_le l
    _ ≤ k := hlen

/-- Monotonicity of a truth table on `Bool × Finset D`. -/
def MonotoneTable {D : Type} (f : Table D) : Prop :=
  ∀ b₁ b₂ : Bool, ∀ r₁ r₂ : Finset D, (b₁ → b₂) → r₁ ⊆ r₂ → f b₁ r₁ → f b₂ r₂

theorem monotone_guard (D : Type) : MonotoneTable (guard D) := by
  intro b₁ b₂ _ _ hb _ h
  exact hb h

theorem monotone_mono {D : Type} (s : Finset D) : MonotoneTable (mono s) := by
  intro _ _ _ _ _ hr h
  exact h.trans hr

theorem monotone_both {D : Type} {f g : Table D}
    (hf : MonotoneTable f) (hg : MonotoneTable g) : MonotoneTable (both f g) := by
  intro b₁ b₂ r₁ r₂ hb hr ⟨h1, h2⟩
  exact ⟨hf b₁ b₂ r₁ r₂ hb hr h1, hg b₁ b₂ r₁ r₂ hb hr h2⟩

theorem monotone_either {D : Type} {f g : Table D}
    (hf : MonotoneTable f) (hg : MonotoneTable g) : MonotoneTable (either f g) := by
  intro b₁ b₂ r₁ r₂ hb hr h
  exact h.elim (fun h1 => Or.inl (hf b₁ b₂ r₁ r₂ hb hr h1))
    (fun h2 => Or.inr (hg b₁ b₂ r₁ r₂ hb hr h2))

theorem monotone_free {D : Type} {f : Table D} (hf : Free f) : MonotoneTable f := by
  rcases hf with rfl | ⟨i, rfl⟩
  · exact monotone_guard D
  · exact monotone_mono {i}

/-- A monotone straight-line program (using only AND and OR gates). -/
inductive MonoStep {D : Type} (W : Finset (Table D)) : Table D → Prop where
  | conj {f g} : Has W f → Has W g → MonoStep W (both f g)
  | disj {f g} : Has W f → Has W g → MonoStep W (either f g)

inductive MonoProgram {D : Type} : List (Table D) → Prop where
  | nil : MonoProgram []
  | cons {l f} : MonoProgram l → MonoStep l.toFinset f → MonoProgram (f :: l)

theorem MonoStep.toStep {D : Type} {W : Finset (Table D)} {f : Table D}
    (h : MonoStep W f) : Step W f := by
  cases h with
  | conj a b => exact .conj a b
  | disj a b => exact .disj a b

theorem MonoProgram.toProgram {D : Type} {l : List (Table D)}
    (h : MonoProgram l) : Program l := by
  induction h with
  | nil => exact .nil
  | cons _ hs ih => exact .cons ih hs.toStep

theorem MonoProgram.monotone {D : Type} {l : List (Table D)}
    (h : MonoProgram l) : ∀ f ∈ l, MonotoneTable f := by
  induction h with
  | nil => intro f hf; simp at hf
  | @cons l f _ hs ih =>
    have hhas : ∀ g, Has l.toFinset g → MonotoneTable g := by
      intro g hg
      rcases hg with hf' | hm
      · exact monotone_free hf'
      · exact ih g (List.mem_toFinset.mp hm)
    have hf : MonotoneTable f := by
      cases hs with
      | conj a b => exact monotone_both (hhas _ a) (hhas _ b)
      | disj a b => exact monotone_either (hhas _ a) (hhas _ b)
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hm
    · exact hf
    · exact ih g hm

/-! ### Elementary Stirling and exponential/log bounds -/

/-- Elementary lower bound on `log (n!)`: `n * log n - n ≤ log (n!)` for `n ≥ 1`. -/
theorem log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < k + 1 := by positivity
    have hfact_pos : (0 : ℝ) < k.factorial := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hstep : (k : ℝ) * Real.log ((k + 1 : ℝ) / k) ≤ 1 := by
      have h1 : Real.log ((k + 1 : ℝ) / k) ≤ (k + 1 : ℝ) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      calc (k : ℝ) * Real.log ((k + 1 : ℝ) / k)
          ≤ (k : ℝ) * ((k + 1 : ℝ) / k - 1) :=
            mul_le_mul_of_nonneg_left h1 hk_pos.le
        _ = 1 := by field_simp; ring
    have hlog_div : Real.log ((k + 1 : ℝ) / k) = Real.log (k + 1 : ℝ) - Real.log k :=
      Real.log_div hk1_pos.ne' hk_pos.ne'
    rw [hlog_div] at hstep
    push_cast
    nlinarith

/-- Elementary upper bound on `log (n!)`: `log (n!) ≤ n * log n - n + log n + 1` for `n ≥ 1`. -/
theorem log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n - n + Real.log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < k + 1 := by positivity
    have hfact_pos : (0 : ℝ) < k.factorial := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hstep : 1 ≤ ((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / k) := by
      have h1 : Real.log ((k : ℝ) / (k + 1)) ≤ (k : ℝ) / (k + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log (((k : ℝ) + 1) / k) = -Real.log ((k : ℝ) / (k + 1)) := by
        rw [← Real.log_inv, inv_div]
      have h3 : 1 / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / k) := by
        rw [h2]
        have : -((k : ℝ) / (k + 1) - 1) = 1 / ((k : ℝ) + 1) := by field_simp; ring
        linarith
      calc 1 = ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by field_simp
        _ ≤ ((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / k) :=
            mul_le_mul_of_nonneg_left h3 hk1_pos.le
    have hlog_div : Real.log (((k : ℝ) + 1) / k) = Real.log ((k : ℝ) + 1) - Real.log k :=
      Real.log_div hk1_pos.ne' hk_pos.ne'
    rw [hlog_div] at hstep
    push_cast
    nlinarith

/-- Partial sum of `x^q / q!` is bounded by `exp x` for `x ≥ 0`. -/
theorem sum_pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ q ∈ range n, x ^ q / (q.factorial : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

/-- `∑_{q=0}^n x^q / (q!)^2 ≤ exp (2 * √x)` for `x ≥ 0`. -/
theorem sum_pow_div_factorial_sq_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ q ∈ range n, x ^ q / ((q.factorial : ℝ) ^ 2) ≤ Real.exp (2 * Real.sqrt x) := by
  let y := Real.sqrt x
  have hy : 0 ≤ y := Real.sqrt_nonneg x
  have hy2 : y ^ 2 = x := Real.sq_sqrt hx
  have hterm : ∀ q, x ^ q / ((q.factorial : ℝ) ^ 2) = (y ^ q / (q.factorial : ℝ)) ^ 2 := by
    intro q
    rw [div_pow, ← pow_mul, mul_comm q 2, pow_mul, hy2]
  have hsq : ∑ q ∈ range n, (y ^ q / (q.factorial : ℝ)) ^ 2 ≤
      (∑ q ∈ range n, y ^ q / (q.factorial : ℝ)) ^ 2 := by
    rw [sq, sum_mul_sum]
    have hdiag : ∀ q ∈ range n,
        (y ^ q / (q.factorial : ℝ)) ^ 2 ≤
          ∑ r ∈ range n, (y ^ q / (q.factorial : ℝ)) * (y ^ r / (r.factorial : ℝ)) := by
      intro q hq
      rw [sq]
      exact single_le_sum
        (f := fun r => (y ^ q / (q.factorial : ℝ)) * (y ^ r / (r.factorial : ℝ)))
        (fun r _ => by positivity) hq
    exact sum_le_sum hdiag
  calc ∑ q ∈ range n, x ^ q / ((q.factorial : ℝ) ^ 2)
      = ∑ q ∈ range n, (y ^ q / (q.factorial : ℝ)) ^ 2 := sum_congr rfl (fun q _ => hterm q)
    _ ≤ (∑ q ∈ range n, y ^ q / (q.factorial : ℝ)) ^ 2 := hsq
    _ ≤ (Real.exp y) ^ 2 := by
        gcongr
        exact sum_pow_div_factorial_le_exp hy n
    _ = Real.exp (2 * y) := by rw [sq, ← Real.exp_add, two_mul]

/-- `log (choose(t + u, u)) ≤ u * log (e * (t + u) / u)` for `u ≥ 1`. -/
theorem choose_le_pow_div_factorial (n k : ℕ) :
    (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  have h := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at h
  exact_mod_cast h

theorem log_choose_le {t u : ℕ} (hu : 1 ≤ u) :
    Real.log (Nat.choose (t + u) u : ℝ) ≤
      (u : ℝ) * (1 + Real.log (((t : ℝ) + u) / u)) := by
  have hu_pos : (0 : ℝ) < u := by positivity
  have htu_pos : (0 : ℝ) < (t : ℝ) + u := by positivity
  have hch_pos : (0 : ℝ) < Nat.choose (t + u) u := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left u t)
  have h1 : (Nat.choose (t + u) u : ℝ) ≤ ((t + u : ℕ) : ℝ) ^ u / (u.factorial : ℝ) :=
    choose_le_pow_div_factorial (t + u) u
  have h2 : Real.log (Nat.choose (t + u) u : ℝ) ≤
      (u : ℝ) * Real.log ((t : ℝ) + u) - Real.log (u.factorial : ℝ) := by
    calc Real.log (Nat.choose (t + u) u : ℝ)
        ≤ Real.log (((t + u : ℕ) : ℝ) ^ u / (u.factorial : ℝ)) :=
          Real.log_le_log hch_pos h1
      _ = (u : ℝ) * Real.log ((t : ℝ) + u) - Real.log (u.factorial : ℝ) := by
          rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Nat.cast_add]
  have h3 := log_factorial_ge u hu
  have h4 : Real.log (((t : ℝ) + u) / u) = Real.log ((t : ℝ) + u) - Real.log u :=
    Real.log_div htu_pos.ne' hu_pos.ne'
  nlinarith

/-! ## Section 2: Tight Single-Function Counting Upper Bound -/

private theorem both_self {U : Type} (g : Table U) : both g g = g := by
  funext b r; simp [both]

private theorem either_self {U : Type} (g : Table U) : either g g = g := by
  funext b r; simp [either]

private theorem free_iff_exists_option {U : Type} (f : Table U) :
    Free f ↔ ∃ a : Option U, f = (match a with | none => guard U | some i => mono {i}) := by
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩
  · rintro ⟨none | i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩

private def inputTable {U : Type} : Option U → Table U
  | none => guard U
  | some i => mono {i}

private theorem has_of_subset {U : Type} {W₁ W₂ : Finset (Table U)} {f : Table U}
    (hsub : W₁ ⊆ W₂) (hf : Has W₁ f) : Has W₂ f :=
  hf.elim Or.inl (fun hm => Or.inr (hsub hm))

private theorem step_of_subset {U : Type} {W₁ W₂ : Finset (Table U)} {f : Table U}
    (hsub : W₁ ⊆ W₂) (hs : Step W₁ f) : Step W₂ f := by
  cases hs with
  | conj a b => exact .conj (has_of_subset hsub a) (has_of_subset hsub b)
  | disj a b => exact .disj (has_of_subset hsub a) (has_of_subset hsub b)
  | inv a => exact .inv (has_of_subset hsub a)

/-- Drop redundant (already-present or free) gates from a program without changing `Has`. -/
private theorem prune_program {U : Type} {l : List (Table U)} (h : Program l) :
    ∃ l' : List (Table U), Program l' ∧ l'.Nodup ∧ (∀ g ∈ l', ¬ Free g) ∧
      l'.length ≤ l.length ∧ (∀ g, Has l.toFinset g → Has l'.toFinset g) := by
  induction h with
  | nil => exact ⟨[], .nil, List.nodup_nil, by simp, le_rfl, fun _ hg => hg⟩
  | @cons l f _ hs ih =>
    obtain ⟨l', hp', hnd', hnf', hlen', hcov'⟩ := ih
    by_cases hhas : Has l'.toFinset f
    · refine ⟨l', hp', hnd', hnf', hlen'.trans (Nat.le_succ _), fun g hg => ?_⟩
      rcases hg with hfr | hmem
      · exact Or.inl hfr
      · rw [List.toFinset_cons, mem_insert] at hmem
        rcases hmem with rfl | hmem'
        · exact hhas
        · exact hcov' g (Or.inr hmem')
    · have hnotfree : ¬ Free f := fun hfr => hhas (Or.inl hfr)
      have hnotmem : f ∉ l' := fun hm => hhas (Or.inr (List.mem_toFinset.mpr hm))
      have hs' : Step l'.toFinset f := by
        cases hs with
        | conj a b => exact .conj (hcov' _ a) (hcov' _ b)
        | disj a b => exact .disj (hcov' _ a) (hcov' _ b)
        | inv a => exact .inv (hcov' _ a)
      refine ⟨f :: l', .cons hp' hs', List.nodup_cons.mpr ⟨hnotmem, hnd'⟩, ?_,
        Nat.succ_le_succ hlen', fun g hg => ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hm
        · exact hnotfree
        · exact hnf' g hm
      · rcases hg with hfr | hmem
        · exact Or.inl hfr
        · rw [List.toFinset_cons, mem_insert] at hmem
          rcases hmem with rfl | hmem'
          · exact Or.inr (List.mem_toFinset.mpr (List.mem_cons_self ..))
          · exact has_of_subset (by simp) (hcov' g (Or.inr hmem'))

/-- A gate definition in a topologically ordered acyclic circuit on `Fin j`. -/
private inductive GateOp (U : Type) (i : ℕ) where
  | bin (isOr : Bool) (p q : Option U ⊕ Fin i) (hne : p ≠ q)
  | un (p : Option U ⊕ Fin i)

private def GateOp.isBin {U : Type} {i : ℕ} : GateOp U i → Bool
  | .bin _ _ _ _ => true
  | .un _ => false

private def pinVal {U : Type} {j : ℕ} (val : Fin j → Table U) : Option U ⊕ Fin j → Table U
  | .inl a => inputTable a
  | .inr i => val i

private def castPin {U : Type} {i j : ℕ} (hij : i ≤ j) : Option U ⊕ Fin i → Option U ⊕ Fin j
  | .inl a => .inl a
  | .inr k => .inr ⟨k.val, lt_of_lt_of_le k.isLt hij⟩

private def evalGateOp {U : Type} {j : ℕ} (val : Fin j → Table U) {i : ℕ} (hij : i ≤ j) :
    GateOp U i → Table U
  | .bin false p q _ => both (pinVal val (castPin hij p)) (pinVal val (castPin hij q))
  | .bin true p q _ => either (pinVal val (castPin hij p)) (pinVal val (castPin hij q))
  | .un p => neg (pinVal val (castPin hij p))

/-- Direct dependency edge `k → i` (meaning gate `i` uses gate `k`, so `k < i`). -/
private def Uses {U : Type} {j : ℕ} (gate : (i : Fin j) → GateOp U i.val) (i k : Fin j) : Prop :=
  match gate i with
  | .bin _ p q _ => castPin (le_of_lt i.isLt) p = .inr k ∨ castPin (le_of_lt i.isLt) q = .inr k
  | .un p => castPin (le_of_lt i.isLt) p = .inr k

private theorem uses_lt {U : Type} {j : ℕ} {gate : (i : Fin j) → GateOp U i.val}
    {i k : Fin j} (h : Uses gate i k) : k.val < i.val := by
  unfold Uses at h
  cases hg : gate i with
  | bin isOr p q hne =>
    rw [hg] at h
    rcases h with hp | hq
    · cases p with
      | inl _ => simp [castPin] at hp
      | inr m => simp [castPin] at hp; subst hp; exact m.isLt
    · cases q with
      | inl _ => simp [castPin] at hq
      | inr m => simp [castPin] at hq; subst hq; exact m.isLt
  | un p =>
    rw [hg] at h
    cases p with
    | inl _ => simp [castPin] at h
    | inr m => simp [castPin] at h; subst h; exact m.isLt

/-- Reachability backwards from a root gate in a DAG. -/
private inductive Reach {U : Type} {j : ℕ} (gate : (i : Fin j) → GateOp U i.val) :
    Fin j → Fin j → Prop where
  | refl (i : Fin j) : Reach gate i i
  | step {i k m : Fin j} : Uses gate i k → Reach gate k m → Reach gate i m

private structure MinDAG (U : Type) (j : ℕ) where
  gate : (i : Fin j) → GateOp U i.val
  root : Fin j
  val : Fin j → Table U
  val_eq : ∀ i, val i = evalGateOp val (le_of_lt i.isLt) (gate i)
  val_inj : Function.Injective val
  val_nonfree : ∀ i, ¬ Free (val i)
  reachable : ∀ i, Reach gate root i

private theorem pinVal_inj {U : Type} {j : ℕ} (dag : MinDAG U j) :
    Function.Injective (pinVal dag.val) := by
  intro x y hxy
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      congr 1
      cases a <;> cases b <;> simp [pinVal, inputTable] at hxy ⊢
      · have h1 := congrFun (congrFun hxy true) ∅
        simp [guard, mono] at h1
      · have h1 := congrFun (congrFun hxy true) ∅
        simp [guard, mono] at h1
      · rename_i i k
        have h1 := congrFun (congrFun hxy true) {i}
        simp [mono] at h1
        exact h1.symm
    | inr k =>
      exfalso
      apply dag.val_nonfree k
      simp only [pinVal] at hxy
      rw [← hxy]
      exact (free_iff_exists_option _).mpr ⟨a, rfl⟩
  | inr i =>
    cases y with
    | inl b =>
      exfalso
      apply dag.val_nonfree i
      simp only [pinVal] at hxy
      rw [hxy]
      exact (free_iff_exists_option _).mpr ⟨b, rfl⟩
    | inr k =>
      exact congrArg Sum.inr (dag.val_inj hxy)

/-- Restrict a DAG to a downward-closed subset `R` of nodes to obtain a `Program` of length `R.card`. -/
private theorem program_of_closed {U : Type} {j : ℕ}
    (gate : (i : Fin j) → GateOp U i.val) (val : Fin j → Table U)
    (hval : ∀ i, val i = evalGateOp val (le_of_lt i.isLt) (gate i))
    (R : Finset (Fin j)) (hclosed : ∀ i ∈ R, ∀ k, Uses gate i k → k ∈ R) :
    ∃ l : List (Table U), Program l ∧ l.length ≤ R.card ∧ ∀ i ∈ R, val i ∈ l.toFinset := by
  -- Build by strong induction on `n ≤ j` for `R ∩ {i | i.val < n}`
  suffices ∀ n ≤ j, ∃ l : List (Table U), Program l ∧
      l.length ≤ (R.filter fun i : Fin j => i.val < n).card ∧
      ∀ i ∈ R, i.val < n → val i ∈ l.toFinset by
    obtain ⟨l, hp, hlen, hcov⟩ := this j le_rfl
    refine ⟨l, hp, hlen.trans (card_filter_le _ _), fun i hi => hcov i hi i.isLt⟩
  intro n hn
  induction n with
  | zero => exact ⟨[], .nil, by simp, fun i _ h => by omega⟩
  | succ m ih =>
    obtain ⟨l, hp, hlen, hcov⟩ := ih (Nat.le_of_succ_le hn)
    let im : Fin j := ⟨m, hn⟩
    by_cases him : im ∈ R
    · have hpin : ∀ p : Option U ⊕ Fin m,
          (∀ k : Fin j, castPin (le_of_lt im.isLt) p = .inr k → k ∈ R) →
          Has l.toFinset (pinVal val (castPin (le_of_lt im.isLt) p)) := by
        intro p hpR
        cases p with
        | inl a => exact Or.inl ((free_iff_exists_option _).mpr ⟨a, rfl⟩)
        | inr k =>
          let kj : Fin j := ⟨k.val, lt_trans k.isLt hn⟩
          exact Or.inr (hcov kj (hpR kj rfl) k.isLt)
      have hstep : Step l.toFinset (val im) := by
        rw [hval im]
        cases hg : gate im with
        | bin isOr p q hne =>
          have hp := hpin p fun k hk => hclosed im him k (by unfold Uses; rw [hg]; exact Or.inl hk)
          have hq := hpin q fun k hk => hclosed im him k (by unfold Uses; rw [hg]; exact Or.inr hk)
          cases isOr
          · exact .conj hp hq
          · exact .disj hp hq
        | un p =>
          have hp := hpin p fun k hk => hclosed im him k (by unfold Uses; rw [hg]; exact hk)
          exact .inv hp
      have hcard : (R.filter fun i : Fin j => i.val < m + 1).card =
          (R.filter fun i : Fin j => i.val < m).card + 1 := by
        have heq : (R.filter fun i : Fin j => i.val < m + 1) =
            insert im (R.filter fun i : Fin j => i.val < m) := by
          ext i
          simp only [mem_filter, mem_insert, Fin.ext_iff, im]
          constructor
          · rintro ⟨hi, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inr ⟨hi, hlt'⟩
            · exact Or.inl heq
          · rintro (heq | ⟨hi, hlt⟩)
            · exact ⟨(Fin.ext heq : i = im) ▸ him, by omega⟩
            · exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
        rw [heq, card_insert_of_notMem]
        simp [im]
      refine ⟨val im :: l, .cons hp hstep, by rw [List.length_cons, hcard]; omega, ?_⟩
      intro i hi hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hcov i hi hlt')))
      · have : i = im := Fin.ext heq
        subst this
        exact List.mem_toFinset.mpr (List.mem_cons_self ..)
    · have hcard : (R.filter fun i : Fin j => i.val < m + 1) =
          (R.filter fun i : Fin j => i.val < m) := by
        ext i
        simp only [mem_filter]
        constructor
        · rintro ⟨hi, hlt⟩
          refine ⟨hi, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact hlt'
          · exact absurd (show im ∈ R from (Fin.ext heq : i = im) ▸ hi) him
        · rintro ⟨hi, hlt⟩; exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
      refine ⟨l, hp, by rw [hcard]; exact hlen, ?_⟩
      intro i hi hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact hcov i hi hlt'
      · exact absurd (show im ∈ R from (Fin.ext heq : i = im) ▸ hi) him

/-- Extract a `MinDAG U j` from a function `f` whose minimum circuit cost is `j ≥ 1`. -/
private theorem exists_minDAG {U : Type} {f : Table U} {j : ℕ} (hj : 1 ≤ j)
    (hfits : Fits {f} j) (hmin : ∀ k < j, ¬ Fits {f} k) :
    ∃ dag : MinDAG U j, dag.val dag.root = f := by
  obtain ⟨l₀, hp₀, hlen₀, hcov₀⟩ := hfits
  obtain ⟨l, hp, hnd, hnf, hlen', hcov'⟩ := prune_program hp₀
  have hlen_le : l.length ≤ j := hlen'.trans hlen₀
  have hhasf : Has l.toFinset f := hcov' f (hcov₀ f (mem_singleton_self f))
  have hlen_eq : l.length = j := by
    by_contra hne
    have hlt : l.length < j := lt_of_le_of_ne hlen_le hne
    exact hmin l.length hlt ⟨l, hp, le_rfl, fun g hg => by rw [mem_singleton.mp hg]; exact hhasf⟩
  have hf_nonfree : ¬ Free f := by
    intro hfr
    exact hmin 0 (by omega) ⟨[], .nil, le_rfl, fun g hg => by rw [mem_singleton.mp hg]; exact Or.inl hfr⟩
  have hf_mem : f ∈ l := List.mem_toFinset.mp (hhasf.resolve_left hf_nonfree)
  -- Reverse `l` so that index `0` is computed first, index `j - 1` last.
  let lr := l.reverse
  have hlr_len : lr.length = j := by simp [lr, hlen_eq]
  have hlr_nd : lr.Nodup := List.nodup_reverse.mpr hnd
  let val : Fin j → Table U := fun i => lr[i.val]'(by omega)
  have hval_inj : Function.Injective val := by
    intro i k hik
    exact Fin.ext ((List.Nodup.getElem_inj_iff hlr_nd).mp hik)
  have hval_nf : ∀ i, ¬ Free (val i) := by
    intro i
    exact hnf (val i) (List.mem_reverse.mp (List.getElem_mem _))
  -- Helper: in a `Program l`, the `k`-th element from the end is a `Step` of earlier elements.
  have hprog_step : ∀ (m : List (Table U)), Program m →
      ∀ (t : ℕ) (ht : t < m.length),
        Step ((univ : Finset (Fin t)).image fun k =>
          m.reverse[k.val]'(by simp; omega)) (m.reverse[t]'(by simp; omega)) := by
    intro m hm
    induction hm with
    | nil => intro t ht; simp at ht
    | @cons l' g _ hs ih =>
      intro t ht
      rw [List.length_cons] at ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · have hrev : ∀ (r : ℕ) (hr : r < l'.length),
            (g :: l').reverse[r]'(by simp; omega) = l'.reverse[r]'(by simp; omega) := by
          intro r hr
          simp only [List.reverse_cons]
          rw [List.getElem_append_left (by simp; omega)]
        rw [hrev t hlt]
        have himg : ((univ : Finset (Fin t)).image fun k =>
            (g :: l').reverse[k.val]'(by simp; omega)) =
            ((univ : Finset (Fin t)).image fun k =>
            l'.reverse[k.val]'(by simp; omega)) := by
          ext x
          simp only [mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k, (hrev k.val (lt_trans k.isLt hlt)).symm⟩
          · rintro ⟨k, rfl⟩; exact ⟨k, hrev k.val (lt_trans k.isLt hlt)⟩
        rw [himg]
        exact ih t hlt
      · have hlast : (g :: l').reverse[l'.length]'(by simp) = g := by
          simp only [List.reverse_cons]
          rw [List.getElem_append_right (by simp)]
          simp
        rw [hlast]
        have himg : ((univ : Finset (Fin l'.length)).image fun k =>
            (g :: l').reverse[k.val]'(by simp)) = l'.toFinset := by
          ext x
          simp only [mem_image, mem_univ, true_and, List.mem_toFinset]
          constructor
          · rintro ⟨k, rfl⟩
            have h1 : (g :: l').reverse[k.val]'(by simp) = l'.reverse[k.val]'(by simp) := by
              simp only [List.reverse_cons]
              rw [List.getElem_append_left (by simp)]
            rw [h1]
            exact List.mem_reverse.mp (List.getElem_mem _)
          · intro hx
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mpr hx)
            refine ⟨⟨k, by simpa using hk⟩, ?_⟩
            simp only [List.reverse_cons]
            rw [List.getElem_append_left hk]
        rw [himg]
        exact hs
  have hstep_at : ∀ i : Fin j,
      Step ((univ : Finset (Fin i.val)).image fun k =>
        val ⟨k.val, lt_trans k.isLt i.isLt⟩) (val i) := by
    intro i
    exact hprog_step l hp i.val (by omega)
  have hpin_ex : ∀ (i : Fin j) (g : Table U),
      Has ((univ : Finset (Fin i.val)).image fun k =>
        val ⟨k.val, lt_trans k.isLt i.isLt⟩) g →
      ∃ p : Option U ⊕ Fin i.val, pinVal val (castPin (le_of_lt i.isLt) p) = g := by
    intro i g hg
    rcases hg with hfr | hmem
    · obtain ⟨a, rfl⟩ := (free_iff_exists_option g).mp hfr
      exact ⟨.inl a, rfl⟩
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hmem
      exact ⟨.inr k, rfl⟩
  have hgate_ex : ∀ i : Fin j,
      ∃ op : GateOp U i.val, val i = evalGateOp val (le_of_lt i.isLt) op := by
    intro i
    have hnotprev : ∀ p : Option U ⊕ Fin i.val, pinVal val (castPin (le_of_lt i.isLt) p) ≠ val i := by
      intro p hp
      cases p with
      | inl a =>
        exact hval_nf i (hp ▸ (free_iff_exists_option _).mpr ⟨a, rfl⟩)
      | inr k =>
        have hik := hval_inj hp
        have hlt : k.val < i.val := k.isLt
        have : k.val = i.val := congrArg Fin.val hik
        omega
    have hst := hstep_at i
    generalize hvi : val i = vi at hst
    cases hst with
    | @conj g₁ g₂ h₁ h₂ =>
      obtain ⟨p, hp⟩ := hpin_ex i g₁ h₁
      obtain ⟨q, hq⟩ := hpin_ex i g₂ h₂
      have hne : p ≠ q := by
        intro heq; subst heq
        have h12 : g₁ = g₂ := hp.symm.trans hq
        subst h12
        rw [both_self] at hvi
        exact hnotprev p (hp.trans hvi.symm)
      exact ⟨.bin false p q hne, by simp [evalGateOp, hp, hq]⟩
    | @disj g₁ g₂ h₁ h₂ =>
      obtain ⟨p, hp⟩ := hpin_ex i g₁ h₁
      obtain ⟨q, hq⟩ := hpin_ex i g₂ h₂
      have hne : p ≠ q := by
        intro heq; subst heq
        have h12 : g₁ = g₂ := hp.symm.trans hq
        subst h12
        rw [either_self] at hvi
        exact hnotprev p (hp.trans hvi.symm)
      exact ⟨.bin true p q hne, by simp [evalGateOp, hp, hq]⟩
    | @inv g₁ h₁ =>
      obtain ⟨p, hp⟩ := hpin_ex i g₁ h₁
      exact ⟨.un p, by simp [evalGateOp, hp]⟩
  choose gate hgate using hgate_ex
  obtain ⟨ridx, hridx, hvalr⟩ := List.getElem_of_mem (List.mem_reverse.mpr hf_mem)
  let root : Fin j := ⟨ridx, by rw [List.length_reverse] at hridx; omega⟩
  have hroot_val : val root = f := hvalr
  have hreach : ∀ i : Fin j, Reach gate root i := by
    let R : Finset (Fin j) := univ.filter fun i => Reach gate root i
    have hclosed : ∀ i ∈ R, ∀ k, Uses gate i k → k ∈ R := by
      intro i hi k hik
      rw [mem_filter] at hi ⊢
      refine ⟨mem_univ _, ?_⟩
      -- Transitivity of `Reach`
      have htrans : ∀ a b, Reach gate a b → Reach gate b k → Reach gate a k := by
        intro a b hab hbk
        induction hab with
        | refl _ => exact hbk
        | step h1 _ ih => exact .step h1 (ih hbk)
      exact htrans root i hi.2 (.step hik (.refl k))
    have hrootR : root ∈ R := mem_filter.mpr ⟨mem_univ _, .refl root⟩
    have hRcard : R.card = j := by
      by_contra hne
      have hlt : R.card < j := lt_of_le_of_ne ((card_le_univ R).trans (by simp)) hne
      obtain ⟨lR, hpR, hlenR, hcovR⟩ := program_of_closed gate val hgate R hclosed
      exact hmin R.card hlt ⟨lR, hpR, hlenR, fun g hg => by
        rw [mem_singleton.mp hg, ← hroot_val]
        exact Or.inr (hcovR root hrootR)⟩
    intro i
    have hRuniv : R = univ := eq_univ_of_card R (by simpa using hRcard)
    exact (mem_filter.mp (hRuniv ▸ mem_univ i)).2
  exact ⟨⟨gate, root, val, hgate, hval_inj, hval_nf, hreach⟩, hroot_val⟩

/-! ### Plane full binary trees, stars-and-bars, and DFS codes -/

private inductive BinTree where
  | leaf
  | node (l r : BinTree)
  deriving DecidableEq

private def BinTree.numInternal : BinTree → ℕ
  | .leaf => 0
  | .node l r => 1 + l.numInternal + r.numInternal

private def BinTree.numLeaves : BinTree → ℕ
  | .leaf => 1
  | .node l r => l.numLeaves + r.numLeaves

private theorem BinTree.numLeaves_eq (t : BinTree) : t.numLeaves = t.numInternal + 1 := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr => simp [numLeaves, numInternal, ihl, ihr]; omega

/-- Preorder bitstring encoding of a `BinTree`: `true` for internal node, `false` for leaf. -/
private def BinTree.preorder : BinTree → List Bool
  | .leaf => [false]
  | .node l r => true :: (l.preorder ++ r.preorder)

private theorem BinTree.preorder_length (t : BinTree) : t.preorder.length = 2 * t.numInternal + 1 := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr => simp [preorder, numInternal, ihl, ihr]; omega

/-- Preorder is prefix-free (hence injective). -/
private theorem BinTree.preorder_prefix_inj :
    ∀ (t₁ t₂ : BinTree) (s₁ s₂ : List Bool),
      t₁.preorder ++ s₁ = t₂.preorder ++ s₂ → t₁ = t₂ ∧ s₁ = s₂ := by
  intro t₁
  induction t₁ with
  | leaf =>
    intro t₂ s₁ s₂ h
    cases t₂ with
    | leaf => simp [preorder] at h; exact ⟨rfl, h⟩
    | node _ _ => simp [preorder] at h
  | node l₁ r₁ ihl ihr =>
    intro t₂ s₁ s₂ h
    cases t₂ with
    | leaf => simp [preorder] at h
    | node l₂ r₂ =>
      simp only [preorder, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h1⟩ := ihl l₂ (r₁.preorder ++ s₁) (r₂.preorder ++ s₂) h
      obtain ⟨rfl, h2⟩ := ihr r₂ s₁ s₂ h1
      exact ⟨rfl, h2⟩

private theorem BinTree.preorder_inj : Function.Injective BinTree.preorder := by
  intro t₁ t₂ h
  have := BinTree.preorder_prefix_inj t₁ t₂ [] [] (by simpa using h)
  exact this.1

private theorem BinTree.preorder_getLast (t : BinTree) :
    t.preorder.getLast (by intro h; have := t.preorder_length; rw [h] at this; simp at this) = false := by
  induction t with
  | leaf => rfl
  | node l r _ ihr =>
    simp only [preorder]
    have hne : (l.preorder ++ r.preorder) ≠ [] := by
      intro h; have := l.preorder_length; simp [List.append_eq_nil_iff] at h; rw [h.1] at this; simp at this
    rw [List.getLast_cons hne]
    have hrne : r.preorder ≠ [] := by
      intro h; have := r.preorder_length; rw [h] at this; simp at this
    rw [List.getLast_append_of_ne_nil _ hrne]
    exact ihr

/-- At most `4^b` plane full binary trees have `b` internal nodes. -/
private theorem card_binTree_le (b : ℕ) :
    ∃ (S : Finset BinTree), (∀ t, t.numInternal = b ↔ t ∈ S) ∧ S.card ≤ 4 ^ b := by
  let enc : {t : BinTree // t.numInternal = b} → (Fin (2 * b) → Bool) := fun ⟨t, ht⟩ i =>
    t.preorder[i.val]'(by rw [t.preorder_length, ht]; omega)
  have henc_inj : Function.Injective enc := by
    rintro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ h
    apply Subtype.ext
    apply BinTree.preorder_inj
    apply List.ext_getElem
    · rw [t₁.preorder_length, t₂.preorder_length, h₁, h₂]
    · intro i hi₁ hi₂
      rw [t₁.preorder_length, h₁] at hi₁
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi₁ with hlt | rfl
      · exact congrFun h ⟨i, hlt⟩
      · have hl1 := t₁.preorder_getLast
        have hl2 := t₂.preorder_getLast
        rw [List.getLast_eq_getElem] at hl1 hl2
        have e1 : t₁.preorder.length - 1 = 2 * b := by rw [t₁.preorder_length, h₁]; omega
        have e2 : t₂.preorder.length - 1 = 2 * b := by rw [t₂.preorder_length, h₂]; omega
        simp only [e1] at hl1
        simp only [e2] at hl2
        exact hl1.trans hl2.symm
  -- Build the finite set via `Set.Finite` from the injection into `Fin (2 * b) → Bool`.
  have hfin : Set.Finite {t : BinTree | t.numInternal = b} :=
    Set.Finite.of_finite_image (f := fun t => if h : t.numInternal = b then some (enc ⟨t, h⟩) else none)
      (Set.toFinite _) (by
        intro t₁ ht₁ t₂ ht₂ h
        simp only [Set.mem_ofPred_eq] at ht₁ ht₂
        simp only [dite_eq_left ht₁, dite_eq_left ht₂, Option.some.injEq] at h
        have := henc_inj (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) h
        exact Subtype.mk.inj this)
  refine ⟨hfin.toFinset, fun t => by simp, ?_⟩
  have hcard_le : hfin.toFinset.card ≤ Fintype.card (Fin (2 * b) → Bool) := by
    let f : hfin.toFinset → (Fin (2 * b) → Bool) := fun ⟨t, ht⟩ => enc ⟨t, (hfin.mem_toFinset).mp ht⟩
    have hf : Function.Injective f := by
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ h
      have := henc_inj (a₁ := ⟨t₁, (hfin.mem_toFinset).mp ht₁⟩)
        (a₂ := ⟨t₂, (hfin.mem_toFinset).mp ht₂⟩) h
      exact Subtype.ext (Subtype.mk.inj this)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  calc hfin.toFinset.card ≤ Fintype.card (Fin (2 * b) → Bool) := hcard_le
    _ = 2 ^ (2 * b) := by simp
    _ = 4 ^ b := by rw [pow_mul]; norm_num

/-- Stars-and-bars: `{f : Fin (n + 1) → ℕ | ∑ i, f i = q}` has cardinality `≤ choose (n + q) q`. -/
private theorem card_stars_and_bars (n q : ℕ) :
    (univ.filter fun f : Fin (n + 1) → Fin (q + 1) => ∑ i, (f i).val = q).card ≤
      Nat.choose (n + q) q := by
  let F := univ.filter fun f : Fin (n + 1) → Fin (q + 1) => ∑ i, (f i).val = q
  let emb (f : Fin (n + 1) → Fin (q + 1)) (hf : ∑ i, (f i).val = q) (k : Fin n) : Fin (n + q) :=
    ⟨k.val + ∑ i : Fin (n + 1) with i.val ≤ k.val, (f i).val, by
      have hle : ∑ i : Fin (n + 1) with i.val ≤ k.val, (f i).val ≤ ∑ i : Fin (n + 1), (f i).val :=
        sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega⟩
  have hemb_strict : ∀ f hf, StrictMono (emb f hf) := by
    intro f hf a b hab
    change a.val + ∑ i : Fin (n + 1) with i.val ≤ a.val, (f i).val <
      b.val + ∑ i : Fin (n + 1) with i.val ≤ b.val, (f i).val
    have hsub : (univ.filter fun i : Fin (n + 1) => i.val ≤ a.val) ⊆
        (univ.filter fun i : Fin (n + 1) => i.val ≤ b.val) := by
      intro i hi; rw [mem_filter] at hi ⊢; exact ⟨mem_univ _, le_trans hi.2 (le_of_lt hab)⟩
    have hle := sum_le_sum_of_subset (f := fun i => (f i).val) hsub
    have : a.val < b.val := hab
    omega
  let toSet (x : F) : Finset (Fin (n + q)) :=
    univ.image (emb x.val (mem_filter.mp x.property).2)
  have hcard_set : ∀ x : F, (toSet x).card = n := by
    intro x
    rw [card_image_of_injective _ (hemb_strict x.val (mem_filter.mp x.property).2).injective,
      card_univ, Fintype.card_fin]
  have hinj : Function.Injective toSet := by
    intro x y hxy
    have hfx := (mem_filter.mp x.property).2
    have hfy := (mem_filter.mp y.property).2
    -- Two strictly monotone maps `Fin n → Fin (n + q)` with the same image are equal!
    have hsame_emb : ∀ k : Fin n, emb x.val hfx k = emb y.val hfy k := by
      have hord : ∀ (g₁ g₂ : Fin n → Fin (n + q)), StrictMono g₁ → StrictMono g₂ →
          univ.image g₁ = univ.image g₂ → g₁ = g₂ := by
        intro g₁ g₂ h₁ h₂ himg
        let e₁ : Fin n ↪o Fin (n + q) := OrderEmbedding.ofStrictMono g₁ h₁
        let e₂ : Fin n ↪o Fin (n + q) := OrderEmbedding.ofStrictMono g₂ h₂
        have hrange : Set.range e₁ = Set.range e₂ := by
          ext z
          have h1 : z ∈ univ.image g₁ ↔ z ∈ Set.range e₁ := by simp [e₁]
          have h2 : z ∈ univ.image g₂ ↔ z ∈ Set.range e₂ := by simp [e₂]
          rw [← h1, ← h2, himg]
        have : e₁ = e₂ := OrderEmbedding.eq_of_range_eq hrange
        funext k; exact congrArg (fun e => e k) this
      exact congrFun (hord _ _ (hemb_strict x.val hfx) (hemb_strict y.val hfy) hxy)
    -- From equal partial sums, deduce `x.val = y.val`.
    apply Subtype.ext
    funext i
    apply Fin.ext
    -- Show partial sums agree for all `m ≤ n`
    have hps : ∀ m : ℕ, (hm : m < n) →
        ∑ j : Fin (n + 1) with j.val ≤ m, (x.val j).val =
        ∑ j : Fin (n + 1) with j.val ≤ m, (y.val j).val := by
      intro m hm
      have h := congrArg Fin.val (hsame_emb ⟨m, hm⟩)
      simp only [emb] at h
      omega
    have hsplit : ∀ (f : Fin (n + 1) → Fin (q + 1)) (m : ℕ) (hm : m < n),
        ∑ j : Fin (n + 1) with j.val ≤ m, (f j).val =
        (if m = 0 then 0 else ∑ j : Fin (n + 1) with j.val ≤ m - 1, (f j).val) +
          (f ⟨m, Nat.lt_succ_of_lt hm⟩).val := by
      intro f m hm
      by_cases hm0 : m = 0
      · subst hm0
        simp only [ite_true, zero_add]
        have hfilt : (univ.filter fun j : Fin (n + 1) => j.val ≤ 0) = {⟨0, Nat.succ_pos n⟩} := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [hfilt, sum_singleton]
      · simp only [hm0, ite_false]
        have hfilt : (univ.filter fun j : Fin (n + 1) => j.val ≤ m) =
            insert ⟨m, Nat.lt_succ_of_lt hm⟩
              (univ.filter fun j : Fin (n + 1) => j.val ≤ m - 1) := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [hfilt, sum_insert (by simp only [mem_filter, mem_univ, true_and]; omega), add_comm]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hlt | heq
    · have hx := hsplit x.val i.val hlt
      have hy := hsplit y.val i.val hlt
      have h1 := hps i.val hlt
      have hfi : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = i := Fin.ext rfl
      rw [hfi] at hx hy
      by_cases hi0 : i.val = 0
      · rw [ite_eq_left hi0, zero_add] at hx hy
        omega
      · rw [ite_eq_right hi0] at hx hy
        have h2 := hps (i.val - 1) (by omega)
        omega
    · -- Last element `i.val = n`: determined by `∑ = q` minus earlier elements
      have hlast : ∀ (f : Fin (n + 1) → Fin (q + 1)),
          ∑ j : Fin (n + 1), (f j).val =
          (if hn : n = 0 then 0 else ∑ j : Fin (n + 1) with j.val ≤ n - 1, (f j).val) +
            (f i).val := by
        intro f
        by_cases hn0 : n = 0
        · simp only [hn0, dite_true, zero_add]
          have : univ = ({i} : Finset (Fin (n + 1))) := by
            ext j; simp only [mem_univ, mem_singleton, true_iff, Fin.ext_iff]; omega
          rw [this, sum_singleton]
        · simp only [hn0, dite_false]
          have hsub : (univ : Finset (Fin (n + 1))) =
              insert i (univ.filter fun j : Fin (n + 1) => j.val ≤ n - 1) := by
            ext j; simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff, Fin.ext_iff]; omega
          conv_lhs => rw [hsub]
          rw [sum_insert (by simp only [mem_filter, mem_univ, true_and]; omega), add_comm]
      have hx := hlast x.val
      have hy := hlast y.val
      by_cases hn0 : n = 0
      · simp only [hn0, dite_true, zero_add] at hx hy; omega
      · simp only [hn0, dite_false] at hx hy
        have h2 := hps (n - 1) (by omega)
        omega
  have hmem : ∀ x : F, toSet x ∈ powersetCard n (univ : Finset (Fin (n + q))) := fun x =>
    mem_powersetCard.mpr ⟨subset_univ _, hcard_set x⟩
  let g : F → powersetCard n (univ : Finset (Fin (n + q))) := fun x => ⟨toSet x, hmem x⟩
  have hg : Function.Injective g := fun x y h => hinj (congrArg Subtype.val h)
  calc F.card = Fintype.card F := (Fintype.card_coe F).symm
    _ ≤ Fintype.card (powersetCard n (univ : Finset (Fin (n + q)))) :=
        Fintype.card_le_of_injective g hg
    _ = (powersetCard n (univ : Finset (Fin (n + q)))).card := Fintype.card_coe _
    _ = Nat.choose (n + q) n := by rw [card_powersetCard, card_univ, Fintype.card_fin]
    _ = Nat.choose (n + q) q := by rw [Nat.choose_symm_add, add_comm]

/-- DFS tree code carrying unary chain lengths, binary gate ops, and leaf pointers. -/
private inductive TreeCode (U : Type) where
  | leaf (unaries : ℕ) (ptr : Option U ⊕ ℕ ⊕ ℕ)
  | node (unaries : ℕ) (isOr : Bool) (l r : TreeCode U)

private def TreeCode.addUnary {U : Type} : TreeCode U → TreeCode U
  | .leaf c p => .leaf (c + 1) p
  | .node c o l r => .node (c + 1) o l r

private def TreeCode.shape {U : Type} : TreeCode U → BinTree
  | .leaf _ _ => .leaf
  | .node _ _ l r => .node l.shape r.shape

private def TreeCode.numInternal {U : Type} (t : TreeCode U) : ℕ := t.shape.numInternal
private def TreeCode.numLeaves {U : Type} (t : TreeCode U) : ℕ := t.shape.numLeaves

private def TreeCode.totalUnaries {U : Type} : TreeCode U → ℕ
  | .leaf c _ => c
  | .node c _ l r => c + l.totalUnaries + r.totalUnaries

private def TreeCode.validPtrs {U : Type} (q : ℕ) : ℕ → TreeCode U → Prop
  | _, .leaf _ (.inl _) => True
  | _, .leaf _ (.inr (.inl r)) => r < q
  | k₀, .leaf _ (.inr (.inr c)) => c < k₀
  | k₀, .node _ _ l r => l.validPtrs q k₀ ∧ r.validPtrs q (k₀ + l.numLeaves)

private theorem TreeCode.validPtrs_addUnary {U : Type} {q k₀ : ℕ} {t : TreeCode U}
    (h : t.validPtrs q k₀) : t.addUnary.validPtrs q k₀ := by
  cases t with
  | leaf c p => cases p with
    | inl _ => trivial
    | inr p' => cases p' <;> exact h
  | node _ _ _ _ => exact h

private theorem TreeCode.shape_addUnary {U : Type} (t : TreeCode U) :
    t.addUnary.shape = t.shape := by
  cases t <;> rfl

private theorem TreeCode.totalUnaries_addUnary {U : Type} (t : TreeCode U) :
    t.addUnary.totalUnaries = t.totalUnaries + 1 := by
  cases t with
  | leaf _ _ => rfl
  | node _ _ _ _ => simp [addUnary, totalUnaries]; omega

/-- Extract the list of unary counts (preorder, length `2b + 1`), binary ops (preorder, length `b`),
    and leaf pointers (left-to-right, length `b + 1`) from a `TreeCode`. -/
private def TreeCode.unaryList {U : Type} : TreeCode U → List ℕ
  | .leaf c _ => [c]
  | .node c _ l r => c :: (l.unaryList ++ r.unaryList)

private def TreeCode.opList {U : Type} : TreeCode U → List Bool
  | .leaf _ _ => []
  | .node _ o l r => o :: (l.opList ++ r.opList)

private def TreeCode.ptrList {U : Type} : TreeCode U → List (Option U ⊕ ℕ ⊕ ℕ)
  | .leaf _ p => [p]
  | .node _ _ l r => l.ptrList ++ r.ptrList

private theorem TreeCode.unaryList_length {U : Type} (t : TreeCode U) :
    t.unaryList.length = 2 * t.numInternal + 1 := by
  induction t with
  | leaf => rfl
  | node _ _ l r ihl ihr => simp [unaryList, numInternal, shape, BinTree.numInternal, ihl, ihr]; omega

private theorem TreeCode.unaryList_sum {U : Type} (t : TreeCode U) :
    t.unaryList.sum = t.totalUnaries := by
  induction t with
  | leaf => simp [unaryList, totalUnaries]
  | node _ _ l r ihl ihr => simp [unaryList, totalUnaries, ihl, ihr]; omega

private theorem TreeCode.opList_length {U : Type} (t : TreeCode U) :
    t.opList.length = t.numInternal := by
  induction t with
  | leaf => rfl
  | node _ _ l r ihl ihr => simp [opList, numInternal, shape, BinTree.numInternal, ihl, ihr]; omega

private theorem TreeCode.ptrList_length {U : Type} (t : TreeCode U) :
    t.ptrList.length = t.numLeaves := by
  induction t with
  | leaf => rfl
  | node _ _ l r ihl ihr => simp [ptrList, numLeaves, shape, BinTree.numLeaves, ihl, ihr]

private theorem TreeCode.ptrList_valid {U : Type} {q k₀ : ℕ} {t : TreeCode U}
    (hv : t.validPtrs q k₀) :
    ∀ (i : ℕ) (hi : i < t.ptrList.length),
      match t.ptrList[i] with
      | .inl _ => True
      | .inr (.inl r) => r < q
      | .inr (.inr c) => c < k₀ + i := by
  induction t generalizing k₀ with
  | leaf c p =>
    intro i hi
    have hi0 : i = 0 := by simp [ptrList] at hi; omega
    subst hi0
    cases p with
    | inl _ => trivial
    | inr p' => cases p' with
      | inl r => simpa [ptrList, validPtrs] using hv
      | inr c' => simpa [ptrList, validPtrs] using hv
  | node c o l r ihl ihr =>
    intro i hi
    simp only [ptrList, List.length_append] at hi ⊢
    by_cases hlt : i < l.ptrList.length
    · rw [List.getElem_append_left hlt]
      exact ihl hv.1 i hlt
    · have hge : l.ptrList.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      have hres := ihr hv.2 (i - l.ptrList.length) (by omega)
      have hlen : l.ptrList.length = l.numLeaves := l.ptrList_length
      cases hval : r.ptrList[i - l.ptrList.length] with
      | inl _ => trivial
      | inr p' => cases p' with
        | inl r' => simpa [hval] using hres
        | inr c' => simp only [hval] at hres; omega

/-- A `TreeCode` is uniquely determined by `(shape, unaryList, opList, ptrList)`. -/
private theorem TreeCode.ext_lists {U : Type} {t₁ t₂ : TreeCode U}
    (hs : t₁.shape = t₂.shape) (hu : t₁.unaryList = t₂.unaryList)
    (ho : t₁.opList = t₂.opList) (hp : t₁.ptrList = t₂.ptrList) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | leaf c₁ p₁ =>
    cases t₂ with
    | leaf c₂ p₂ =>
      simp [unaryList, ptrList] at hu hp
      rw [hu, hp]
    | node _ _ _ _ => simp [shape] at hs
  | node c₁ o₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf _ _ => simp [shape] at hs
    | node c₂ o₂ l₂ r₂ =>
      simp only [shape, BinTree.node.injEq] at hs
      simp only [unaryList, List.cons.injEq] at hu
      simp only [opList, List.cons.injEq] at ho
      simp only [ptrList] at hp
      have hlen_u : l₁.unaryList.length = l₂.unaryList.length := by
        rw [l₁.unaryList_length, l₂.unaryList_length, numInternal, numInternal, hs.1]
      have hlen_o : l₁.opList.length = l₂.opList.length := by
        rw [l₁.opList_length, l₂.opList_length, numInternal, numInternal, hs.1]
      have hlen_p : l₁.ptrList.length = l₂.ptrList.length := by
        rw [l₁.ptrList_length, l₂.ptrList_length, numLeaves, numLeaves, hs.1]
      have ⟨hu1, hu2⟩ := List.append_inj hu.2 hlen_u
      have ⟨ho1, ho2⟩ := List.append_inj ho.2 hlen_o
      have ⟨hp1, hp2⟩ := List.append_inj hp hlen_p
      rw [hu.1, ho.1, ihl hs.1 hu1 ho1 hp1, ihr hs.2 hu2 ho2 hp2]

/-- Cardinality bound on valid `TreeCode`s with `b` internal nodes and `q` total unaries. -/
private theorem card_treeCode_le {U : Type} [Fintype U] (b q : ℕ)
    (S : Finset (TreeCode U))
    (hS : ∀ t ∈ S, t.numInternal = b ∧ t.totalUnaries = q ∧ t.validPtrs q 0) :
    S.card ≤ 4 ^ b * Nat.choose (2 * b + q) q * 2 ^ b *
      ∏ k ∈ range (b + 1), (Fintype.card U + 1 + q + k) := by
  obtain ⟨BT, hBT_mem, hBT_card⟩ := card_binTree_le b
  let USet := univ.filter fun f : Fin (2 * b + 1) → Fin (q + 1) => ∑ i, (f i).val = q
  let PtrType := (k : Fin (b + 1)) → Option U ⊕ Fin q ⊕ Fin k.val
  let Target := BT × USet × (Fin b → Bool) × PtrType
  let enc (x : S) : Target :=
    let t := x.val
    let ht := hS t x.property
    let sh : BT := ⟨t.shape, (hBT_mem t.shape).mp ht.1⟩
    let ufn : Fin (2 * b + 1) → Fin (q + 1) := fun i =>
      ⟨t.unaryList[i.val]'(by rw [t.unaryList_length, ht.1]; exact i.isLt), by
        have hle : t.unaryList[i.val]'(by rw [t.unaryList_length, ht.1]; exact i.isLt) ≤
            t.unaryList.sum := List.le_sum_of_mem (List.getElem_mem _)
        have hsum : t.unaryList.sum = q := t.unaryList_sum.trans ht.2.1
        omega⟩
    let us : USet := ⟨ufn, mem_filter.mpr ⟨mem_univ _, by
      have hlen : t.unaryList.length = 2 * b + 1 := by rw [t.unaryList_length, ht.1]
      have hsum : ∑ i : Fin (2 * b + 1), (ufn i).val = t.unaryList.sum := by
        rw [← Fin.sum_univ_getElem t.unaryList]
        exact Finset.sum_equiv (finCongr hlen.symm) (by simp) (by intro i _; simp [ufn])
      rw [hsum, t.unaryList_sum, ht.2.1]⟩⟩
    let ops : Fin b → Bool := fun i =>
      t.opList[i.val]'(by rw [t.opList_length, ht.1]; exact i.isLt)
    let ptrs : PtrType := fun k =>
      have hk : k.val < t.ptrList.length := by
        rw [t.ptrList_length, TreeCode.numLeaves, BinTree.numLeaves_eq, ← TreeCode.numInternal, ht.1]
        exact k.isLt
      match hp : t.ptrList[k.val]'hk with
      | .inl a => .inl a
      | .inr (.inl r) => .inr (.inl ⟨r, by
          have hv := t.ptrList_valid ht.2.2 k.val hk
          simpa [hp] using hv⟩)
      | .inr (.inr c) => .inr (.inr ⟨c, by
          have hv := t.ptrList_valid ht.2.2 k.val hk
          simpa [hp] using hv⟩)
    (sh, us, ops, ptrs)
  have henc_inj : Function.Injective enc := by
    intro x y hxy
    apply Subtype.ext
    have hsh : x.val.shape = y.val.shape := congrArg (fun z => z.1.val) hxy
    have hu_fn : ∀ i : Fin (2 * b + 1),
        x.val.unaryList[i.val]'(by rw [x.val.unaryList_length, (hS _ x.property).1]; exact i.isLt) =
        y.val.unaryList[i.val]'(by rw [y.val.unaryList_length, (hS _ y.property).1]; exact i.isLt) := by
      intro i
      exact congrArg Fin.val (congrFun (congrArg (fun z => z.2.1.val) hxy) i)
    have hu : x.val.unaryList = y.val.unaryList := by
      apply List.ext_getElem
      · rw [x.val.unaryList_length, y.val.unaryList_length, (hS _ x.property).1, (hS _ y.property).1]
      · intro i hi₁ _
        exact hu_fn ⟨i, by rw [x.val.unaryList_length, (hS _ x.property).1] at hi₁; exact hi₁⟩
    have ho : x.val.opList = y.val.opList := by
      apply List.ext_getElem
      · rw [x.val.opList_length, y.val.opList_length, (hS _ x.property).1, (hS _ y.property).1]
      · intro i hi₁ _
        exact congrFun (congrArg (fun z => z.2.2.1) hxy)
          ⟨i, by rw [x.val.opList_length, (hS _ x.property).1] at hi₁; exact hi₁⟩
    have hp : x.val.ptrList = y.val.ptrList := by
      apply List.ext_getElem
      · rw [x.val.ptrList_length, y.val.ptrList_length, TreeCode.numLeaves, TreeCode.numLeaves,
          BinTree.numLeaves_eq, BinTree.numLeaves_eq, ← TreeCode.numInternal, ← TreeCode.numInternal,
          (hS _ x.property).1, (hS _ y.property).1]
      · intro i hi₁ hi₂
        have hk : i < b + 1 := by
          rw [x.val.ptrList_length, TreeCode.numLeaves, BinTree.numLeaves_eq,
            ← TreeCode.numInternal, (hS _ x.property).1] at hi₁
          exact hi₁
        have hp_eq := congrFun (congrArg (fun z => z.2.2.2) hxy) ⟨i, hk⟩
        dsimp only [enc] at hp_eq
        split at hp_eq <;> split at hp_eq <;> simp_all
    exact TreeCode.ext_lists hsh hu ho hp
  have hcard_le := Fintype.card_le_of_injective enc henc_inj
  have hptr_card : Fintype.card PtrType = ∏ k ∈ range (b + 1), (Fintype.card U + 1 + q + k) := by
    simp only [PtrType, Fintype.card_pi, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    rw [Fin.prod_univ_eq_prod_range (fun k => Fintype.card U + 1 + (q + k))]
    exact prod_congr rfl fun k _ => by omega
  simp only [Target, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, hptr_card] at hcard_le
  calc S.card ≤ BT.card * USet.card * 2 ^ b *
          ∏ k ∈ range (b + 1), (Fintype.card U + 1 + q + k) := by
        simpa [mul_assoc] using hcard_le
    _ ≤ 4 ^ b * Nat.choose (2 * b + q) q * 2 ^ b *
          ∏ k ∈ range (b + 1), (Fintype.card U + 1 + q + k) := by
        gcongr
        exact card_stars_and_bars (2 * b) q

/-! ### DFS traversal, reconstruction, and tight scalar circuit counting -/

private theorem castPin_measure_lt {U : Type} {j : ℕ} (i : Fin j) (p : Option U ⊕ Fin i.val) :
    (match castPin (le_of_lt i.isLt) p with | .inl _ => 0 | .inr k => k.val + 1) < i.val + 1 := by
  cases p with
  | inl _ => simp [castPin]
  | inr k => simp [castPin]

/-- DFS traversal of a `MinDAG` with binary port ordering `port : Fin j → Bool`. -/
private def dfs {U : Type} {j : ℕ} (dag : MinDAG U j) (port : Fin j → Bool)
    (v : Option U ⊕ Fin j) (doneB doneU : List (Fin j)) :
    TreeCode U × List (Fin j) × List (Fin j) :=
  match v with
  | .inl a => (.leaf 0 (.inl a), doneB, doneU)
  | .inr i =>
    if i ∈ doneB then
      (.leaf 0 (.inr (.inr (doneB.idxOf i))), doneB, doneU)
    else if i ∈ doneU then
      (.leaf 0 (.inr (.inl (doneU.idxOf i))), doneB, doneU)
    else
      match dag.gate i with
      | .un p =>
        let (t, dB, dU) := dfs dag port (castPin (le_of_lt i.isLt) p) doneB doneU
        (t.addUnary, dB, dU ++ [i])
      | .bin isOr p q _ =>
        let c₁ := castPin (le_of_lt i.isLt) (if port i then q else p)
        let c₂ := castPin (le_of_lt i.isLt) (if port i then p else q)
        let (t₁, dB₁, dU₁) := dfs dag port c₁ doneB doneU
        let (t₂, dB₂, dU₂) := dfs dag port c₂ dB₁ dU₁
        (.node 0 isOr t₁ t₂, dB₂ ++ [i], dU₂)
termination_by match v with | .inl _ => 0 | .inr i => i.val + 1
decreasing_by all_goals exact castPin_measure_lt i _

private def applyUnaries {U : Type} : ℕ → Table U → List (Table U) → Table U × List (Table U)
  | 0, f, valU => (f, valU)
  | c + 1, f, valU =>
    let (g, valU') := applyUnaries c f valU
    (neg g, valU' ++ [neg g])

private def evalTreeCode {U : Type} (t : TreeCode U)
    (valB valU : List (Table U)) :
    Table U × List (Table U) × List (Table U) × List (Table U × Table U) :=
  match t with
  | .leaf c ptr =>
    let base := match ptr with
      | .inl a => inputTable a
      | .inr (.inl r) => valU.getD r (guard U)
      | .inr (.inr idx) => valB.getD idx (guard U)
    let (res, valU') := applyUnaries c base valU
    (res, valB, valU', [])
  | .node c isOr l r =>
    let (fL, vB₁, vU₁, p₁) := evalTreeCode l valB valU
    let (fR, vB₂, vU₂, p₂) := evalTreeCode r vB₁ vU₁
    let g := if isOr then either fL fR else both fL fR
    let (res, vU₃) := applyUnaries c g vU₂
    (res, vB₂ ++ [g], vU₃, p₁ ++ p₂ ++ [(g, fL)])

private theorem evalTreeCode_addUnary {U : Type} (t : TreeCode U) (valB valU : List (Table U)) :
    let (res, vB', vU', pairs) := evalTreeCode t valB valU
    evalTreeCode t.addUnary valB valU = (neg res, vB', vU' ++ [neg res], pairs) := by
  cases t <;> rfl

/-- Bundled invariants of `dfs` so unification stays fast and clean. -/
private structure DfsInv {U : Type} {j : ℕ} (dag : MinDAG U j) (port : Fin j → Bool)
    (q_max : ℕ) (v : Option U ⊕ Fin j) (doneB doneU : List (Fin j)) (k₀ : ℕ)
    (t : TreeCode U) (dB dU : List (Fin j)) : Prop where
  ndB : dB.Nodup
  ndU : dU.Nodup
  isB : ∀ x ∈ dB, (dag.gate x).isBin = true
  isU : ∀ x ∈ dU, (dag.gate x).isBin = false
  subB : ∀ x ∈ doneB, x ∈ dB
  subU : ∀ x ∈ doneU, x ∈ dU
  ltB : ∀ x ∈ dB, x ∉ doneB → ∃ i : Fin j, v = .inr i ∧ x.val ≤ i.val
  ltU : ∀ x ∈ dU, x ∉ doneU → ∃ i : Fin j, v = .inr i ∧ x.val ≤ i.val
  lenB : dB.length = doneB.length + t.numInternal
  lenU : dU.length = doneU.length + t.totalUnaries
  validPtrs : t.validPtrs q_max k₀
  vis : ∀ i : Fin j, v = .inr i → i ∈ dB ∨ i ∈ dU
  closedB : ∀ x ∈ dB, ∀ y, Uses dag.gate x y →
    (∀ a ∈ doneB, ∀ b, Uses dag.gate a b → b ∈ doneB ∨ b ∈ doneU) →
    (∀ a ∈ doneU, ∀ b, Uses dag.gate a b → b ∈ doneB ∨ b ∈ doneU) →
    y ∈ dB ∨ y ∈ dU
  closedU : ∀ x ∈ dU, ∀ y, Uses dag.gate x y →
    (∀ a ∈ doneB, ∀ b, Uses dag.gate a b → b ∈ doneB ∨ b ∈ doneU) →
    (∀ a ∈ doneU, ∀ b, Uses dag.gate a b → b ∈ doneB ∨ b ∈ doneU) →
    y ∈ dB ∨ y ∈ dU
  eval_res : (evalTreeCode t (doneB.map dag.val) (doneU.map dag.val)).1 = pinVal dag.val v
  eval_B : (evalTreeCode t (doneB.map dag.val) (doneU.map dag.val)).2.1 = dB.map dag.val
  eval_U : (evalTreeCode t (doneB.map dag.val) (doneU.map dag.val)).2.2.1 = dU.map dag.val
  eval_pairs : ∀ x ∈ dB, x ∉ doneB →
    match dag.gate x with
    | .bin _ p q _ =>
      (dag.val x, pinVal dag.val (castPin (le_of_lt x.isLt) (if port x then q else p))) ∈
        (evalTreeCode t (doneB.map dag.val) (doneU.map dag.val)).2.2.2
    | .un _ => True

private theorem reach_mem_of_closed {U : Type} {j : ℕ} {dag : MinDAG U j} {dB dU : List (Fin j)}
    (hcB : ∀ x ∈ dB, ∀ y, Uses dag.gate x y → y ∈ dB ∨ y ∈ dU)
    (hcU : ∀ x ∈ dU, ∀ y, Uses dag.gate x y → y ∈ dB ∨ y ∈ dU)
    {a m : Fin j} (ha : a ∈ dB ∨ a ∈ dU) (hrm : Reach dag.gate a m) :
    m ∈ dB ∨ m ∈ dU := by
  induction hrm with
  | refl _ => exact ha
  | step huse _ ih =>
    apply ih
    rcases ha with haB | haU
    · exact hcB _ haB _ huse
    · exact hcU _ haU _ huse

/-- Core structural invariants of `dfs`. -/
private theorem dfs_spec {U : Type} {j : ℕ} (dag : MinDAG U j) (port : Fin j → Bool)
    (q_max : ℕ) (hq_max : (univ.filter fun i : Fin j => !(dag.gate i).isBin).card = q_max) :
    ∀ (v : Option U ⊕ Fin j) (doneB doneU : List (Fin j)) (k₀ : ℕ),
      doneB.Nodup → doneU.Nodup →
      (∀ x ∈ doneB, (dag.gate x).isBin = true) →
      (∀ x ∈ doneU, (dag.gate x).isBin = false) →
      doneB.length ≤ k₀ →
      let res := dfs dag port v doneB doneU
      DfsInv dag port q_max v doneB doneU k₀ res.1 res.2.1 res.2.2 := by
  suffices ∀ (N : ℕ) (v : Option U ⊕ Fin j),
      (match v with | .inl _ => 0 | .inr i => i.val + 1) ≤ N →
      ∀ (doneB doneU : List (Fin j)) (k₀ : ℕ),
      doneB.Nodup → doneU.Nodup →
      (∀ x ∈ doneB, (dag.gate x).isBin = true) →
      (∀ x ∈ doneU, (dag.gate x).isBin = false) →
      doneB.length ≤ k₀ →
      let res := dfs dag port v doneB doneU
      DfsInv dag port q_max v doneB doneU k₀ res.1 res.2.1 res.2.2 by
    exact fun v doneB doneU k₀ =>
      this (match v with | .inl _ => 0 | .inr i => i.val + 1) v le_rfl doneB doneU k₀
  intro N
  induction N with
  | zero =>
    intro v hv doneB doneU k₀ hndB hndU hisB hisU _
    cases v with
    | inl a =>
      simp only [dfs]
      refine ⟨hndB, hndU, hisB, hisU, fun _ h => h, fun _ h => h,
        fun _ h hn => absurd h hn, fun _ h hn => absurd h hn, rfl, rfl, trivial,
        (fun _ h => by cases h),
        fun x hx y hy hcB _ => hcB x hx y hy,
        fun x hx y hy _ hcU => hcU x hx y hy,
        rfl, rfl, rfl, fun _ h hn => absurd h hn⟩
    | inr i => simp at hv
  | succ N ih =>
    intro v hv doneB doneU k₀ hndB hndU hisB hisU hk₀
    cases v with
    | inl a =>
      simp only [dfs]
      refine ⟨hndB, hndU, hisB, hisU, fun _ h => h, fun _ h => h,
        fun _ h hn => absurd h hn, fun _ h hn => absurd h hn, rfl, rfl, trivial,
        (fun _ h => by cases h),
        fun x hx y hy hcB _ => hcB x hx y hy,
        fun x hx y hy _ hcU => hcU x hx y hy,
        rfl, rfl, rfl, fun _ h hn => absurd h hn⟩
    | inr i =>
      have hiN : i.val ≤ N := by simp at hv; omega
      by_cases hiB : i ∈ doneB
      · have hidx_lt : doneB.idxOf i < doneB.length := List.idxOf_lt_length_iff.mpr hiB
        have hget : (doneB.map dag.val).getD (doneB.idxOf i) (guard U) = dag.val i := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hidx_lt)]
          simp [List.getElem_idxOf]
        simp only [dfs, hiB, ite_true]
        refine ⟨hndB, hndU, hisB, hisU, fun _ h => h, fun _ h => h,
          fun _ h hn => absurd h hn, fun _ h hn => absurd h hn, rfl, rfl,
          lt_of_lt_of_le hidx_lt hk₀,
          fun _ hi' => by cases hi'; exact Or.inl hiB,
          fun x hx y hy hcB _ => hcB x hx y hy,
          fun x hx y hy _ hcU => hcU x hx y hy,
          by simp only [evalTreeCode, applyUnaries, pinVal, hget], rfl, rfl,
          fun _ h hn => absurd h hn⟩
      · by_cases hiU : i ∈ doneU
        · have hidx_lt : doneU.idxOf i < doneU.length := List.idxOf_lt_length_iff.mpr hiU
          have hlenU : doneU.length ≤ q_max := by
            have hsub : doneU.toFinset ⊆ univ.filter fun x : Fin j => !(dag.gate x).isBin := by
              intro x hx
              rw [mem_filter]
              exact ⟨mem_univ _, by simp [hisU x (List.mem_toFinset.mp hx)]⟩
            calc doneU.length = doneU.toFinset.card := (List.toFinset_card_of_nodup hndU).symm
              _ ≤ (univ.filter fun x : Fin j => !(dag.gate x).isBin).card := card_le_card hsub
              _ = q_max := hq_max
          have hget : (doneU.map dag.val).getD (doneU.idxOf i) (guard U) = dag.val i := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hidx_lt)]
            simp [List.getElem_idxOf]
          simp only [dfs, hiB, hiU, ite_false, ite_true]
          refine ⟨hndB, hndU, hisB, hisU, fun _ h => h, fun _ h => h,
            fun _ h hn => absurd h hn, fun _ h hn => absurd h hn, rfl, rfl,
            lt_of_lt_of_le hidx_lt hlenU,
            fun _ hi' => by cases hi'; exact Or.inr hiU,
            fun x hx y hy hcB _ => hcB x hx y hy,
            fun x hx y hy _ hcU => hcU x hx y hy,
            by simp only [evalTreeCode, applyUnaries, pinVal, hget], rfl, rfl,
            fun _ h hn => absurd h hn⟩
        · unfold dfs
          simp only [hiB, hiU, ite_false]
          cases hgi : dag.gate i with
          | un p =>
            let cp := castPin (le_of_lt i.isLt) p
            have hcp_le : (match cp with | .inl _ => 0 | .inr k => k.val + 1) ≤ N := by
              have hlt := castPin_measure_lt i p
              change (match cp with | .inl _ => 0 | .inr k => k.val + 1) < i.val + 1 at hlt
              omega
            have hrec := ih cp hcp_le doneB doneU k₀ hndB hndU hisB hisU hk₀
            rcases hdfs_eq : dfs dag port cp doneB doneU with ⟨t, dB, dU⟩
            rw [hdfs_eq] at hrec
            dsimp only at hrec ⊢
            rw [show dfs dag port (castPin (le_of_lt i.isLt) p) doneB doneU = (t, dB, dU) from hdfs_eq]
            dsimp only
            have hcp_lt_i : ∀ k : Fin j, cp = .inr k → k.val < i.val := by
              intro k hk
              cases p with
              | inl _ => simp [cp, castPin] at hk
              | inr m => simp [cp, castPin] at hk; subst hk; exact m.isLt
            have hi_not_dU : i ∉ dU := by
              intro hmem
              obtain ⟨k, hcp_eq, hik⟩ := hrec.ltU i hmem hiU
              have := hcp_lt_i k hcp_eq; omega
            have hval_i : dag.val i = neg (pinVal dag.val cp) := by
              have h := dag.val_eq i; rw [hgi] at h; exact h
            have hev := evalTreeCode_addUnary t (doneB.map dag.val) (doneU.map dag.val)
            rcases hev_t : evalTreeCode t (doneB.map dag.val) (doneU.map dag.val) with ⟨res, vB', vU', pairs⟩
            have hres := hrec.eval_res; have hvB' := hrec.eval_B; have hvU' := hrec.eval_U; have hpairs := hrec.eval_pairs
            rw [hev_t] at hev hres hvB' hvU' hpairs
            dsimp only at hev hres hvB' hvU' hpairs
            refine ⟨hrec.ndB,
              List.nodup_append.mpr ⟨hrec.ndU, List.nodup_singleton i,
                fun x hx y hy => by rw [List.mem_singleton] at hy; subst hy; exact fun h => hi_not_dU (h ▸ hx)⟩,
              hrec.isB,
              fun x hx => by
                rcases List.mem_append.mp hx with h1 | h2
                · exact hrec.isU x h1
                · rw [List.mem_singleton] at h2; subst h2; simp [hgi, GateOp.isBin],
              hrec.subB, fun x hx => List.mem_append_left _ (hrec.subU x hx),
              fun x hx hnx => by
                obtain ⟨k, hk, hxk⟩ := hrec.ltB x hx hnx
                exact ⟨i, rfl, le_of_lt (lt_of_le_of_lt hxk (hcp_lt_i k hk))⟩,
              fun x hx hnx => by
                rcases List.mem_append.mp hx with h1 | h2
                · obtain ⟨k, hk, hxk⟩ := hrec.ltU x h1 hnx
                  exact ⟨i, rfl, le_of_lt (lt_of_le_of_lt hxk (hcp_lt_i k hk))⟩
                · rw [List.mem_singleton] at h2; subst h2; exact ⟨x, rfl, le_rfl⟩,
              by rw [TreeCode.numInternal, TreeCode.shape_addUnary, ← TreeCode.numInternal]; exact hrec.lenB,
              by rw [List.length_append, List.length_singleton, TreeCode.totalUnaries_addUnary, hrec.lenU]; omega,
              TreeCode.validPtrs_addUnary hrec.validPtrs,
              (fun _ hi' => by cases hi'; exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))),
              fun x hx y hy hcB hcU => by
                rcases hrec.closedB x hx y hy hcB hcU with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (List.mem_append_left _ h2),
              fun x hx y hy hcB hcU => by
                rcases List.mem_append.mp hx with hx1 | hx2
                · rcases hrec.closedU x hx1 y hy hcB hcU with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (List.mem_append_left _ h2)
                · rw [List.mem_singleton] at hx2; subst hx2
                  unfold Uses at hy; rw [hgi] at hy
                  rcases hrec.vis y hy with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (List.mem_append_left _ h2),
              by rw [hev]; simp [pinVal, hval_i, hres],
              by rw [hev]; exact hvB',
              by rw [hev]; simp [hvU', hval_i, hres],
              by rw [hev]; exact hpairs⟩
          | bin isOr p q hne =>
            let c₁ := castPin (le_of_lt i.isLt) (if port i then q else p)
            let c₂ := castPin (le_of_lt i.isLt) (if port i then p else q)
            have hc₁_le : (match c₁ with | .inl _ => 0 | .inr k => k.val + 1) ≤ N := by
              have hlt := castPin_measure_lt i (if port i then q else p)
              change (match c₁ with | .inl _ => 0 | .inr k => k.val + 1) < i.val + 1 at hlt
              omega
            have hc₂_le : (match c₂ with | .inl _ => 0 | .inr k => k.val + 1) ≤ N := by
              have hlt := castPin_measure_lt i (if port i then p else q)
              change (match c₂ with | .inl _ => 0 | .inr k => k.val + 1) < i.val + 1 at hlt
              omega
            have hrec₁ := ih c₁ hc₁_le doneB doneU k₀ hndB hndU hisB hisU hk₀
            rcases hdfs₁ : dfs dag port c₁ doneB doneU with ⟨t₁, dB₁, dU₁⟩
            rw [hdfs₁] at hrec₁
            dsimp only at hrec₁
            have hdB₁_k : dB₁.length ≤ k₀ + t₁.numLeaves := by
              rw [hrec₁.lenB, TreeCode.numLeaves, BinTree.numLeaves_eq, ← TreeCode.numInternal]; omega
            have hrec₂ := ih c₂ hc₂_le dB₁ dU₁ (k₀ + t₁.numLeaves) hrec₁.ndB hrec₁.ndU hrec₁.isB hrec₁.isU hdB₁_k
            rcases hdfs₂ : dfs dag port c₂ dB₁ dU₁ with ⟨t₂, dB₂, dU₂⟩
            rw [hdfs₂] at hrec₂
            dsimp only at hrec₂ ⊢
            rw [show dfs dag port (castPin (le_of_lt i.isLt) (if port i then q else p)) doneB doneU =
                (t₁, dB₁, dU₁) from hdfs₁]
            dsimp only
            rw [show dfs dag port (castPin (le_of_lt i.isLt) (if port i then p else q)) dB₁ dU₁ =
                (t₂, dB₂, dU₂) from hdfs₂]
            dsimp only
            have hc₁_lt_i : ∀ k : Fin j, c₁ = .inr k → k.val < i.val := by
              intro k hk
              have hlt := castPin_measure_lt i (if port i then q else p)
              simp only [c₁] at hk
              rw [hk] at hlt; exact Nat.lt_of_succ_lt_succ hlt
            have hc₂_lt_i : ∀ k : Fin j, c₂ = .inr k → k.val < i.val := by
              intro k hk
              have hlt := castPin_measure_lt i (if port i then p else q)
              simp only [c₂] at hk
              rw [hk] at hlt; exact Nat.lt_of_succ_lt_succ hlt
            have hi_not_dB₁ : i ∉ dB₁ := by
              intro hmem; obtain ⟨k, hk, hik⟩ := hrec₁.ltB i hmem hiB; have := hc₁_lt_i k hk; omega
            have hi_not_dB₂ : i ∉ dB₂ := by
              intro hmem; obtain ⟨k, hk, hik⟩ := hrec₂.ltB i hmem hi_not_dB₁; have := hc₂_lt_i k hk; omega
            have hval_i : dag.val i = (if isOr then either (pinVal dag.val c₁) (pinVal dag.val c₂)
                else both (pinVal dag.val c₁) (pinVal dag.val c₂)) := by
              have h := dag.val_eq i
              rw [hgi] at h
              cases isOr <;> cases hpi : port i
              · simpa [c₁, c₂, hpi, evalGateOp] using h
              · simp only [c₁, c₂, hpi, ite_true, evalGateOp] at h ⊢
                rw [h]; funext b r; exact propext and_comm
              · simpa [c₁, c₂, hpi, evalGateOp] using h
              · simp only [c₁, c₂, hpi, ite_true, evalGateOp] at h ⊢
                rw [h]; funext b r; exact propext or_comm
            rcases hev₁ : evalTreeCode t₁ (doneB.map dag.val) (doneU.map dag.val) with ⟨fL, vB₁, vU₁, p₁⟩
            have hfL := hrec₁.eval_res; have hvB₁ := hrec₁.eval_B; have hvU₁ := hrec₁.eval_U; have hp₁ := hrec₁.eval_pairs
            rw [hev₁] at hfL hvB₁ hvU₁ hp₁
            dsimp only at hfL hvB₁ hvU₁ hp₁
            rcases hev₂ : evalTreeCode t₂ (dB₁.map dag.val) (dU₁.map dag.val) with ⟨fR, vB₂, vU₂, p₂⟩
            have hfR := hrec₂.eval_res; have hvB₂ := hrec₂.eval_B; have hvU₂ := hrec₂.eval_U; have hp₂ := hrec₂.eval_pairs
            rw [hev₂] at hfR hvB₂ hvU₂ hp₂
            dsimp only at hfR hvB₂ hvU₂ hp₂
            have hev_node : evalTreeCode (.node 0 isOr t₁ t₂) (doneB.map dag.val) (doneU.map dag.val) =
                (dag.val i, (dB₂ ++ [i]).map dag.val, dU₂.map dag.val, p₁ ++ p₂ ++ [(dag.val i, fL)]) := by
              simp only [evalTreeCode, applyUnaries, hev₁, hvB₁, hvU₁, hev₂, List.map_append, List.map_singleton]
              have hg : (if isOr then either fL fR else both fL fR) = dag.val i := by
                rw [hfL, hfR, hval_i]
              rw [hg, hvB₂, hvU₂]
            refine ⟨List.nodup_append.mpr ⟨hrec₂.ndB, List.nodup_singleton i,
                fun x hx y hy => by rw [List.mem_singleton] at hy; subst hy; exact fun h => hi_not_dB₂ (h ▸ hx)⟩,
              hrec₂.ndU,
              fun x hx => by
                rcases List.mem_append.mp hx with h1 | h2
                · exact hrec₂.isB x h1
                · rw [List.mem_singleton] at h2; subst h2; simp [hgi, GateOp.isBin],
              hrec₂.isU,
              fun x hx => List.mem_append_left _ (hrec₂.subB x (hrec₁.subB x hx)),
              fun x hx => hrec₂.subU x (hrec₁.subU x hx),
              fun x hx hnx => by
                rcases List.mem_append.mp hx with h1 | h2
                · by_cases hx1 : x ∈ dB₁
                  · obtain ⟨k, hk, hxk⟩ := hrec₁.ltB x hx1 hnx
                    exact ⟨i, rfl, le_of_lt (lt_of_le_of_lt hxk (hc₁_lt_i k hk))⟩
                  · obtain ⟨k, hk, hxk⟩ := hrec₂.ltB x h1 hx1
                    exact ⟨i, rfl, le_of_lt (lt_of_le_of_lt hxk (hc₂_lt_i k hk))⟩
                · rw [List.mem_singleton] at h2; subst h2; exact ⟨x, rfl, le_rfl⟩,
              fun x hx hnx => by
                by_cases hx1 : x ∈ dU₁
                · obtain ⟨k, hk, hxk⟩ := hrec₁.ltU x hx1 hnx
                  exact ⟨i, rfl, le_of_lt (lt_of_le_of_lt hxk (hc₁_lt_i k hk))⟩
                · obtain ⟨k, hk, hxk⟩ := hrec₂.ltU x hx hx1
                  exact ⟨i, rfl, le_of_lt (lt_of_le_of_lt hxk (hc₂_lt_i k hk))⟩,
              by
                rw [List.length_append, List.length_singleton, hrec₂.lenB, hrec₁.lenB]
                simp only [TreeCode.numInternal, TreeCode.shape, BinTree.numInternal]
                omega,
              by
                simp only [TreeCode.totalUnaries, zero_add]
                rw [hrec₂.lenU, hrec₁.lenU]; omega,
              ⟨hrec₁.validPtrs, hrec₂.validPtrs⟩,
              (fun _ hi' => by cases hi'; exact Or.inl (List.mem_append_right _ (List.mem_singleton_self _))),
              fun x hx y hy hcB hcU => by
                have hcB₁' := fun a ha b hb => hrec₁.closedB a ha b hb hcB hcU
                have hcU₁' := fun a ha b hb => hrec₁.closedU a ha b hb hcB hcU
                rcases List.mem_append.mp hx with hx1 | hx2
                · rcases hrec₂.closedB x hx1 y hy hcB₁' hcU₁' with h1 | h2
                  · exact Or.inl (List.mem_append_left _ h1)
                  · exact Or.inr h2
                · rw [List.mem_singleton] at hx2; subst hx2
                  unfold Uses at hy; rw [hgi] at hy
                  have huse12 : c₁ = .inr y ∨ c₂ = .inr y := by
                    dsimp only [c₁, c₂]; cases port x <;> simp <;> tauto
                  rcases huse12 with hy1 | hy2
                  · rcases hrec₁.vis y hy1 with h1 | h2
                    · exact Or.inl (List.mem_append_left _ (hrec₂.subB y h1))
                    · exact Or.inr (hrec₂.subU y h2)
                  · rcases hrec₂.vis y hy2 with h1 | h2
                    · exact Or.inl (List.mem_append_left _ h1)
                    · exact Or.inr h2,
              fun x hx y hy hcB hcU => by
                have hcB₁' := fun a ha b hb => hrec₁.closedB a ha b hb hcB hcU
                have hcU₁' := fun a ha b hb => hrec₁.closedU a ha b hb hcB hcU
                rcases hrec₂.closedU x hx y hy hcB₁' hcU₁' with h1 | h2
                · exact Or.inl (List.mem_append_left _ h1)
                · exact Or.inr h2,
              by rw [hev_node]; rfl,
              by rw [hev_node],
              by rw [hev_node],
              by
                rw [hev_node]
                intro x hx hnx
                rcases List.mem_append.mp hx with h1 | h2
                · by_cases hx1 : x ∈ dB₁
                  · have hp := hp₁ x hx1 hnx
                    cases hgx : dag.gate x with
                    | bin o' p' q' hne' =>
                      rw [hgx] at hp; exact List.mem_append_left _ (List.mem_append_left _ hp)
                    | un _ => trivial
                  · have hp := hp₂ x h1 hx1
                    cases hgx : dag.gate x with
                    | bin o' p' q' hne' =>
                      rw [hgx] at hp; exact List.mem_append_left _ (List.mem_append_right _ hp)
                    | un _ => trivial
                · rw [List.mem_singleton] at h2; subst h2
                  rw [hgi]
                  simp only [List.mem_append, List.mem_singleton]
                  right
                  exact Prod.ext rfl hfL.symm⟩

/-- Tight count of functions of exact minimum cost `j ≥ 1` with `b` binary and `q` unary gates. -/
private theorem count_exact_bq {U : Type} [Fintype U] (j b q : ℕ) (hbq : b + q = j)
    (A : Finset (Table U))
    (hA : ∀ f ∈ A, ∃ dag : MinDAG U j, dag.val dag.root = f ∧
      (univ.filter fun i : Fin j => (dag.gate i).isBin = true).card = b) :
    A.card ≤ 4 ^ b * Nat.choose (2 * b + q) q *
      ∏ k ∈ range (b + 1), (Fintype.card U + 1 + q + k) := by
  choose dag hdag_root hdag_b using fun f : A => hA f.val f.property
  let binSet (f : A) : Finset (Fin j) := univ.filter fun i : Fin j => ((dag f).gate i).isBin = true
  have hbin_card : ∀ f : A, (binSet f).card = b := hdag_b
  let binEquiv (f : A) : Fin b ≃ binSet f :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hbin_card f))).symm
  let toPort (f : A) (σ : Fin b → Bool) : Fin j → Bool := fun i =>
    if h : i ∈ binSet f then σ ((binEquiv f).symm ⟨i, h⟩) else false
  let encode (x : A × (Fin b → Bool)) : TreeCode U :=
    (dfs (dag x.1) (toPort x.1 x.2) (.inr (dag x.1).root) [] []).1
  have hq_card : ∀ f : A, (univ.filter fun i : Fin j => !((dag f).gate i).isBin).card = q := by
    intro f
    have hdisj : Disjoint (binSet f) (univ.filter fun i : Fin j => !((dag f).gate i).isBin) := by
      rw [disjoint_left]; intro i hi1 hi2
      simp only [binSet, mem_filter, mem_univ, true_and] at hi1 hi2
      rw [hi1] at hi2; simp at hi2
    have hunion : binSet f ∪ (univ.filter fun i : Fin j => !((dag f).gate i).isBin) = univ := by
      ext i; simp only [binSet, mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases ((dag f).gate i).isBin <;> simp
    have hsum : (binSet f).card + (univ.filter fun i : Fin j => !((dag f).gate i).isBin).card = j := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    have hb := hbin_card f
    omega
  have henc_spec : ∀ x : A × (Fin b → Bool),
      (encode x).numInternal = b ∧ (encode x).totalUnaries = q ∧ (encode x).validPtrs q 0 := by
    intro ⟨f, σ⟩
    have hsp := dfs_spec (dag f) (toPort f σ) q (hq_card f) (.inr (dag f).root) [] [] 0
      List.nodup_nil List.nodup_nil (by simp) (by simp) le_rfl
    rcases hdfs_eq : dfs (dag f) (toPort f σ) (.inr (dag f).root) [] [] with ⟨t, dB, dU⟩
    rw [hdfs_eq] at hsp
    have hall : ∀ m : Fin j, m ∈ dB ∨ m ∈ dU := fun m =>
      reach_mem_of_closed
        (fun x hx y hy => hsp.closedB x hx y hy (by simp) (by simp))
        (fun x hx y hy => hsp.closedU x hx y hy (by simp) (by simp))
        (hsp.vis _ rfl) ((dag f).reachable m)
    have hdB_eq : dB.toFinset = binSet f := by
      ext m; simp only [List.mem_toFinset, binSet, mem_filter, mem_univ, true_and]
      constructor
      · exact hsp.isB m
      · intro hm
        rcases hall m with h1 | h2
        · exact h1
        · have := hsp.isU m h2; rw [hm] at this; simp at this
    have hdU_eq : dU.toFinset = univ.filter fun i : Fin j => !((dag f).gate i).isBin := by
      ext m; simp only [List.mem_toFinset, mem_filter, mem_univ, true_and]
      constructor
      · intro hm; simp [hsp.isU m hm]
      · intro hm
        rcases hall m with h1 | h2
        · have := hsp.isB m h1; rw [this] at hm; simp at hm
        · exact h2
    have ht_b : t.numInternal = b := by
      have h1 : dB.length = b := by
        rw [← List.toFinset_card_of_nodup hsp.ndB, hdB_eq, hbin_card f]
      have h2 := hsp.lenB; simp only [List.length_nil, zero_add] at h2; omega
    have ht_q : t.totalUnaries = q := by
      have h1 : dU.length = q := by
        rw [← List.toFinset_card_of_nodup hsp.ndU, hdU_eq, hq_card f]
      have h2 := hsp.lenU; simp only [List.length_nil, zero_add] at h2; omega
    exact ⟨by simpa [encode, hdfs_eq] using ht_b, by simpa [encode, hdfs_eq] using ht_q,
      by simpa [encode, hdfs_eq] using hsp.validPtrs⟩
  have henc_inj : Function.Injective encode := by
    rintro ⟨f₁, σ₁⟩ ⟨f₂, σ₂⟩ heq
    have hsp₁ := dfs_spec (dag f₁) (toPort f₁ σ₁) q (hq_card f₁) (.inr (dag f₁).root) [] [] 0
      List.nodup_nil List.nodup_nil (by simp) (by simp) le_rfl
    have hsp₂ := dfs_spec (dag f₂) (toPort f₂ σ₂) q (hq_card f₂) (.inr (dag f₂).root) [] [] 0
      List.nodup_nil List.nodup_nil (by simp) (by simp) le_rfl
    rcases hdfs₁ : dfs (dag f₁) (toPort f₁ σ₁) (.inr (dag f₁).root) [] [] with ⟨t₁, dB₁, dU₁⟩
    rcases hdfs₂ : dfs (dag f₂) (toPort f₂ σ₂) (.inr (dag f₂).root) [] [] with ⟨t₂, dB₂, dU₂⟩
    rw [hdfs₁] at hsp₁; rw [hdfs₂] at hsp₂
    have ht_eq : t₁ = t₂ := by simpa [encode, hdfs₁, hdfs₂] using heq
    have hev_eq : evalTreeCode t₁ [] [] = evalTreeCode t₂ [] [] := congrArg (fun t => evalTreeCode t [] []) ht_eq
    rcases hev₁ : evalTreeCode t₁ [] [] with ⟨res₁, vB₁, vU₁, pairs₁⟩
    rcases hev₂ : evalTreeCode t₂ [] [] with ⟨res₂, vB₂, vU₂, pairs₂⟩
    rw [hev₁, hev₂] at hev_eq
    have hres_eq : res₁ = res₂ := congrArg Prod.fst hev_eq
    have hpairs_eq : pairs₁ = pairs₂ := congrArg (fun z => z.2.2.2) hev_eq
    have hres₁ := hsp₁.eval_res; have hvB₁ := hsp₁.eval_B; have hpairs₁ := hsp₁.eval_pairs
    have hres₂ := hsp₂.eval_res; have hpairs₂ := hsp₂.eval_pairs
    simp only [List.map_nil, hev₁, hev₂] at hres₁ hvB₁ hpairs₁ hres₂ hpairs₂
    have hf_eq : f₁ = f₂ := by
      apply Subtype.ext
      rw [← hdag_root f₁, ← hdag_root f₂]
      exact hres₁.symm.trans (hres_eq.trans hres₂)
    subst hf_eq
    have hσ_eq : σ₁ = σ₂ := by
      funext idx
      let i := (binEquiv f₁ idx).val
      have hi_bin : i ∈ binSet f₁ := (binEquiv f₁ idx).property
      have hi_in_dB₁ : i ∈ dB₁ := by
        have hall := reach_mem_of_closed
          (fun x hx y hy => hsp₁.closedB x hx y hy (by simp) (by simp))
          (fun x hx y hy => hsp₁.closedU x hx y hy (by simp) (by simp))
          (hsp₁.vis _ rfl) ((dag f₁).reachable i)
        rcases hall with h1 | h2
        · exact h1
        · have := hsp₁.isU i h2; have hbin := (mem_filter.mp hi_bin).2; rw [hbin] at this; simp at this
      have hi_in_dB₂ : i ∈ dB₂ := by
        have hall := reach_mem_of_closed
          (fun x hx y hy => hsp₂.closedB x hx y hy (by simp) (by simp))
          (fun x hx y hy => hsp₂.closedU x hx y hy (by simp) (by simp))
          (hsp₂.vis _ rfl) ((dag f₁).reachable i)
        rcases hall with h1 | h2
        · exact h1
        · have := hsp₂.isU i h2; have hbin := (mem_filter.mp hi_bin).2; rw [hbin] at this; simp at this
      have hp1 := hpairs₁ i hi_in_dB₁ (by simp)
      have hp2 := hpairs₂ i hi_in_dB₂ (by simp)
      cases hgi : (dag f₁).gate i with
      | un _ =>
        have hbin := (mem_filter.mp hi_bin).2
        rw [hgi] at hbin; simp [GateOp.isBin] at hbin
      | bin isOr p q hne =>
        rw [hgi] at hp1 hp2
        have hfst : ∀ (t : TreeCode U) (vB vU : List (Table U)),
            (evalTreeCode t vB vU).2.1 = vB ++ (evalTreeCode t vB vU).2.2.2.map Prod.fst := by
          intro t
          induction t with
          | leaf c ptr => intro vB vU; simp [evalTreeCode]
          | node c o l r ihl ihr =>
            intro vB vU
            simp only [evalTreeCode]
            have h1 := ihl vB vU
            rcases he1 : evalTreeCode l vB vU with ⟨fL, vB₁, vU₁, p₁⟩
            rw [he1] at h1
            have h2 := ihr vB₁ vU₁
            rcases he2 : evalTreeCode r vB₁ vU₁ with ⟨fR, vB₂, vU₂, p₂⟩
            rw [he2] at h2
            simp only [List.map_append, List.map_singleton, List.append_assoc] at h1 h2 ⊢
            rw [h2, h1]; simp [List.append_assoc]
        have hnd_fst : (pairs₁.map Prod.fst).Nodup := by
          have h1 := hfst t₁ [] []
          rw [hev₁, List.nil_append] at h1
          rw [← h1, hvB₁]
          exact hsp₁.ndB.map (dag f₁).val_inj
        rw [← hpairs_eq] at hp2
        -- Now both `(val i, c₁)` and `(val i, c₁')` are in `pairs₁`, and `pairs₁.map Prod.fst` is `Nodup`!
        have hsame_snd : pinVal (dag f₁).val (castPin (le_of_lt i.isLt) (if toPort f₁ σ₁ i then q else p)) =
            pinVal (dag f₁).val (castPin (le_of_lt i.isLt) (if toPort f₁ σ₂ i then q else p)) := by
          have hpair_eq : ∀ {α β : Type} {L : List (α × β)} (hnd : (L.map Prod.fst).Nodup)
              {a : α} {b₁ b₂ : β}, (a, b₁) ∈ L → (a, b₂) ∈ L → b₁ = b₂ := by
            intro α β L hnd a b₁ b₂ h1 h2
            induction L with
            | nil => simp at h1
            | cons hd tl ih =>
              simp only [List.map_cons, List.nodup_cons] at hnd
              rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
              · exact congrArg Prod.snd (h1'.trans h2'.symm)
              · exfalso; apply hnd.1
                have hfst1 : a = hd.1 := congrArg Prod.fst h1'
                exact List.mem_map.mpr ⟨(a, b₂), h2', hfst1⟩
              · exfalso; apply hnd.1
                have hfst2 : a = hd.1 := congrArg Prod.fst h2'
                exact List.mem_map.mpr ⟨(a, b₁), h1', hfst2⟩
              · exact ih hnd.2 h1' h2'
          exact hpair_eq hnd_fst hp1 hp2
        have hcast_eq := pinVal_inj (dag f₁) hsame_snd
        have hpin_eq : (if toPort f₁ σ₁ i then q else p) = (if toPort f₁ σ₂ i then q else p) := by
          cases h1 : (if toPort f₁ σ₁ i then q else p) <;> cases h2 : (if toPort f₁ σ₂ i then q else p) <;>
            simp [h1, h2, castPin] at hcast_eq
          · subst hcast_eq; rfl
          · exact congrArg Sum.inr (Fin.ext hcast_eq)
        have hport_eq : toPort f₁ σ₁ i = toPort f₁ σ₂ i := by
          cases h1 : toPort f₁ σ₁ i <;> cases h2 : toPort f₁ σ₂ i <;> simp [h1, h2] at hpin_eq ⊢
          · exact hne hpin_eq
          · exact hne hpin_eq.symm
        simp only [toPort, dite_eq_left hi_bin] at hport_eq
        simpa [i] using hport_eq
    rw [hσ_eq]
  let S : Finset (TreeCode U) := univ.image encode
  have hS_spec : ∀ t ∈ S, t.numInternal = b ∧ t.totalUnaries = q ∧ t.validPtrs q 0 := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    exact henc_spec x
  have hcard_S := card_treeCode_le b q S hS_spec
  have hcard_img : S.card = A.card * 2 ^ b := by
    rw [card_image_of_injective _ henc_inj, card_univ, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [hcard_img] at hcard_S
  have h2b_pos : 0 < 2 ^ b := by positivity
  have hrew : 4 ^ b * Nat.choose (2 * b + q) q * 2 ^ b *
      ∏ k ∈ range (b + 1), (Fintype.card U + 1 + q + k) =
      (4 ^ b * Nat.choose (2 * b + q) q *
      ∏ k ∈ range (b + 1), (Fintype.card U + 1 + q + k)) * 2 ^ b := by ring
  rw [hrew] at hcard_S
  exact Nat.le_of_mul_le_mul_right hcard_S h2b_pos

/-- Product identity: `(u + q - 1)! * ∏_{k=0}^b (u + q + k) = (u + q + b)!` for `u ≥ 1`. -/
private theorem factorial_mul_prod_range {u q b : ℕ} (hu : 1 ≤ u) :
    (u + q - 1).factorial * ∏ k ∈ range (b + 1), (u + q + k) = (u + q + b).factorial := by
  induction b with
  | zero =>
    simp only [zero_add, range_one, prod_singleton, add_zero]
    have h : u + q = (u + q - 1) + 1 := by omega
    conv_rhs => rw [h, Nat.factorial_succ]
    rw [← h, mul_comm]
  | succ b ih =>
    rw [prod_range_succ, ← mul_assoc, ih]
    have h : u + q + (b + 1) = (u + q + b) + 1 := by omega
    conv_rhs => rw [h, Nat.factorial_succ]
    ring

/-- Tight finite upper bound on the number of Boolean functions on `u = Fintype.card U + 1`
    inputs computable in at most `t` gates (Paper Theorem 10, `<scalar-count>`). -/
theorem scalar_count_finite {U : Type} [Fintype U] (t : ℕ) :
    let u := Fintype.card U + 1
    ((univ.filter fun f : Table U => Fits {f} t).card : ℝ) ≤
      (t + 1 : ℝ) * (4 : ℝ) ^ t * (((u + t).factorial : ℝ) / ((u - 1).factorial : ℝ)) *
        Real.exp (2 * Real.sqrt (2 * t)) := by
  intro u
  have hu : 1 ≤ u := Nat.succ_pos _
  -- Partition by exact minimum cost `j ∈ {0, ..., t}`
  let minCost (j : ℕ) (f : Table U) : Prop := Fits {f} j ∧ ∀ k < j, ¬ Fits {f} k
  let slice (j : ℕ) : Finset (Table U) := univ.filter (minCost j)
  have hsub : (univ.filter fun f : Table U => Fits {f} t) ⊆ (range (t + 1)).biUnion slice := by
    intro f hf
    have hfit : Fits {f} t := (mem_filter.mp hf).2
    let j := Nat.find (⟨t, hfit⟩ : ∃ k, Fits {f} k)
    have hj_fit : Fits {f} j := Nat.find_spec (⟨t, hfit⟩ : ∃ k, Fits {f} k)
    have hj_min : ∀ k < j, ¬ Fits {f} k := fun k hk => Nat.find_min (⟨t, hfit⟩ : ∃ k, Fits {f} k) hk
    have hj_le : j ≤ t := Nat.find_min' (⟨t, hfit⟩ : ∃ k, Fits {f} k) hfit
    exact mem_biUnion.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj_le),
      mem_filter.mpr ⟨mem_univ _, hj_fit, hj_min⟩⟩
  -- Bound each slice `j`
  have hslice_bound : ∀ j ≤ t, ((slice j).card : ℝ) ≤
      (4 : ℝ) ^ t * (((u + t).factorial : ℝ) / ((u - 1).factorial : ℝ)) *
        Real.exp (2 * Real.sqrt (2 * t)) := by
    intro j hjt
    by_cases hj0 : j = 0
    · subst hj0
      have hfree : slice 0 ⊆ univ.image inputTable := by
        intro f hf
        obtain ⟨l, _, hlen, hcov⟩ := (mem_filter.mp hf).2.1
        have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hl
        have hfr : Free f := by
          rcases hcov f (mem_singleton_self f) with h1 | h2
          · exact h1
          · simp at h2
        obtain ⟨a, rfl⟩ := (free_iff_exists_option f).mp hfr
        exact mem_image_of_mem _ (mem_univ a)
      have hcard0 : (slice 0).card ≤ u := by
        calc (slice 0).card ≤ (univ.image inputTable).card := card_le_card hfree
          _ ≤ (univ : Finset (Option U)).card := card_image_le
          _ = u := by simp [u]
      have hu_le : (u : ℝ) ≤ ((u + t).factorial : ℝ) / ((u - 1).factorial : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : u * (u - 1).factorial = u.factorial := by
          have h : u = (u - 1) + 1 := by omega
          conv_rhs => rw [h, Nat.factorial_succ]
          rw [← h]
        have h2 : u.factorial ≤ (u + t).factorial := Nat.factorial_le (Nat.le_add_right u t)
        exact_mod_cast h1.le.trans h2
      have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      have hexp_ge : (1 : ℝ) ≤ Real.exp (2 * Real.sqrt (2 * t)) :=
        Real.one_le_exp (by positivity)
      calc ((slice 0).card : ℝ) ≤ u := by exact_mod_cast hcard0
        _ ≤ ((u + t).factorial : ℝ) / ((u - 1).factorial : ℝ) := hu_le
        _ = 1 * (((u + t).factorial : ℝ) / ((u - 1).factorial : ℝ)) * 1 := by ring
        _ ≤ (4 : ℝ) ^ t * (((u + t).factorial : ℝ) / ((u - 1).factorial : ℝ)) *
              Real.exp (2 * Real.sqrt (2 * t)) := by
            have hpos : (0 : ℝ) ≤ ((u + t).factorial : ℝ) / ((u - 1).factorial : ℝ) := by positivity
            gcongr
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      -- Partition `slice j` by `q ∈ {0, ..., j}` (number of unary gates in chosen `MinDAG`)
      let hasQ (q : ℕ) (f : Table U) : Prop :=
        ∃ dag : MinDAG U j, dag.val dag.root = f ∧
          (univ.filter fun i : Fin j => (dag.gate i).isBin = true).card = j - q
      let subSlice (q : ℕ) : Finset (Table U) := (slice j).filter (hasQ q)
      have hsub_q : slice j ⊆ (range (j + 1)).biUnion subSlice := by
        intro f hf
        obtain ⟨hfit, hmin⟩ := (mem_filter.mp hf).2
        obtain ⟨dag, hroot⟩ := exists_minDAG hj1 hfit hmin
        let b := (univ.filter fun i : Fin j => (dag.gate i).isBin = true).card
        have hb_le : b ≤ j := (card_filter_le _ _).trans (by simp)
        refine mem_biUnion.mpr ⟨j - b, mem_range.mpr (by omega),
          mem_filter.mpr ⟨hf, dag, hroot, by omega⟩⟩
      have hterm_q : ∀ q ∈ range (j + 1),
          ((subSlice q).card : ℝ) ≤
            (4 : ℝ) ^ j * (((u + j).factorial : ℝ) / ((u - 1).factorial : ℝ)) *
              ((2 * (j : ℝ)) ^ q / ((q.factorial : ℝ) ^ 2)) := by
        intro q hq
        have hqj : q ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hq)
        let b := j - q
        have hbq : b + q = j := by omega
        have hc := count_exact_bq j b q hbq (subSlice q) (fun f hf => (mem_filter.mp hf).2)
        have hprod_eq : (u + q - 1).factorial * ∏ k ∈ range (b + 1), (u + q + k) = (u + j).factorial := by
          have := factorial_mul_prod_range (u := u) (q := q) (b := b) hu
          rwa [show u + q + b = u + j by omega] at this
        have hprod_real : ((∏ k ∈ range (b + 1), (u + q + k) : ℕ) : ℝ) =
            ((u + j).factorial : ℝ) / ((u + q - 1).factorial : ℝ) := by
          rw [eq_div_iff (by positivity)]
          exact_mod_cast (mul_comm _ _).trans hprod_eq
        have hfact_split : ((u - 1).factorial : ℝ) * (q.factorial : ℝ) ≤ ((u + q - 1).factorial : ℝ) := by
          have h1 : (u - 1).factorial * q.factorial * Nat.choose (u + q - 1) q = (u + q - 1).factorial := by
            have := Nat.choose_mul_factorial_mul_factorial (show q ≤ u + q - 1 by omega)
            rw [show u + q - 1 - q = u - 1 by omega] at this
            linarith
          have hch : 1 ≤ Nat.choose (u + q - 1) q := Nat.choose_pos (by omega)
          have h2 : (u - 1).factorial * q.factorial ≤ (u + q - 1).factorial := by
            calc (u - 1).factorial * q.factorial = (u - 1).factorial * q.factorial * 1 := by ring
              _ ≤ (u - 1).factorial * q.factorial * Nat.choose (u + q - 1) q := Nat.mul_le_mul_left _ hch
              _ = (u + q - 1).factorial := h1
          exact_mod_cast h2
        have hch_le : (Nat.choose (2 * b + q) q : ℝ) ≤ (2 * (j : ℝ)) ^ q / (q.factorial : ℝ) := by
          calc (Nat.choose (2 * b + q) q : ℝ)
              ≤ ((2 * b + q : ℕ) : ℝ) ^ q / (q.factorial : ℝ) := choose_le_pow_div_factorial _ _
            _ ≤ (2 * (j : ℝ)) ^ q / (q.factorial : ℝ) := by
                gcongr
                have : 2 * b + q ≤ 2 * j := by omega
                exact_mod_cast this
        have h4_le : (4 : ℝ) ^ b ≤ (4 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
        have hc_real : ((subSlice q).card : ℝ) ≤
            (4 : ℝ) ^ b * (Nat.choose (2 * b + q) q : ℝ) *
              ((u + j).factorial : ℝ) / ((u + q - 1).factorial : ℝ) := by
          have hc' : ((subSlice q).card : ℝ) ≤
              (4 : ℝ) ^ b * (Nat.choose (2 * b + q) q : ℝ) *
                ((∏ k ∈ range (b + 1), (u + q + k) : ℕ) : ℝ) := by
            exact_mod_cast hc
          rw [hprod_real] at hc'
          linarith [show (4 : ℝ) ^ b * (Nat.choose (2 * b + q) q : ℝ) *
              (((u + j).factorial : ℝ) / ((u + q - 1).factorial : ℝ)) =
              (4 : ℝ) ^ b * (Nat.choose (2 * b + q) q : ℝ) *
              ((u + j).factorial : ℝ) / ((u + q - 1).factorial : ℝ) by ring]
        calc ((subSlice q).card : ℝ)
            ≤ (4 : ℝ) ^ b * (Nat.choose (2 * b + q) q : ℝ) *
                ((u + j).factorial : ℝ) / ((u + q - 1).factorial : ℝ) := hc_real
          _ ≤ (4 : ℝ) ^ j * ((2 * (j : ℝ)) ^ q / (q.factorial : ℝ)) *
                ((u + j).factorial : ℝ) / (((u - 1).factorial : ℝ) * (q.factorial : ℝ)) := by
              have hnum : (4 : ℝ) ^ b * (Nat.choose (2 * b + q) q : ℝ) * ((u + j).factorial : ℝ) ≤
                  (4 : ℝ) ^ j * ((2 * (j : ℝ)) ^ q / (q.factorial : ℝ)) * ((u + j).factorial : ℝ) := by
                gcongr
              exact div_le_div₀ (by positivity) hnum (by positivity) hfact_split
          _ = (4 : ℝ) ^ j * (((u + j).factorial : ℝ) / ((u - 1).factorial : ℝ)) *
                ((2 * (j : ℝ)) ^ q / ((q.factorial : ℝ) ^ 2)) := by
              field_simp
      have hcard_j : ((slice j).card : ℝ) ≤
          ∑ q ∈ range (j + 1), ((subSlice q).card : ℝ) := by
        exact_mod_cast (card_le_card hsub_q).trans card_biUnion_le
      calc ((slice j).card : ℝ)
          ≤ ∑ q ∈ range (j + 1),
              (4 : ℝ) ^ j * (((u + j).factorial : ℝ) / ((u - 1).factorial : ℝ)) *
                ((2 * (j : ℝ)) ^ q / ((q.factorial : ℝ) ^ 2)) :=
            hcard_j.trans (sum_le_sum hterm_q)
        _ = (4 : ℝ) ^ j * (((u + j).factorial : ℝ) / ((u - 1).factorial : ℝ)) *
              ∑ q ∈ range (j + 1), (2 * (j : ℝ)) ^ q / ((q.factorial : ℝ) ^ 2) := by
            rw [mul_sum]
        _ ≤ (4 : ℝ) ^ j * (((u + j).factorial : ℝ) / ((u - 1).factorial : ℝ)) *
              Real.exp (2 * Real.sqrt (2 * (j : ℝ))) := by
            gcongr
            exact sum_pow_div_factorial_sq_le_exp (by positivity) (j + 1)
        _ ≤ (4 : ℝ) ^ t * (((u + t).factorial : ℝ) / ((u - 1).factorial : ℝ)) *
              Real.exp (2 * Real.sqrt (2 * (t : ℝ))) := by
            have h4 : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) hjt
            have hf : ((u + j).factorial : ℝ) ≤ ((u + t).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le (by omega)
            have hexp : Real.exp (2 * Real.sqrt (2 * (j : ℝ))) ≤
                Real.exp (2 * Real.sqrt (2 * (t : ℝ))) := by
              gcongr
            gcongr
  have hcard_all : ((univ.filter fun f : Table U => Fits {f} t).card : ℝ) ≤
      ∑ j ∈ range (t + 1), ((slice j).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  calc ((univ.filter fun f : Table U => Fits {f} t).card : ℝ)
      ≤ ∑ _j ∈ range (t + 1),
          (4 : ℝ) ^ t * (((u + t).factorial : ℝ) / ((u - 1).factorial : ℝ)) *
            Real.exp (2 * Real.sqrt (2 * t)) :=
        hcard_all.trans (sum_le_sum fun j hj => hslice_bound j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
    _ = (t + 1 : ℝ) * (4 : ℝ) ^ t * (((u + t).factorial : ℝ) / ((u - 1).factorial : ℝ)) *
          Real.exp (2 * Real.sqrt (2 * t)) := by
        simp [sum_const, card_range, nsmul_eq_mul]; ring

/-- Non-asymptotic logarithmic form of the tight single-function counting bound:
    `log |{f : Table U | Fits {f} t}| ≤ t log t + (log 4 - 1) t + u (1 + log((t + u)/u))
      + log u + log t + log(t + 1) + 1 + 2 √(2 t)` for `t ≥ 1`. -/
theorem scalar_count_log {U : Type} [Fintype U] {t : ℕ} (ht : 1 ≤ t) :
    let u := Fintype.card U + 1
    Real.log ((univ.filter fun f : Table U => Fits {f} t).card : ℝ) ≤
      (t : ℝ) * Real.log t + (Real.log 4 - 1) * t +
      (u : ℝ) * (1 + Real.log (((t : ℝ) + u) / u)) +
      Real.log u + Real.log t + Real.log (t + 1 : ℝ) + 1 + 2 * Real.sqrt (2 * t) := by
  intro u
  have hu : 1 ≤ u := Nat.succ_pos _
  have hnonempty : (univ.filter fun f : Table U => Fits {f} t).Nonempty :=
    ⟨guard U, mem_filter.mpr ⟨mem_univ _, [], .nil, Nat.zero_le t,
      fun g hg => by rw [mem_singleton.mp hg]; exact Or.inl (Or.inl rfl)⟩⟩
  have hcard_pos : (0 : ℝ) < (univ.filter fun f : Table U => Fits {f} t).card := by
    exact_mod_cast hnonempty.card_pos
  have hfin := scalar_count_finite (U := U) t
  -- Rewrite `(u + t)! / (u - 1)! = u * t! * choose(t + u, u)`
  have hfact_id : ((u + t).factorial : ℝ) / ((u - 1).factorial : ℝ) =
      (u : ℝ) * (t.factorial : ℝ) * (Nat.choose (t + u) u : ℝ) := by
    rw [div_eq_iff (by positivity)]
    have h1 : (u + t).factorial = u.factorial * t.factorial * Nat.choose (t + u) u := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left u t)
      rw [Nat.add_sub_cancel] at h
      rw [add_comm u t]; linarith
    have h2 : u * (u - 1).factorial = u.factorial := by
      have h : u = (u - 1) + 1 := by omega
      conv_rhs => rw [h, Nat.factorial_succ]
      rw [← h]
    have h3 : (u + t).factorial = u * t.factorial * Nat.choose (t + u) u * (u - 1).factorial := by
      rw [h1, ← h2]; ring
    exact_mod_cast h3
  have hch_pos : (0 : ℝ) < Nat.choose (t + u) u := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left u t)
  have hlog_le : Real.log ((univ.filter fun f : Table U => Fits {f} t).card : ℝ) ≤
      Real.log ((t + 1 : ℝ) * (4 : ℝ) ^ t *
        ((u : ℝ) * (t.factorial : ℝ) * (Nat.choose (t + u) u : ℝ)) *
        Real.exp (2 * Real.sqrt (2 * t))) := by
    apply Real.log_le_log hcard_pos
    simpa only [u, hfact_id] using hfin
  have hlog_expand :
      Real.log ((t + 1 : ℝ) * (4 : ℝ) ^ t *
        ((u : ℝ) * (t.factorial : ℝ) * (Nat.choose (t + u) u : ℝ)) *
        Real.exp (2 * Real.sqrt (2 * t))) =
      Real.log (t + 1 : ℝ) + (t : ℝ) * Real.log 4 + Real.log u +
      Real.log (t.factorial : ℝ) + Real.log (Nat.choose (t + u) u : ℝ) +
      2 * Real.sqrt (2 * t) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have hstirl := log_factorial_le t ht
  have hch := log_choose_le (t := t) hu
  linarith

/-! ## Section 3: Upper Bound on the Number of All-Gates Sets -/

private theorem inputTable_inj {D : Type} : Function.Injective (inputTable (U := D)) := by
  intro a b h
  cases a <;> cases b <;> simp [inputTable] at h ⊢
  · have h1 := congrFun (congrFun h true) ∅; simp [guard, mono] at h1
  · have h1 := congrFun (congrFun h true) ∅; simp [guard, mono] at h1
  · rename_i i k
    have h1 := congrFun (congrFun h true) {i}; simp [mono] at h1; exact h1.symm

private def freeSet (D : Type) [Fintype D] : Finset (Table D) := univ.image inputTable

private theorem card_freeSet (D : Type) [Fintype D] :
    (freeSet D).card = Fintype.card D + 1 := by
  rw [freeSet, card_image_of_injective _ inputTable_inj, card_univ, Fintype.card_option]

private theorem mem_freeSet_iff {D : Type} [Fintype D] (f : Table D) :
    f ∈ freeSet D ↔ Free f := by
  simp only [freeSet, mem_image, mem_univ, true_and, free_iff_exists_option]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

private def pairBoth {D : Type} (e : Finset (Table D)) : Table D := fun b r => ∀ f ∈ e, f b r
private def pairEither {D : Type} (e : Finset (Table D)) : Table D := fun b r => ∃ f ∈ e, f b r

private theorem pairBoth_pair {D : Type} (f g : Table D) : pairBoth {f, g} = both f g := by
  funext b r; simp [pairBoth, both]

private theorem pairEither_pair {D : Type} (f g : Table D) : pairEither {f, g} = either f g := by
  funext b r; simp [pairEither, either]

/-- All tables obtainable in one gate using at least one input from `P` and all inputs from `A`. -/
private def nextAvail {D : Type} (P A : Finset (Table D)) : Finset (Table D) :=
  let pairs := A.powersetCard 2 \ (A \ P).powersetCard 2
  pairs.image pairBoth ∪ pairs.image pairEither ∪ P.image neg

private theorem two_mul_choose_two_add (n : ℕ) : 2 * Nat.choose n 2 + n = n * n := by
  have h1 : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rw [h1]
  rcases n with _ | k
  · rfl
  · simp [Nat.mul_succ, Nat.succ_mul]

private theorem two_mul_choose_two_diff_add {m n : ℕ} (hmn : m ≤ n) :
    2 * (Nat.choose n 2 - Nat.choose (n - m) 2) + m ≤ 2 * m * n := by
  have h1 := two_mul_choose_two_add n
  have h2 := two_mul_choose_two_add (n - m)
  have h3 : Nat.choose (n - m) 2 ≤ Nat.choose n 2 := Nat.choose_le_choose 2 (Nat.sub_le n m)
  have h4 : (n - m) * (n - m) + 2 * m * n = n * n + m * m := by
    zify [hmn]; ring
  have h5 : 2 * (Nat.choose n 2 - Nat.choose (n - m) 2) + m + (n - m) * (n - m) = n * n := by
    omega
  nlinarith

private theorem card_nextAvail_le {D : Type} {P A : Finset (Table D)} (hPA : P ⊆ A) :
    (nextAvail P A).card ≤ 2 * P.card * A.card := by
  let pairs := A.powersetCard 2 \ (A \ P).powersetCard 2
  have hsub : (A \ P).powersetCard 2 ⊆ A.powersetCard 2 := powersetCard_mono sdiff_subset
  have hpairs_card : pairs.card = Nat.choose A.card 2 - Nat.choose (A.card - P.card) 2 := by
    rw [card_sdiff_of_subset hsub, card_powersetCard, card_powersetCard, card_sdiff_of_subset hPA]
  calc (nextAvail P A).card
      ≤ (pairs.image pairBoth ∪ pairs.image pairEither).card + (P.image neg).card := card_union_le _ _
    _ ≤ (pairs.image pairBoth).card + (pairs.image pairEither).card + (P.image neg).card :=
        Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ pairs.card + pairs.card + P.card :=
        Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) card_image_le
    _ = 2 * pairs.card + P.card := by ring
    _ = 2 * (Nat.choose A.card 2 - Nat.choose (A.card - P.card) 2) + P.card := by rw [hpairs_card]
    _ ≤ 2 * P.card * A.card := two_mul_choose_two_diff_add (card_le_card hPA)

/-- All positive compositions of `s` (lists of positive naturals summing to `s`). -/
private def posComps : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | s + 1 =>
    (range (s + 1)).biUnion fun k =>
      let m := k + 1
      (posComps (s + 1 - m)).image (m :: ·)

private theorem mem_posComps_iff (s : ℕ) (ns : List ℕ) :
    ns ∈ posComps s ↔ (∀ m ∈ ns, 0 < m) ∧ ns.sum = s := by
  induction s using Nat.strong_induction_on generalizing ns with
  | ind s ih =>
    cases s with
    | zero =>
      simp only [posComps, mem_singleton]
      constructor
      · rintro rfl; exact ⟨by simp, rfl⟩
      · rintro ⟨hpos, hsum⟩
        cases ns with
        | nil => rfl
        | cons m rest =>
          have hm := hpos m (List.mem_cons_self ..)
          simp only [List.sum_cons] at hsum; omega
    | succ s' =>
      simp only [posComps, mem_biUnion, mem_range, mem_image]
      constructor
      · rintro ⟨k, hk, rest, hrest, rfl⟩
        obtain ⟨hpos, hsum⟩ := (ih (s' + 1 - (k + 1)) (by omega) rest).mp hrest
        refine ⟨?_, by simp [hsum]; omega⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · omega
        · exact hpos m hm'
      · rintro ⟨hpos, hsum⟩
        cases ns with
        | nil => simp at hsum
        | cons m rest =>
          have hm := hpos m (List.mem_cons_self ..)
          simp only [List.sum_cons] at hsum
          refine ⟨m - 1, by omega, rest, ?_, by congr 1; omega⟩
          rw [ih (s' + 1 - (m - 1 + 1)) (by omega) rest]
          exact ⟨fun x hx => hpos x (List.mem_cons_of_mem _ hx), by omega⟩

/-- Poisson chain weight `∏_{i=1}^H (e^{-n_{i-1}} n_{i-1}^{n_i} / n_i!)` starting from `p = n_0`. -/
private def poissonWeight : ℕ → List ℕ → ℝ
  | _, [] => 1
  | p, m :: rest => (Real.exp (-(p : ℝ)) * (p : ℝ) ^ m / (m.factorial : ℝ)) * poissonWeight m rest

private theorem poissonWeight_nonneg (p : ℕ) (ns : List ℕ) : 0 ≤ poissonWeight p ns := by
  induction ns generalizing p with
  | nil => simp [poissonWeight]
  | cons m rest ih =>
    unfold poissonWeight
    exact mul_nonneg (by positivity) (ih m)

/-- The Poisson weights over all positive compositions of `s` sum to at most `1`. -/
private theorem sum_poissonWeight_le_one (s p : ℕ) :
    ∑ ns ∈ posComps s, poissonWeight p ns ≤ 1 := by
  induction s using Nat.strong_induction_on generalizing p with
  | ind s ih =>
    cases s with
    | zero => simp [posComps, poissonWeight]
    | succ s' =>
      have hdisj : Set.PairwiseDisjoint (↑(range (s' + 1)) : Set ℕ)
          (fun k => (posComps (s' + 1 - (k + 1))).image ((k + 1) :: ·)) := by
        intro k₁ _ k₂ _ hne
        simp only [Function.onFun, disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨r₁, _, rfl⟩ := mem_image.mp hx₁
        obtain ⟨r₂, _, hEq⟩ := mem_image.mp hx₂
        have : k₁ + 1 = k₂ + 1 := (List.cons.inj hEq).1.symm
        exact hne (by omega)
      have hsum_eq : ∑ ns ∈ posComps (s' + 1), poissonWeight p ns =
          ∑ k ∈ range (s' + 1),
            (Real.exp (-(p : ℝ)) * (p : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
              ∑ rest ∈ posComps (s' + 1 - (k + 1)), poissonWeight (k + 1) rest := by
        simp only [posComps]
        rw [sum_biUnion hdisj]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_image (fun _ _ _ _ h => (List.cons.inj h).2), mul_sum]
        rfl
      rw [hsum_eq]
      calc ∑ k ∈ range (s' + 1),
              (Real.exp (-(p : ℝ)) * (p : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
                ∑ rest ∈ posComps (s' + 1 - (k + 1)), poissonWeight (k + 1) rest
          ≤ ∑ k ∈ range (s' + 1),
              (Real.exp (-(p : ℝ)) * (p : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * 1 := by
            refine sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_left (ih (s' + 1 - (k + 1)) (by omega) (k + 1)) (by positivity)
        _ = Real.exp (-(p : ℝ)) * ∑ k ∈ range (s' + 1), (p : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
        _ ≤ Real.exp (-(p : ℝ)) * ∑ m ∈ range (s' + 2), (p : ℝ) ^ m / (m.factorial : ℝ) := by
            gcongr
            conv_rhs => rw [sum_range_succ']
            linarith [show (0 : ℝ) ≤ (p : ℝ) ^ 0 / ((Nat.factorial 0) : ℝ) by positivity]
        _ ≤ Real.exp (-(p : ℝ)) * Real.exp (p : ℝ) := by
            gcongr
            exact sum_pow_div_factorial_le_exp (by positivity) (s' + 2)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- All valid layer-sequences of shape `ns` starting from previous layer `P ⊆ A`. -/
private def validLayers {D : Type} (P A : Finset (Table D)) :
    List ℕ → Finset (List (Finset (Table D)))
  | [] => {[]}
  | m :: rest =>
    ((nextAvail P A \ A).powersetCard m).biUnion fun L =>
      (validLayers L (A ∪ L) rest).image (L :: ·)

private theorem factorial_mul_pow_le_add_factorial (a m : ℕ) :
    a.factorial * a ^ m ≤ (a + m).factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, show a + (k + 1) = (a + k) + 1 by omega, Nat.factorial_succ]
    calc a.factorial * a ^ k * a ≤ (a + k).factorial * a := Nat.mul_le_mul_right a ih
      _ ≤ (a + k).factorial * (a + k + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (a + k + 1) * (a + k).factorial := mul_comm _ _

/-- Upper bound on the number of valid layer-sequences of shape `ns`. -/
private theorem card_validLayers_le {D : Type} :
    ∀ (ns : List ℕ) (P A : Finset (Table D)), P ⊆ A →
      ((validLayers P A ns).card : ℝ) ≤
        (2 : ℝ) ^ ns.sum * (((A.card + ns.sum).factorial : ℝ) / (A.card.factorial : ℝ)) *
          Real.exp ((P.card : ℝ) + ns.sum) * poissonWeight P.card ns := by
  intro ns
  induction ns with
  | nil =>
    intro P A _
    simp only [validLayers, card_singleton, Nat.cast_one, List.sum_nil, pow_zero, add_zero,
      one_mul, poissonWeight, mul_one, Nat.cast_zero]
    rw [div_self (by positivity), one_mul]
    exact Real.one_le_exp (by positivity)
  | cons m rest ih =>
    intro P A hPA
    let p := P.card
    let a := A.card
    let s' := rest.sum
    have hstep : ∀ L ∈ (nextAvail P A \ A).powersetCard m,
        ((validLayers L (A ∪ L) rest).card : ℝ) ≤
          (2 : ℝ) ^ s' * (((a + m + s').factorial : ℝ) / ((a + m).factorial : ℝ)) *
            Real.exp ((m : ℝ) + s') * poissonWeight m rest := by
      intro L hL
      obtain ⟨hLsub, hLcard⟩ := mem_powersetCard.mp hL
      have hdisj : Disjoint A L := disjoint_left.mpr fun x hxA hxL =>
        (mem_sdiff.mp (hLsub hxL)).2 hxA
      have hALcard : (A ∪ L).card = a + m := by rw [card_union_of_disjoint hdisj, hLcard]
      simpa [hLcard, hALcard, s'] using ih L (A ∪ L) subset_union_right
    have hcard_bi : ((validLayers P A (m :: rest)).card : ℝ) ≤
        ((nextAvail P A \ A).powersetCard m).card *
          ((2 : ℝ) ^ s' * (((a + m + s').factorial : ℝ) / ((a + m).factorial : ℝ)) *
            Real.exp ((m : ℝ) + s') * poissonWeight m rest) := by
      have h1 : (validLayers P A (m :: rest)).card ≤
          ∑ L ∈ (nextAvail P A \ A).powersetCard m, (validLayers L (A ∪ L) rest).card := by
        calc (validLayers P A (m :: rest)).card
            ≤ ∑ L ∈ (nextAvail P A \ A).powersetCard m,
                ((validLayers L (A ∪ L) rest).image (L :: ·)).card := card_biUnion_le
          _ ≤ ∑ L ∈ (nextAvail P A \ A).powersetCard m, (validLayers L (A ∪ L) rest).card :=
              sum_le_sum fun _ _ => card_image_le
      have h1r : ((validLayers P A (m :: rest)).card : ℝ) ≤
          ∑ L ∈ (nextAvail P A \ A).powersetCard m, ((validLayers L (A ∪ L) rest).card : ℝ) := by
        exact_mod_cast h1
      calc ((validLayers P A (m :: rest)).card : ℝ)
          ≤ ∑ _L ∈ (nextAvail P A \ A).powersetCard m,
              ((2 : ℝ) ^ s' * (((a + m + s').factorial : ℝ) / ((a + m).factorial : ℝ)) *
                Real.exp ((m : ℝ) + s') * poissonWeight m rest) :=
            h1r.trans (sum_le_sum hstep)
        _ = _ := by simp [sum_const, nsmul_eq_mul]
    have hch_le : (((nextAvail P A \ A).powersetCard m).card : ℝ) ≤
        (2 : ℝ) ^ m * (p : ℝ) ^ m * (a : ℝ) ^ m / (m.factorial : ℝ) := by
      have hsub_card : (nextAvail P A \ A).card ≤ 2 * p * a :=
        (card_le_card sdiff_subset).trans (card_nextAvail_le hPA)
      calc (((nextAvail P A \ A).powersetCard m).card : ℝ)
          = (Nat.choose (nextAvail P A \ A).card m : ℝ) := by rw [card_powersetCard]
        _ ≤ ((nextAvail P A \ A).card : ℝ) ^ m / (m.factorial : ℝ) := choose_le_pow_div_factorial _ _
        _ ≤ ((2 * p * a : ℕ) : ℝ) ^ m / (m.factorial : ℝ) := by
            gcongr
        _ = (2 : ℝ) ^ m * (p : ℝ) ^ m * (a : ℝ) ^ m / (m.factorial : ℝ) := by
            push_cast; ring
    have hfact_a : (a : ℝ) ^ m / ((a + m).factorial : ℝ) ≤ 1 / (a.factorial : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast (mul_comm (a.factorial) (a ^ m) ▸ factorial_mul_pow_le_add_factorial a m)
    have hrest_nn : 0 ≤ (2 : ℝ) ^ s' * (((a + m + s').factorial : ℝ) / ((a + m).factorial : ℝ)) *
        Real.exp ((m : ℝ) + s') * poissonWeight m rest :=
      mul_nonneg (by positivity) (poissonWeight_nonneg m rest)
    calc ((validLayers P A (m :: rest)).card : ℝ)
        ≤ ((2 : ℝ) ^ m * (p : ℝ) ^ m * (a : ℝ) ^ m / (m.factorial : ℝ)) *
            ((2 : ℝ) ^ s' * (((a + m + s').factorial : ℝ) / ((a + m).factorial : ℝ)) *
              Real.exp ((m : ℝ) + s') * poissonWeight m rest) :=
          hcard_bi.trans (mul_le_mul_of_nonneg_right hch_le hrest_nn)
      _ = (2 : ℝ) ^ (m + s') * ((a + m + s').factorial : ℝ) *
            ((a : ℝ) ^ m / ((a + m).factorial : ℝ)) *
            Real.exp ((p : ℝ) + (m + s')) *
            ((Real.exp (-(p : ℝ)) * (p : ℝ) ^ m / (m.factorial : ℝ)) * poissonWeight m rest) := by
          have hexp_split : Real.exp ((p : ℝ) + (m + s')) * Real.exp (-(p : ℝ)) = Real.exp ((m : ℝ) + s') := by
            rw [← Real.exp_add]; congr 1; ring
          rw [pow_add]
          calc (2 : ℝ) ^ m * (p : ℝ) ^ m * (a : ℝ) ^ m / (m.factorial : ℝ) *
                ((2 : ℝ) ^ s' * (((a + m + s').factorial : ℝ) / ((a + m).factorial : ℝ)) *
                  Real.exp ((m : ℝ) + s') * poissonWeight m rest)
              = (2 : ℝ) ^ m * (2 : ℝ) ^ s' * ((a + m + s').factorial : ℝ) *
                ((a : ℝ) ^ m / ((a + m).factorial : ℝ)) *
                Real.exp ((m : ℝ) + s') *
                ((p : ℝ) ^ m / (m.factorial : ℝ) * poissonWeight m rest) := by ring
            _ = (2 : ℝ) ^ m * (2 : ℝ) ^ s' * ((a + m + s').factorial : ℝ) *
                ((a : ℝ) ^ m / ((a + m).factorial : ℝ)) *
                (Real.exp ((p : ℝ) + (m + s')) * Real.exp (-(p : ℝ))) *
                ((p : ℝ) ^ m / (m.factorial : ℝ) * poissonWeight m rest) := by rw [hexp_split]
            _ = _ := by ring
      _ ≤ (2 : ℝ) ^ (m + s') * ((a + m + s').factorial : ℝ) *
            (1 / (a.factorial : ℝ)) *
            Real.exp ((p : ℝ) + (m + s')) *
            ((Real.exp (-(p : ℝ)) * (p : ℝ) ^ m / (m.factorial : ℝ)) * poissonWeight m rest) := by
          have hnn1 : 0 ≤ (2 : ℝ) ^ (m + s') * ((a + m + s').factorial : ℝ) := by positivity
          have hnn2 : 0 ≤ Real.exp ((p : ℝ) + (m + s')) *
              ((Real.exp (-(p : ℝ)) * (p : ℝ) ^ m / (m.factorial : ℝ)) * poissonWeight m rest) :=
            mul_nonneg (by positivity) (mul_nonneg (by positivity) (poissonWeight_nonneg m rest))
          have hmul := mul_le_mul_of_nonneg_left hfact_a hnn1
          have hmul2 := mul_le_mul_of_nonneg_right hmul hnn2
          linarith
      _ = (2 : ℝ) ^ (m :: rest).sum *
            (((A.card + (m :: rest).sum).factorial : ℝ) / (A.card.factorial : ℝ)) *
            Real.exp ((P.card : ℝ) + (m :: rest).sum) * poissonWeight P.card (m :: rest) := by
          simp only [List.sum_cons, Nat.cast_add, poissonWeight, p, a, s', add_assoc]
          ring

/-- Assign a height to every gate of a duplicate-free, non-free `Program`. -/
private theorem program_height_exists {D : Type} [Fintype D] (m : List (Table D))
    (hm : Program m) (hnd : m.Nodup) (hnf : ∀ g ∈ m, ¬ Free g) :
    ∃ ht : Table D → ℕ,
      (∀ g, Free g → ht g = 0) ∧
      (∀ g ∈ m, 1 ≤ ht g) ∧
      (∀ g ∈ m, g ∈ nextAvail
        ((freeSet D ∪ m.toFinset).filter fun x => ht x = ht g - 1)
        ((freeSet D ∪ m.toFinset).filter fun x => ht x ≤ ht g - 1)) ∧
      (∀ g ∈ m, 2 ≤ ht g → ∃ x ∈ m, ht x = ht g - 1) := by
  induction hm with
  | nil =>
    exact ⟨fun _ => 0, fun _ _ => rfl, by simp, by simp, by simp⟩
  | @cons l' f _ hs ih =>
    have hnd_tail : l'.Nodup := (List.nodup_cons.mp hnd).2
    have hf_not_in : f ∉ l' := (List.nodup_cons.mp hnd).1
    have hnf_f : ¬ Free f := hnf f (List.mem_cons_self ..)
    have hnf_tail : ∀ g ∈ l', ¬ Free g := fun g hg => hnf g (List.mem_cons_of_mem _ hg)
    obtain ⟨ht, hht0, hht1, hht_avail, hht_pred⟩ := ih hnd_tail hnf_tail
    have hhas_mem : ∀ x, Has l'.toFinset x → x ∈ freeSet D ∪ l'.toFinset := by
      intro x hx; rw [mem_union, mem_freeSet_iff]; exact hx
    have hf_step : ∃ k ≥ 1,
        f ∈ nextAvail
          ((freeSet D ∪ l'.toFinset).filter fun x => ht x = k - 1)
          ((freeSet D ∪ l'.toFinset).filter fun x => ht x ≤ k - 1) ∧
        (2 ≤ k → ∃ x ∈ l', ht x = k - 1) := by
      cases hs with
      | @conj a b ha hb =>
        have hab : a ≠ b := by
          intro rfl; rw [both_self] at hnf_f hf_not_in
          rcases ha with hfr | hmem
          · exact hnf_f hfr
          · exact hf_not_in (List.mem_toFinset.mp hmem)
        let k := max (ht a) (ht b) + 1
        have hk1 : 1 ≤ k := by omega
        let P := (freeSet D ∪ l'.toFinset).filter fun x => ht x = k - 1
        let A := (freeSet D ∪ l'.toFinset).filter fun x => ht x ≤ k - 1
        have haA : a ∈ A := mem_filter.mpr ⟨hhas_mem a ha, by omega⟩
        have hbA : b ∈ A := mem_filter.mpr ⟨hhas_mem b hb, by omega⟩
        have hmeet : a ∈ P ∨ b ∈ P := by
          rcases le_total (ht a) (ht b) with hle | hle
          · right; exact mem_filter.mpr ⟨hhas_mem b hb, by omega⟩
          · left; exact mem_filter.mpr ⟨hhas_mem a ha, by omega⟩
        have hpair_mem : ({a, b} : Finset (Table D)) ∈ A.powersetCard 2 \ (A \ P).powersetCard 2 := by
          rw [mem_sdiff, mem_powersetCard, mem_powersetCard]
          refine ⟨⟨fun x hx => by rcases mem_insert.mp hx with rfl | hx'; exact haA; rw [mem_singleton.mp hx']; exact hbA,
            card_pair hab⟩, ?_⟩
          rintro ⟨hsub, _⟩
          rcases hmeet with haP | hbP
          · exact (mem_sdiff.mp (hsub (mem_insert_self a {b}))).2 haP
          · exact (mem_sdiff.mp (hsub (mem_insert_of_mem (mem_singleton_self b)))).2 hbP
        refine ⟨k, hk1, ?_, ?_⟩
        · unfold nextAvail
          exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨{a, b}, hpair_mem, pairBoth_pair a b⟩))
        · intro hk2
          rcases hmeet with haP | hbP
          · have hhta : ht a = k - 1 := (mem_filter.mp haP).2
            have hna : ¬ Free a := fun hfr => by have := hht0 a hfr; omega
            exact ⟨a, List.mem_toFinset.mp (ha.resolve_left hna), hhta⟩
          · have hhtb : ht b = k - 1 := (mem_filter.mp hbP).2
            have hnb : ¬ Free b := fun hfr => by have := hht0 b hfr; omega
            exact ⟨b, List.mem_toFinset.mp (hb.resolve_left hnb), hhtb⟩
      | @disj a b ha hb =>
        have hab : a ≠ b := by
          intro rfl; rw [either_self] at hnf_f hf_not_in
          rcases ha with hfr | hmem
          · exact hnf_f hfr
          · exact hf_not_in (List.mem_toFinset.mp hmem)
        let k := max (ht a) (ht b) + 1
        have hk1 : 1 ≤ k := by omega
        let P := (freeSet D ∪ l'.toFinset).filter fun x => ht x = k - 1
        let A := (freeSet D ∪ l'.toFinset).filter fun x => ht x ≤ k - 1
        have haA : a ∈ A := mem_filter.mpr ⟨hhas_mem a ha, by omega⟩
        have hbA : b ∈ A := mem_filter.mpr ⟨hhas_mem b hb, by omega⟩
        have hmeet : a ∈ P ∨ b ∈ P := by
          rcases le_total (ht a) (ht b) with hle | hle
          · right; exact mem_filter.mpr ⟨hhas_mem b hb, by omega⟩
          · left; exact mem_filter.mpr ⟨hhas_mem a ha, by omega⟩
        have hpair_mem : ({a, b} : Finset (Table D)) ∈ A.powersetCard 2 \ (A \ P).powersetCard 2 := by
          rw [mem_sdiff, mem_powersetCard, mem_powersetCard]
          refine ⟨⟨fun x hx => by rcases mem_insert.mp hx with rfl | hx'; exact haA; rw [mem_singleton.mp hx']; exact hbA,
            card_pair hab⟩, ?_⟩
          rintro ⟨hsub, _⟩
          rcases hmeet with haP | hbP
          · exact (mem_sdiff.mp (hsub (mem_insert_self a {b}))).2 haP
          · exact (mem_sdiff.mp (hsub (mem_insert_of_mem (mem_singleton_self b)))).2 hbP
        refine ⟨k, hk1, ?_, ?_⟩
        · unfold nextAvail
          exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨{a, b}, hpair_mem, pairEither_pair a b⟩))
        · intro hk2
          rcases hmeet with haP | hbP
          · have hhta : ht a = k - 1 := (mem_filter.mp haP).2
            have hna : ¬ Free a := fun hfr => by have := hht0 a hfr; omega
            exact ⟨a, List.mem_toFinset.mp (ha.resolve_left hna), hhta⟩
          · have hhtb : ht b = k - 1 := (mem_filter.mp hbP).2
            have hnb : ¬ Free b := fun hfr => by have := hht0 b hfr; omega
            exact ⟨b, List.mem_toFinset.mp (hb.resolve_left hnb), hhtb⟩
      | @inv a ha =>
        let k := ht a + 1
        have hk1 : 1 ≤ k := by omega
        let P := (freeSet D ∪ l'.toFinset).filter fun x => ht x = k - 1
        have haP : a ∈ P := mem_filter.mpr ⟨hhas_mem a ha, by omega⟩
        refine ⟨k, hk1, ?_, ?_⟩
        · unfold nextAvail
          exact mem_union_right _ (mem_image.mpr ⟨a, haP, rfl⟩)
        · intro hk2
          have hna : ¬ Free a := fun hfr => by have := hht0 a hfr; omega
          exact ⟨a, List.mem_toFinset.mp (ha.resolve_left hna), by omega⟩
    obtain ⟨k, hk1, hfk_avail, hfk_pred⟩ := hf_step
    let ht' : Table D → ℕ := fun x => if x = f then k else ht x
    have hnextAvail_mono : ∀ {P₁ P₂ A₁ A₂ : Finset (Table D)},
        P₁ ⊆ P₂ → A₁ ⊆ A₂ → nextAvail P₁ A₁ ⊆ nextAvail P₂ A₂ := by
      intro P₁ P₂ A₁ A₂ hP hA x hx
      unfold nextAvail at hx ⊢
      rcases mem_union.mp hx with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · obtain ⟨e, he, rfl⟩ := mem_image.mp h1
          refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨e, ?_, rfl⟩))
          rw [mem_sdiff, mem_powersetCard, mem_powersetCard] at he ⊢
          refine ⟨⟨he.1.1.trans hA, he.1.2⟩, fun ⟨hsub, _⟩ => he.2 ⟨fun y hy => ?_, he.1.2⟩⟩
          exact mem_sdiff.mpr ⟨he.1.1 hy, fun hyP1 => (mem_sdiff.mp (hsub hy)).2 (hP hyP1)⟩
        · obtain ⟨e, he, rfl⟩ := mem_image.mp h2
          refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨e, ?_, rfl⟩))
          rw [mem_sdiff, mem_powersetCard, mem_powersetCard] at he ⊢
          refine ⟨⟨he.1.1.trans hA, he.1.2⟩, fun ⟨hsub, _⟩ => he.2 ⟨fun y hy => ?_, he.1.2⟩⟩
          exact mem_sdiff.mpr ⟨he.1.1 hy, fun hyP1 => (mem_sdiff.mp (hsub hy)).2 (hP hyP1)⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp h3
        exact mem_union_right _ (mem_image.mpr ⟨a, hP ha, rfl⟩)
    refine ⟨ht', ?_, ?_, ?_, ?_⟩
    · intro g hg
      have hgf : g ≠ f := fun h => hnf_f (h ▸ hg)
      simp [ht', hgf, hht0 g hg]
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · simp [ht', hk1]
      · have hgf : g ≠ f := fun h => hf_not_in (h ▸ hg')
        simp [ht', hgf, hht1 g hg']
    · intro g hg
      have hsubP : ∀ d, ((freeSet D ∪ l'.toFinset).filter fun x => ht x = d) ⊆
          ((freeSet D ∪ (f :: l').toFinset).filter fun x => ht' x = d) := by
        intro d x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        have hxf : x ≠ f := by
          intro h
          subst h
          rcases mem_union.mp hx1 with hfr | hm
          · exact hnf_f ((mem_freeSet_iff x).mp hfr)
          · exact hf_not_in (List.mem_toFinset.mp hm)
        exact mem_filter.mpr ⟨by simp [mem_union] at hx1 ⊢; tauto, by simp [ht', hxf, hx2]⟩
      have hsubA : ∀ d, ((freeSet D ∪ l'.toFinset).filter fun x => ht x ≤ d) ⊆
          ((freeSet D ∪ (f :: l').toFinset).filter fun x => ht' x ≤ d) := by
        intro d x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        have hxf : x ≠ f := by
          intro h
          subst h
          rcases mem_union.mp hx1 with hfr | hm
          · exact hnf_f ((mem_freeSet_iff x).mp hfr)
          · exact hf_not_in (List.mem_toFinset.mp hm)
        exact mem_filter.mpr ⟨by simp [mem_union] at hx1 ⊢; tauto, by simp [ht', hxf, hx2]⟩
      rcases List.mem_cons.mp hg with rfl | hg'
      · simp only [ht', ite_true]
        exact hnextAvail_mono (hsubP (k - 1)) (hsubA (k - 1)) hfk_avail
      · have hgf : g ≠ f := fun h => hf_not_in (h ▸ hg')
        simp only [ht', ite_eq_right hgf]
        exact hnextAvail_mono (hsubP (ht g - 1)) (hsubA (ht g - 1)) (hht_avail g hg')
    · intro g hg hg2
      rcases List.mem_cons.mp hg with rfl | hg'
      · simp only [ht', ite_true] at hg2 ⊢
        obtain ⟨x, hx, hxt⟩ := hfk_pred hg2
        have hxf : x ≠ g := fun h => hf_not_in (h ▸ hx)
        exact ⟨x, List.mem_cons_of_mem _ hx, by simp only [ite_eq_right hxf, hxt]⟩
      · have hgf : g ≠ f := fun h => hf_not_in (h ▸ hg')
        simp only [ht', ite_eq_right hgf] at hg2 ⊢
        obtain ⟨x, hx, hxt⟩ := hht_pred g hg' hg2
        have hxf : x ≠ f := fun h => hf_not_in (h ▸ hx)
        exact ⟨x, List.mem_cons_of_mem _ hx, by simp only [ite_eq_right hxf, hxt]⟩

/-- Every all-gates set `T` of size `s` decomposes into a valid layer sequence of some positive composition `ns` of `s`. -/
private theorem allGatesSet_has_validLayers {D : Type} [Fintype D] {T : Finset (Table D)} {s : ℕ}
    (hT : AllGatesSet T s) :
    ∃ ns ∈ posComps s, ∃ Ls ∈ validLayers (freeSet D) (freeSet D) ns,
      Ls.foldl (· ∪ ·) ∅ = T := by
  obtain ⟨hcard, hnf, l₀, hp₀, hlen₀, hcov₀⟩ := hT
  obtain ⟨l, hp, hnd, hnf_l, hlen', hcov'⟩ := prune_program hp₀
  have hTsub : T ⊆ l.toFinset := fun f hf =>
    (hcov' f (hcov₀ f hf)).resolve_left (hnf f hf)
  have hcard_eq : l.length = s := by
    have h1 : s ≤ l.length := by
      calc s = T.card := hcard.symm
        _ ≤ l.toFinset.card := card_le_card hTsub
        _ ≤ l.length := List.toFinset_card_le l
    exact le_antisymm (hlen'.trans hlen₀) h1
  have hTeq : l.toFinset = T := by
    apply (eq_of_subset_of_card_le hTsub _).symm
    rw [List.toFinset_card_of_nodup hnd, hcard_eq, hcard]
  obtain ⟨ht, hht0, hht1, hht_avail, hht_pred⟩ := program_height_exists l hp hnd hnf_l
  -- Group `T = l.toFinset` by height `1, ..., H`.
  let H := T.sup ht
  let layer (i : ℕ) : Finset (Table D) := T.filter fun g => ht g = i
  have hlayer0 : layer 0 = ∅ := by
    ext g; simp only [layer, mem_filter, notMem_empty, iff_false, not_and]
    intro hg h0; have := hht1 g (List.mem_toFinset.mp (hTeq ▸ hg)); omega
  have hlayer_pos : ∀ i, 1 ≤ i → i ≤ H → (layer i).Nonempty := by
    intro i hi1 hiH
    by_cases hT0 : T = ∅
    · simp [H, hT0] at hiH; omega
    · obtain ⟨g₀, hg₀, hmax⟩ := exists_mem_eq_sup T (nonempty_iff_ne_empty.mpr hT0) ht
      -- Walk down from `H = ht g₀` to `i` using `hht_pred`
      suffices ∀ d, d ≤ H - i → ∃ g ∈ T, ht g = H - d by
        obtain ⟨g, hg, hgt⟩ := this (H - i) le_rfl
        exact ⟨g, mem_filter.mpr ⟨hg, by omega⟩⟩
      intro d hd
      induction d with
      | zero => exact ⟨g₀, hg₀, by omega⟩
      | succ k ih =>
        obtain ⟨g, hg, hgt⟩ := ih (by omega)
        have h2 : 2 ≤ ht g := by omega
        obtain ⟨x, hx, hxt⟩ := hht_pred g (List.mem_toFinset.mp (hTeq ▸ hg)) h2
        exact ⟨x, hTeq ▸ List.mem_toFinset.mpr hx, by omega⟩
  let Ls : List (Finset (Table D)) := (List.range H).map fun i => layer (i + 1)
  let ns : List ℕ := Ls.map card
  have hns_pos : ∀ m ∈ ns, 0 < m := by
    intro m hm
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL
    exact (hlayer_pos (i + 1) (by omega) (by rw [List.mem_range] at hi; omega)).card_pos
  have hfold_eq : ∀ k ≤ H,
      ((List.range k).map fun i => layer (i + 1)).foldl (· ∪ ·) ∅ =
        T.filter fun g => ht g ≤ k := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.map_nil, List.foldl_nil]
      ext g; simp only [notMem_empty, mem_filter, false_iff, not_and]
      intro hg hle; have := hht1 g (List.mem_toFinset.mp (hTeq ▸ hg)); omega
    | succ k' ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hk)]
      ext g; simp only [mem_union, mem_filter, layer]
      constructor
      · rintro (⟨hg, hle⟩ | ⟨hg, heq⟩) <;> exact ⟨hg, by omega⟩
      · rintro ⟨hg, hle⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hle) with hlt | heq
        · exact Or.inl ⟨hg, by omega⟩
        · exact Or.inr ⟨hg, heq⟩
  have hLs_fold : Ls.foldl (· ∪ ·) ∅ = T := by
    rw [show Ls = (List.range H).map fun i => layer (i + 1) from rfl, hfold_eq H le_rfl]
    ext g; simp only [mem_filter, and_iff_left_iff_imp]
    exact fun hg => le_sup (f := ht) hg
  have hns_sum : ns.sum = s := by
    have hsum_k : ∀ k ≤ H,
        (((List.range k).map fun i => layer (i + 1)).map card).sum =
          (T.filter fun g => ht g ≤ k).card := by
      intro k hk
      induction k with
      | zero =>
        simp only [List.range_zero, List.map_nil, List.sum_nil]
        symm; rw [card_eq_zero]
        ext g; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hg hle; have := hht1 g (List.mem_toFinset.mp (hTeq ▸ hg)); omega
      | succ k' ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
          List.map_singleton, List.sum_append, List.sum_singleton, ih (Nat.le_of_succ_le hk)]
        have hdisj : Disjoint (T.filter fun g => ht g ≤ k') (layer (k' + 1)) := by
          rw [disjoint_left]; intro g hg1 hg2
          simp only [mem_filter, layer] at hg1 hg2; omega
        rw [← card_union_of_disjoint hdisj]
        congr 1; ext g; simp only [mem_union, mem_filter, layer]
        constructor
        · rintro (⟨hg, hle⟩ | ⟨hg, heq⟩) <;> exact ⟨hg, by omega⟩
        · rintro ⟨hg, hle⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hle) with hlt | heq
          · exact Or.inl ⟨hg, by omega⟩
          · exact Or.inr ⟨hg, heq⟩
    rw [show ns = ((List.range H).map fun i => layer (i + 1)).map card from rfl, hsum_k H le_rfl]
    have hfilt : (T.filter fun g => ht g ≤ H) = T := by
      ext g; simp only [mem_filter, and_iff_left_iff_imp]; exact fun hg => le_sup (f := ht) hg
    rw [hfilt, hcard]
  have hns_mem : ns ∈ posComps s := (mem_posComps_iff s ns).mpr ⟨hns_pos, hns_sum⟩
  -- Prove `Ls ∈ validLayers (freeSet D) (freeSet D) ns` by induction on suffixes!
  have hvalid_suffix : ∀ k ≤ H,
      let tail := (List.range (H - k)).map fun j => layer (k + j + 1)
      let P := (freeSet D ∪ T).filter fun x => ht x = k
      let A := (freeSet D ∪ T).filter fun x => ht x ≤ k
      tail ∈ validLayers P A (tail.map card) := by
    intro k hk
    suffices ∀ m, k + m = H →
        let tail := (List.range m).map fun j => layer (k + j + 1)
        let P := (freeSet D ∪ T).filter fun x => ht x = k
        let A := (freeSet D ∪ T).filter fun x => ht x ≤ k
        tail ∈ validLayers P A (tail.map card) by
      exact this (H - k) (by omega)
    intro m
    induction m generalizing k with
    | zero => intro _; simp [validLayers]
    | succ m' ih =>
      intro hkm
      let L := layer (k + 1)
      let P := (freeSet D ∪ T).filter fun x => ht x = k
      let A := (freeSet D ∪ T).filter fun x => ht x ≤ k
      have hL_sub : L ⊆ nextAvail P A \ A := by
        intro g hg
        have hgT : g ∈ T := (mem_filter.mp hg).1
        have hgt : ht g = k + 1 := (mem_filter.mp hg).2
        rw [mem_sdiff]
        refine ⟨?_, fun hgA => by have := (mem_filter.mp hgA).2; omega⟩
        have hav := hht_avail g (List.mem_toFinset.mp (hTeq ▸ hgT))
        simpa [hTeq, hgt, P, A] using hav
      have hAL : A ∪ L = (freeSet D ∪ T).filter fun x => ht x ≤ k + 1 := by
        ext x; simp only [A, L, layer, mem_union, mem_filter]
        constructor
        · rintro (⟨hx, hle⟩ | ⟨hxT, heq⟩)
          · exact ⟨hx, by omega⟩
          · exact ⟨Or.inr hxT, by omega⟩
        · rintro ⟨hx, hle⟩
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hx, by omega⟩
          · rcases hx with hxfr | hxT
            · have := hht0 x ((mem_freeSet_iff x).mp hxfr); omega
            · exact Or.inr ⟨hxT, heq⟩
      have hLP : L = (freeSet D ∪ T).filter fun x => ht x = k + 1 := by
        ext x; simp only [L, layer, mem_filter, mem_union]
        constructor
        · rintro ⟨hxT, heq⟩; exact ⟨Or.inr hxT, heq⟩
        · rintro ⟨hxfr | hxT, heq⟩
          · have := hht0 x ((mem_freeSet_iff x).mp hxfr); omega
          · exact ⟨hxT, heq⟩
      have hrange : (List.range (m' + 1)).map (fun j => layer (k + j + 1)) =
          L :: (List.range m').map (fun j => layer ((k + 1) + j + 1)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_def]; congr 1; omega
      dsimp only
      rw [hrange, List.map_cons, validLayers]
      refine mem_biUnion.mpr ⟨L, mem_powersetCard.mpr ⟨hL_sub, rfl⟩,
        mem_image.mpr ⟨_, ?_, rfl⟩⟩
      rw [hAL, hLP]
      exact ih (k + 1) (by omega) (by omega)
  have hP0 : (freeSet D ∪ T).filter (fun x => ht x = 0) = freeSet D := by
    ext x; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hxfr | hxT, h0⟩
      · exact hxfr
      · have := hht1 x (List.mem_toFinset.mp (hTeq ▸ hxT)); omega
    · intro hxfr; exact ⟨Or.inl hxfr, hht0 x ((mem_freeSet_iff x).mp hxfr)⟩
  have hA0 : (freeSet D ∪ T).filter (fun x => ht x ≤ 0) = freeSet D := by
    ext x; simp only [mem_filter, mem_union, Nat.le_zero]
    constructor
    · rintro ⟨hxfr | hxT, h0⟩
      · exact hxfr
      · have := hht1 x (List.mem_toFinset.mp (hTeq ▸ hxT)); omega
    · intro hxfr; exact ⟨Or.inl hxfr, hht0 x ((mem_freeSet_iff x).mp hxfr)⟩
  have hLs_valid : Ls ∈ validLayers (freeSet D) (freeSet D) ns := by
    have h0 := hvalid_suffix 0 (Nat.zero_le H)
    simpa [hP0, hA0, Ls, ns] using h0
  exact ⟨ns, hns_mem, Ls, hLs_valid, hLs_fold⟩

/-- Finite upper bound on the number of all-gates sets of size `s` on `d = Fintype.card D + 1` inputs
    (Paper Theorem 10, "Counting all-gates sets from above"). -/
theorem allGates_count_finite {D : Type} [Fintype D] (s : ℕ) :
    let d := Fintype.card D + 1
    ((univ.filter fun T : Finset (Table D) => AllGatesSet T s).card : ℝ) ≤
      (2 : ℝ) ^ s * (((d + s).factorial : ℝ) / (d.factorial : ℝ)) * Real.exp ((d : ℝ) + s) := by
  intro d
  have hsub : (univ.filter fun T : Finset (Table D) => AllGatesSet T s) ⊆
      (posComps s).biUnion fun ns =>
        (validLayers (freeSet D) (freeSet D) ns).image fun Ls => Ls.foldl (· ∪ ·) ∅ := by
    intro T hT
    obtain ⟨ns, hns, Ls, hLs, hfold⟩ := allGatesSet_has_validLayers (mem_filter.mp hT).2
    exact mem_biUnion.mpr ⟨ns, hns, mem_image.mpr ⟨Ls, hLs, hfold⟩⟩
  have hcard_le : ((univ.filter fun T : Finset (Table D) => AllGatesSet T s).card : ℝ) ≤
      ∑ ns ∈ posComps s, ((validLayers (freeSet D) (freeSet D) ns).card : ℝ) := by
    have h1 : (univ.filter fun T : Finset (Table D) => AllGatesSet T s).card ≤
        ∑ ns ∈ posComps s, (validLayers (freeSet D) (freeSet D) ns).card := by
      calc (univ.filter fun T : Finset (Table D) => AllGatesSet T s).card
          ≤ ∑ ns ∈ posComps s,
              ((validLayers (freeSet D) (freeSet D) ns).image fun Ls => Ls.foldl (· ∪ ·) ∅).card :=
            (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ ns ∈ posComps s, (validLayers (freeSet D) (freeSet D) ns).card :=
            sum_le_sum fun _ _ => card_image_le
    exact_mod_cast h1
  calc ((univ.filter fun T : Finset (Table D) => AllGatesSet T s).card : ℝ)
      ≤ ∑ ns ∈ posComps s,
          (2 : ℝ) ^ s * (((d + s).factorial : ℝ) / (d.factorial : ℝ)) *
            Real.exp ((d : ℝ) + s) * poissonWeight d ns := by
        refine hcard_le.trans (sum_le_sum fun ns hns => ?_)
        have hsum := ((mem_posComps_iff s ns).mp hns).2
        have h := card_validLayers_le ns (freeSet D) (freeSet D) subset_rfl
        simpa [card_freeSet, hsum, d] using h
    _ = (2 : ℝ) ^ s * (((d + s).factorial : ℝ) / (d.factorial : ℝ)) *
          Real.exp ((d : ℝ) + s) * ∑ ns ∈ posComps s, poissonWeight d ns := by
        rw [mul_sum]
    _ ≤ (2 : ℝ) ^ s * (((d + s).factorial : ℝ) / (d.factorial : ℝ)) *
          Real.exp ((d : ℝ) + s) * 1 := by
        gcongr
        exact sum_poissonWeight_le_one s d
    _ = (2 : ℝ) ^ s * (((d + s).factorial : ℝ) / (d.factorial : ℝ)) * Real.exp ((d : ℝ) + s) := by
        ring

/-- Logarithmic upper bound on the number of all-gates sets of size `s` on `d = Fintype.card D + 1` inputs:
    `log |AllGates(D, s)| ≤ s log s + s log 2 + d (2 + log((s + d)/d)) + log s + 1` for `s ≥ 1`. -/
theorem allGates_count_log {D : Type} [Fintype D] {s : ℕ} (hs : 1 ≤ s)
    (hne : (univ.filter fun T : Finset (Table D) => AllGatesSet T s).Nonempty) :
    let d := Fintype.card D + 1
    Real.log ((univ.filter fun T : Finset (Table D) => AllGatesSet T s).card : ℝ) ≤
      (s : ℝ) * Real.log s + (s : ℝ) * Real.log 2 +
      (d : ℝ) * (2 + Real.log (((s : ℝ) + d) / d)) + Real.log s + 1 := by
  intro d
  have hd : 1 ≤ d := Nat.succ_pos _
  have hcard_pos : (0 : ℝ) < (univ.filter fun T : Finset (Table D) => AllGatesSet T s).card := by
    exact_mod_cast hne.card_pos
  have hfin := allGates_count_finite (D := D) s
  have hfact_id : ((d + s).factorial : ℝ) / (d.factorial : ℝ) =
      (s.factorial : ℝ) * (Nat.choose (s + d) d : ℝ) := by
    rw [div_eq_iff (by positivity)]
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d s)
    rw [Nat.add_sub_cancel] at h
    have h' : (d + s).factorial = s.factorial * Nat.choose (s + d) d * d.factorial := by
      rw [add_comm d s]; linarith
    exact_mod_cast h'
  have hch_pos : (0 : ℝ) < Nat.choose (s + d) d := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left d s)
  have hlog_le : Real.log ((univ.filter fun T : Finset (Table D) => AllGatesSet T s).card : ℝ) ≤
      Real.log ((2 : ℝ) ^ s * ((s.factorial : ℝ) * (Nat.choose (s + d) d : ℝ)) *
        Real.exp ((d : ℝ) + s)) := by
    apply Real.log_le_log hcard_pos
    simpa only [d, hfact_id] using hfin
  have hlog_expand :
      Real.log ((2 : ℝ) ^ s * ((s.factorial : ℝ) * (Nat.choose (s + d) d : ℝ)) *
        Real.exp ((d : ℝ) + s)) =
      (s : ℝ) * Real.log 2 + Real.log (s.factorial : ℝ) + Real.log (Nat.choose (s + d) d : ℝ) +
      (d : ℝ) + s := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have hstirl := log_factorial_le s hs
  have hch := log_choose_le (t := s) hd
  linarith

/-! ## Section 4: Lower Bound Construction of Monotone All-Gates Sets -/

/-! ### Section 4a: Two-Stage Polynomial Hashing for `m`-Universal Test Families -/

/-- Binary-digit polynomial over `ZMod p` for a natural number `x < 2^L`. -/
private def binPoly (p L x : ℕ) : Polynomial (ZMod p) :=
  ∑ k ∈ range L, Polynomial.C (((Nat.testBit x k).toNat : ℕ) : ZMod p) * Polynomial.X ^ k

private theorem coeff_binPoly (p L x k : ℕ) :
    (binPoly p L x).coeff k = if k < L then (((Nat.testBit x k).toNat : ℕ) : ZMod p) else 0 := by
  unfold binPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hk : k < L
  · rw [ite_eq_left hk]
    rw [sum_eq_single k]
    · simp
    · intro b _ hbk; rw [ite_eq_right (Ne.symm hbk)]
    · intro h; exact absurd (mem_range.mpr hk) h
  · rw [ite_eq_right hk]
    refine sum_eq_zero fun b hb => ?_
    have hbk : b ≠ k := by rw [mem_range] at hb; omega
    rw [ite_eq_right (Ne.symm hbk)]

private theorem natDegree_binPoly_le (p L x : ℕ) : (binPoly p L x).natDegree ≤ L := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_binPoly, ite_eq_right (by omega)]

private theorem binPoly_inj_on {p L : ℕ} (hp : 2 ≤ p) {x y : ℕ} (hx : x < 2 ^ L) (hy : y < 2 ^ L)
    (heq : binPoly p L x = binPoly p L y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < L
  · have hc := congrArg (fun P => P.coeff k) heq
    rw [coeff_binPoly, coeff_binPoly, ite_eq_left hk, ite_eq_left hk] at hc
    have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := by
      have : NeZero p := ⟨by omega⟩
      intro h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    cases hbx : x.testBit k <;> cases hby : y.testBit k
    · rfl
    · simp [hbx, hby] at hc; exact absurd hc h01
    · simp [hbx, hby] at hc; exact absurd hc.symm h01
    · rfl
  · have hge : L ≤ k := Nat.le_of_not_lt hk
    have h1 : x < 2 ^ k := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge)
    have h2 : y < 2 ^ k := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Single-stage polynomial hash separating any subset of size `≤ m` of `Fin v`. -/
private theorem exists_poly_hash {v m : ℕ} :
    ∃ p : ℕ, p.Prime ∧
      max 1 (Nat.choose m 2 * Nat.clog 2 v) < p ∧
      p ≤ 2 * max 1 (Nat.choose m 2 * Nat.clog 2 v) ∧
      ∃ h : Fin p → Fin v → Fin p,
        ∀ S : Finset (Fin v), S.card ≤ m →
          ∃ α : Fin p, Set.InjOn (h α) (S : Set (Fin v)) := by
  let M := max 1 (Nat.choose m 2 * Nat.clog 2 v)
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp2 : 2 ≤ p := hp_prime.two_le
  let L := Nat.clog 2 v
  have hv_lt : v ≤ 2 ^ L := Nat.le_pow_clog (by decide) v
  let h : Fin p → Fin v → Fin p := fun α x =>
    ⟨((binPoly p L x.val).eval (α.val : ZMod p)).val, ZMod.val_lt _⟩
  refine ⟨p, hp_prime, hp_gt, hp_le, h, ?_⟩
  intro S hScard
  -- Count bad evaluation points `α ∈ ZMod p` where two distinct elements of `S` collide.
  let badFor (e : Finset (Fin v)) : Finset (ZMod p) :=
    if he : e.card = 2 then
      let l := e.toList
      have hl : l.length = 2 := by rw [length_toList, he]
      let x := l[0]'(by omega)
      let y := l[1]'(by omega)
      (binPoly p L x.val - binPoly p L y.val).roots.toFinset
    else ∅
  have hbad_card : ∀ e ∈ S.powersetCard 2, (badFor e).card ≤ L := by
    intro e he
    have he2 : e.card = 2 := (mem_powersetCard.mp he).2
    simp only [badFor, dite_eq_left he2]
    let l := e.toList
    have hl : l.length = 2 := by rw [length_toList, he2]
    let x := l[0]'(by omega)
    let y := l[1]'(by omega)
    have hnd : l.Nodup := nodup_toList e
    have hxy : x ≠ y := by
      intro hEq
      have := (List.Nodup.getElem_inj_iff hnd).mp hEq
      omega
    have hpoly_ne : binPoly p L x.val - binPoly p L y.val ≠ 0 := by
      intro h0
      have hEq : binPoly p L x.val = binPoly p L y.val := sub_eq_zero.mp h0
      exact hxy (Fin.ext (binPoly_inj_on hp2 (lt_of_lt_of_le x.isLt hv_lt) (lt_of_lt_of_le y.isLt hv_lt) hEq))
    have hdeg : (binPoly p L x.val - binPoly p L y.val).natDegree ≤ L :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_binPoly_le p L x.val) (natDegree_binPoly_le p L y.val))
    calc (binPoly p L x.val - binPoly p L y.val).roots.toFinset.card
        ≤ (binPoly p L x.val - binPoly p L y.val).roots.card := Multiset.toFinset_card_le _
      _ ≤ (binPoly p L x.val - binPoly p L y.val).natDegree := Polynomial.card_roots' _
      _ ≤ L := hdeg
  let allBad : Finset (ZMod p) := (S.powersetCard 2).biUnion badFor
  have hallBad_lt : allBad.card < Fintype.card (ZMod p) := by
    calc allBad.card ≤ ∑ e ∈ S.powersetCard 2, (badFor e).card := card_biUnion_le
      _ ≤ ∑ _e ∈ S.powersetCard 2, L := sum_le_sum hbad_card
      _ = Nat.choose S.card 2 * L := by simp [card_powersetCard]
      _ ≤ Nat.choose m 2 * L := Nat.mul_le_mul_right L (Nat.choose_le_choose 2 hScard)
      _ ≤ M := le_max_right _ _
      _ < p := hp_gt
      _ = Fintype.card (ZMod p) := (ZMod.card p).symm
  have hgood_nonempty : (univ \ allBad).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    have : univ ⊆ allBad := sdiff_eq_empty_iff_subset.mp hemp
    have hle := card_le_card this
    rw [card_univ] at hle
    omega
  obtain ⟨αz, hαz⟩ := hgood_nonempty
  have hα_not_bad : αz ∉ allBad := (mem_sdiff.mp hαz).2
  let α : Fin p := ⟨αz.val, ZMod.val_lt αz⟩
  have hα_cast : (α.val : ZMod p) = αz := ZMod.natCast_zmod_val αz
  refine ⟨α, ?_⟩
  intro x hx y hy hxy_eq
  by_contra hne
  let e : Finset (Fin v) := {x, y}
  have he_mem : e ∈ S.powersetCard 2 := mem_powersetCard.mpr
    ⟨fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact hx; rw [mem_singleton.mp hz']; exact hy,
     card_pair hne⟩
  apply hα_not_bad
  refine mem_biUnion.mpr ⟨e, he_mem, ?_⟩
  have he2 : e.card = 2 := card_pair hne
  simp only [badFor, dite_eq_left he2, Multiset.mem_toFinset]
  let l := e.toList
  have hl : l.length = 2 := by rw [length_toList, he2]
  let a := l[0]'(by omega)
  let b := l[1]'(by omega)
  have hnd : l.Nodup := nodup_toList e
  have hab : a ≠ b := fun hEq => by have := (List.Nodup.getElem_inj_iff hnd).mp hEq; omega
  have hpoly_ne : binPoly p L a.val - binPoly p L b.val ≠ 0 := by
    intro h0
    exact hab (Fin.ext (binPoly_inj_on hp2 (lt_of_lt_of_le a.isLt hv_lt)
      (lt_of_lt_of_le b.isLt hv_lt) (sub_eq_zero.mp h0)))
  rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def, Polynomial.eval_sub]
  have ha_mem : a ∈ e := mem_toList.mp (List.getElem_mem _)
  have hb_mem : b ∈ e := mem_toList.mp (List.getElem_mem _)
  have heval_xy : (binPoly p L x.val).eval αz = (binPoly p L y.val).eval αz := by
    have hval := congrArg Fin.val hxy_eq
    simp only [h, hα_cast] at hval
    exact ZMod.val_injective p hval
  have heval_ab : (binPoly p L a.val).eval αz = (binPoly p L b.val).eval αz := by
    rcases mem_insert.mp ha_mem with hax | ha' <;> rcases mem_insert.mp hb_mem with hby | hb'
    · rw [hax, hby]
    · rw [hax, mem_singleton.mp hb']; exact heval_xy
    · rw [mem_singleton.mp ha', hby]; exact heval_xy.symm
    · rw [mem_singleton.mp ha', mem_singleton.mp hb']
  exact sub_eq_zero.mpr heval_ab

/-- Two-stage `m`-universal test family of `R ≤ 2 * q * q'^(m + 1)` rows on `v` atoms. -/
private theorem exists_universal_tests {v m : ℕ} :
    ∃ (q q' R : ℕ) (test : Fin v → Fin R → Bool),
      q ≤ 2 * max 1 (Nat.choose m 2 * Nat.clog 2 v) ∧
      q' ≤ 2 * max 1 (Nat.choose m 2 * Nat.clog 2 q) ∧
      2 ≤ q ∧ 2 ≤ q' ∧ 1 ≤ R ∧
      R ≤ 2 * q * q' ^ (m + 1) ∧
      ∀ (S : Finset (Fin v)) (_hS : S.card ≤ m) (assign : Fin v → Bool),
        ∃ ρ : Fin R, ∀ a ∈ S, test a ρ = assign a := by
  obtain ⟨q, hq_prime, _, hq_le, h₁, hh₁⟩ := exists_poly_hash (v := v) (m := m)
  have hq2 : 2 ≤ q := hq_prime.two_le
  obtain ⟨q', hq'_prime, _, hq'_le, h₂, hh₂⟩ := exists_poly_hash (v := q) (m := m)
  have hq'2 : 2 ≤ q' := hq'_prime.two_le
  let WType := {W : Finset (Fin q') // W.card ≤ m}
  let RowType := Fin q × Fin q' × WType
  let R := Fintype.card RowType
  let eRow : RowType ≃ Fin R := Fintype.equivFin RowType
  let test : Fin v → Fin R → Bool := fun a ρ =>
    let r := eRow.symm ρ
    decide (h₂ r.2.1 (h₁ r.1 a) ∈ r.2.2.val)
  have hWcard : Fintype.card WType ≤ 2 * q' ^ m := by
    let WSet : Finset (Finset (Fin q')) := (range (m + 1)).biUnion fun j => univ.powersetCard j
    have hW_eq : Fintype.card WType = WSet.card := by
      have hsub : ∀ W : Finset (Fin q'), W.card ≤ m ↔ W ∈ WSet := by
        intro W
        simp only [WSet, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
        exact ⟨fun h => ⟨W.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨j, hj, hEq⟩ => hEq ▸ Nat.lt_succ_iff.mp hj⟩
      let e : WType ≃ WSet :=
        { toFun := fun ⟨W, hW⟩ => ⟨W, (hsub W).mp hW⟩
          invFun := fun ⟨W, hW⟩ => ⟨W, (hsub W).mpr hW⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_coe]
    have hpow_sum : ∀ k, ∑ j ∈ range (k + 1), q' ^ j ≤ 2 * q' ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, pow_succ]
        have h1 : 2 * q' ^ k ≤ q' ^ k * q' := by
          calc 2 * q' ^ k = q' ^ k * 2 := mul_comm _ _
            _ ≤ q' ^ k * q' := Nat.mul_le_mul_left _ hq'2
        omega
    calc Fintype.card WType = WSet.card := hW_eq
      _ ≤ ∑ j ∈ range (m + 1), ((univ : Finset (Fin q')).powersetCard j).card := card_biUnion_le
      _ = ∑ j ∈ range (m + 1), Nat.choose q' j := by simp [card_powersetCard]
      _ ≤ ∑ j ∈ range (m + 1), q' ^ j := sum_le_sum fun j _ => by
          have := Nat.descFactorial_le_pow q' j
          rw [Nat.descFactorial_eq_factorial_mul_choose] at this
          exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)).trans this
      _ ≤ 2 * q' ^ m := hpow_sum m
  have hR_le : R ≤ 2 * q * q' ^ (m + 1) := by
    have hR_eq : R = q * (q' * Fintype.card WType) := by
      simp [R, RowType, Fintype.card_prod, Fintype.card_fin]
    rw [hR_eq, pow_succ]
    calc q * (q' * Fintype.card WType) ≤ q * (q' * (2 * q' ^ m)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hWcard)
      _ = 2 * q * (q' ^ m * q') := by ring
  have hR_pos : 1 ≤ R := by
    have : Nonempty RowType := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨∅, by simp⟩⟩⟩
    exact Fintype.card_pos
  refine ⟨q, q', R, test, hq_le, hq'_le, hq2, hq'2, hR_pos, hR_le, ?_⟩
  intro S hScard assign
  obtain ⟨α, hα⟩ := hh₁ S hScard
  let S₁ := S.image (h₁ α)
  have hS₁card : S₁.card ≤ m := card_image_le.trans hScard
  obtain ⟨β, hβ⟩ := hh₂ S₁ hS₁card
  let W : Finset (Fin q') := (S.filter fun a => assign a = true).image fun a => h₂ β (h₁ α a)
  have hWle : W.card ≤ m := (card_image_le.trans (card_filter_le _ _)).trans hScard
  let r : RowType := (α, β, ⟨W, hWle⟩)
  refine ⟨eRow r, ?_⟩
  intro a ha
  simp only [test, Equiv.symm_apply_apply, r]
  have hiff : h₂ β (h₁ α a) ∈ W ↔ assign a = true := by
    simp only [W, mem_image, mem_filter]
    constructor
    · rintro ⟨b, ⟨hbS, hba⟩, hEq⟩
      have h1 : h₁ α b = h₁ α a := hβ (mem_image_of_mem _ hbS) (mem_image_of_mem _ ha) hEq
      have h2 : b = a := hα hbS ha h1
      subst h2; exact hba
    · intro htr; exact ⟨a, ⟨ha, htr⟩, rfl⟩
  cases ha_val : assign a
  · simp [hiff, ha_val]
  · simp [hiff, ha_val]

/-! ### Section 4b: Middle-Weight Address Encoding and Monotone Atom Dictionary -/

/-- Prune duplicates and `Free` gates from a `MonoProgram`, preserving `MonoProgram`,
    `Has`, and ensuring every gate in the pruned program was in the original program. -/
private theorem prune_monoProgram {D : Type} {l : List (Table D)} (h : MonoProgram l) :
    ∃ l' : List (Table D), MonoProgram l' ∧ l'.Nodup ∧ (∀ g ∈ l', ¬ Free g) ∧
      l'.length ≤ l.length ∧ (∀ g ∈ l', g ∈ l) ∧ (∀ g, Has l.toFinset g → Has l'.toFinset g) := by
  induction h with
  | nil => exact ⟨[], .nil, List.nodup_nil, by simp, le_rfl, by simp, fun _ hg => hg⟩
  | @cons l f _ hs ih =>
    obtain ⟨l', hp', hnd', hnf', hlen', hsub', hcov'⟩ := ih
    by_cases hhas : Has l'.toFinset f
    · refine ⟨l', hp', hnd', hnf', hlen'.trans (Nat.le_succ _),
        fun g hg => List.mem_cons_of_mem _ (hsub' g hg), fun g hg => ?_⟩
      rcases hg with hfr | hmem
      · exact Or.inl hfr
      · rw [List.toFinset_cons, mem_insert] at hmem
        rcases hmem with rfl | hmem'
        · exact hhas
        · exact hcov' g (Or.inr hmem')
    · have hnotfree : ¬ Free f := fun hfr => hhas (Or.inl hfr)
      have hnotmem : f ∉ l' := fun hm => hhas (Or.inr (List.mem_toFinset.mpr hm))
      have hs' : MonoStep l'.toFinset f := by
        cases hs with
        | conj a b => exact .conj (hcov' _ a) (hcov' _ b)
        | disj a b => exact .disj (hcov' _ a) (hcov' _ b)
      refine ⟨f :: l', .cons hp' hs', List.nodup_cons.mpr ⟨hnotmem, hnd'⟩, ?_,
        Nat.succ_le_succ hlen', ?_, fun g hg => ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hm
        · exact hnotfree
        · exact hnf' g hm
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hm
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hsub' g hm)
      · rcases hg with hfr | hmem
        · exact Or.inl hfr
        · rw [List.toFinset_cons, mem_insert] at hmem
          rcases hmem with rfl | hmem'
          · exact Or.inr (List.mem_toFinset.mpr (List.mem_cons_self ..))
          · exact has_of_subset (by simp) (hcov' g (Or.inr hmem'))

/-- Bundle of a monotone atom dictionary on `d = d₀ + 2` inputs (`Fin (d₀ + 1)` plus guard bit). -/
private structure AtomDict (d₀ n₀ m : ℕ) where
  atoms : Fin n₀ → Table (Fin (d₀ + 1))
  dictProg : List (Table (Fin (d₀ + 1)))
  prog_mono : MonoProgram dictProg
  prog_nodup : dictProg.Nodup
  prog_nonfree : ∀ g ∈ dictProg, ¬ Free g
  atoms_mem : ∀ a : Fin n₀, atoms a ∈ dictProg.toFinset
  atoms_inj : Function.Injective atoms
  /-- Every atom vanishes when both `z₀` (guard) and `z₁` (bit 0) are off. -/
  atom_vanish_both : ∀ a : Fin n₀, ∀ r : Finset (Fin (d₀ + 1)), (0 : Fin (d₀ + 1)) ∉ r → ¬ atoms a false r
  /-- Every atom vanishes on `∅` (even with `z₀ = true`) and on `{0}` (with `z₀ = false`). -/
  atom_false_empty : ∀ a : Fin n₀, ¬ atoms a true ∅
  atom_false_zero : ∀ a : Fin n₀, ¬ atoms a false {0}
  /-- Every proper intermediate in `dictProg` (not an atom) vanishes either whenever `z₀ = false`
      or whenever `z₁ = false` (`0 ∉ r`). -/
  proper_vanish : ∀ g ∈ dictProg.toFinset, (∀ a : Fin n₀, g ≠ atoms a) →
    (∀ r, ¬ g false r) ∨ (∀ b r, (0 : Fin (d₀ + 1)) ∉ r → ¬ g b r)
  /-- `m`-universality with `z₀ = true, z₁ = false` (`0 ∉ r`). -/
  univ_z0 : ∀ (S : Finset (Fin n₀)), S.card ≤ m → ∀ assign : Fin n₀ → Bool,
    ∃ r : Finset (Fin (d₀ + 1)), (0 : Fin (d₀ + 1)) ∉ r ∧
      ∀ a ∈ S, atoms a true r ↔ assign a = true
  /-- `m`-universality with `z₀ = false, z₁ = true` (`0 ∈ r`). -/
  univ_z1 : ∀ (S : Finset (Fin n₀)), S.card ≤ m → ∀ assign : Fin n₀ → Bool,
    ∃ r : Finset (Fin (d₀ + 1)), (0 : Fin (d₀ + 1)) ∈ r ∧
      ∀ a ∈ S, atoms a false r ↔ assign a = true

/-- Helper: build a conjunction of a base table `base` with `mono {i}` for all `i ∈ s`,
    keeping every added gate implying `base`. -/
private theorem build_conj_chain {D : Type} (base : Table D) (s : Finset D)
    (l : List (Table D)) (hl : MonoProgram l) (hbase : Has l.toFinset base) :
    ∃ l' : List (Table D), MonoProgram l' ∧
      l'.length ≤ l.length + s.card ∧
      (∀ g ∈ l, g ∈ l') ∧
      Has l'.toFinset (both base (mono s)) ∧
      (∀ g ∈ l', g ∉ l → ∀ b r, g b r → base b r) := by
  induction s using Finset.induction_on generalizing l with
  | empty =>
    have heq : both base (mono ∅) = base := by funext b r; simp [both, mono]
    exact ⟨l, hl, by simp, fun _ h => h, heq.symm ▸ hbase, fun _ h₁ h₂ => absurd h₁ h₂⟩
  | @insert i s hi ih =>
    obtain ⟨l₁, hl₁, hlen₁, hsub₁, hhas₁, himp₁⟩ := ih l hl hbase
    have hstep : MonoStep l₁.toFinset (both (both base (mono s)) (mono {i})) :=
      .conj hhas₁ (Or.inl (Or.inr ⟨i, rfl⟩))
    have heq : both (both base (mono s)) (mono {i}) = both base (mono (insert i s)) := by
      funext b r; simp [both, mono, insert_subset_iff, and_assoc, and_comm]
    rw [heq] at hstep
    refine ⟨both base (mono (insert i s)) :: l₁, .cons hl₁ hstep,
      by rw [List.length_cons, card_insert_of_notMem hi]; omega,
      fun g hg => List.mem_cons_of_mem _ (hsub₁ g hg),
      Or.inr (List.mem_toFinset.mpr (List.mem_cons_self ..)), ?_⟩
    intro g hg hnl b r hgr
    rcases List.mem_cons.mp hg with rfl | hg₁
    · exact hgr.1
    · exact himp₁ g hg₁ hnl b r hgr

/-- Helper: build the disjunction over a nonempty list `ts` of tables already in `Has l.toFinset`,
    keeping every added gate implying `P`. -/
private theorem build_disj_list {D : Type} (P : Table D) (ts : List (Table D)) (hts : ts ≠ [])
    (l : List (Table D)) (hl : MonoProgram l)
    (ht_has : ∀ t ∈ ts, Has l.toFinset t)
    (ht_imp : ∀ t ∈ ts, ∀ b r, t b r → P b r) :
    ∃ l' : List (Table D), MonoProgram l' ∧
      l'.length ≤ l.length + ts.length ∧
      (∀ g ∈ l, g ∈ l') ∧
      Has l'.toFinset (fun b r => ∃ t ∈ ts, t b r) ∧
      (∀ g ∈ l', g ∉ l → ∀ b r, g b r → P b r) := by
  induction ts generalizing l with
  | nil => exact absurd rfl hts
  | cons t rest ih =>
    cases rest with
    | nil =>
      have heq : (fun b r => ∃ x ∈ [t], x b r) = t := by funext b r; simp
      exact ⟨l, hl, by simp, fun _ h => h, heq.symm ▸ ht_has t (List.mem_cons_self ..),
        fun _ h₁ h₂ => absurd h₁ h₂⟩
    | cons t₂ rest₂ =>
      obtain ⟨l₁, hl₁, hlen₁, hsub₁, hhas₁, himp₁⟩ :=
        ih (by simp) l hl (fun x hx => ht_has x (List.mem_cons_of_mem _ hx))
          (fun x hx => ht_imp x (List.mem_cons_of_mem _ hx))
      have ht_has₁ : Has l₁.toFinset t :=
        has_of_subset (fun g hg => List.mem_toFinset.mpr (hsub₁ g (List.mem_toFinset.mp hg)))
          (ht_has t (List.mem_cons_self ..))
      have hstep : MonoStep l₁.toFinset (either t (fun b r => ∃ x ∈ t₂ :: rest₂, x b r)) :=
        .disj ht_has₁ hhas₁
      have heq : either t (fun b r => ∃ x ∈ t₂ :: rest₂, x b r) =
          (fun b r => ∃ x ∈ t :: t₂ :: rest₂, x b r) := by
        funext b r; simp [either]
      rw [heq] at hstep
      refine ⟨(fun b r => ∃ x ∈ t :: t₂ :: rest₂, x b r) :: l₁, .cons hl₁ hstep,
        by rw [List.length_cons, List.length_cons]; omega,
        fun g hg => List.mem_cons_of_mem _ (hsub₁ g hg),
        Or.inr (List.mem_toFinset.mpr (List.mem_cons_self ..)), ?_⟩
      intro g hg hnl b r hgr
      rcases List.mem_cons.mp hg with rfl | hg₁
      · rcases hgr with ⟨x, hx, hxr⟩
        exact ht_imp x hx b r hxr
      · exact himp₁ g hg₁ hnl b r hgr

/-- Construct an `AtomDict d₀ n₀ m` of dictionary size `A ≤ 2 * n₀ * R * (d₀ + 2)` from
    any `m`-universal test matrix of `R` rows, provided `2 ≤ n₀`, `2 ≤ m`, `2 ≤ d₀`,
    and `R ≤ Nat.choose d₀ (d₀ / 2)`. -/
private theorem exists_atom_dict {d₀ n₀ m R : ℕ} (hd₀ : 2 ≤ d₀) (hm : 2 ≤ m)
    (hR_le : R ≤ Nat.choose d₀ (d₀ / 2))
    (test : Fin n₀ → Fin R → Bool)
    (huniv : ∀ (S : Finset (Fin n₀)), S.card ≤ m → ∀ assign : Fin n₀ → Bool,
      ∃ ρ : Fin R, ∀ a ∈ S, test a ρ = assign a) :
    ∃ dict : AtomDict d₀ n₀ m, dict.dictProg.length ≤ 2 * n₀ * R * (d₀ + 2) := by
  -- Choose `R` distinct middle-weight subsets of `Fin d₀`
  let MW := (univ : Finset (Fin d₀)).powersetCard (d₀ / 2)
  have hMW_card : R ≤ MW.card := by
    simpa [MW, card_powersetCard] using hR_le
  obtain ⟨addrEmb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin R) (β := MW)
    (by simpa [Fintype.card_coe] using hMW_card)
  let addrSet (ρ : Fin R) : Finset (Fin (d₀ + 1)) := (addrEmb ρ).val.image Fin.succ
  have haddr_card : ∀ ρ, (addrSet ρ).card = d₀ / 2 := fun ρ => by
    rw [card_image_of_injective _ (Fin.succ_injective d₀), (mem_powersetCard.mp (addrEmb ρ).property).2]
  have haddr_zero : ∀ ρ, (0 : Fin (d₀ + 1)) ∉ addrSet ρ := by
    intro ρ h0
    obtain ⟨k, _, hk⟩ := mem_image.mp h0
    exact Fin.succ_ne_zero k hk
  have haddr_nonempty : ∀ ρ, (addrSet ρ).Nonempty := fun ρ =>
    card_pos.mp (by rw [haddr_card ρ]; omega)
  have haddr_incomp : ∀ ρ₁ ρ₂, addrSet ρ₁ ⊆ addrSet ρ₂ → ρ₁ = ρ₂ := by
    intro ρ₁ ρ₂ hsub
    have heq : addrSet ρ₁ = addrSet ρ₂ :=
      eq_of_subset_of_card_le hsub (by rw [haddr_card, haddr_card])
    have heq' : (addrEmb ρ₁).val = (addrEmb ρ₂).val := by
      ext k
      have hk : k.succ ∈ addrSet ρ₁ ↔ k.succ ∈ addrSet ρ₂ := by rw [heq]
      simpa [addrSet, Fin.succ_injective d₀ |>.eq_iff] using hk
    exact addrEmb.injective (Subtype.ext heq')
  let term0 (ρ : Fin R) : Table (Fin (d₀ + 1)) := both (guard _) (mono (addrSet ρ))
  let term1 (ρ : Fin R) : Table (Fin (d₀ + 1)) := both (mono {0}) (mono (addrSet ρ))
  let side0 (a : Fin n₀) : Table (Fin (d₀ + 1)) := fun b r => ∃ ρ : Fin R, test a ρ = true ∧ term0 ρ b r
  let side1 (a : Fin n₀) : Table (Fin (d₀ + 1)) := fun b r => ∃ ρ : Fin R, test a ρ = true ∧ term1 ρ b r
  let atoms (a : Fin n₀) : Table (Fin (d₀ + 1)) := either (side0 a) (side1 a)
  -- Evaluation on test rows
  have heval_z0 : ∀ a ρ, atoms a true (addrSet ρ) ↔ test a ρ = true := by
    intro a ρ
    constructor
    · rintro (⟨ρ', htest, _, hsub⟩ | ⟨ρ', _, h0, _⟩)
      · have : ρ' = ρ := haddr_incomp ρ' ρ hsub
        rwa [← this]
      · exfalso; exact haddr_zero ρ (h0 (mem_singleton_self 0))
    · intro htest
      exact Or.inl ⟨ρ, htest, rfl, subset_rfl⟩
  have heval_z1 : ∀ a ρ, atoms a false (insert 0 (addrSet ρ)) ↔ test a ρ = true := by
    intro a ρ
    constructor
    · rintro (⟨_, _, hb, _⟩ | ⟨ρ', htest, _, hsub⟩)
      · simp [guard] at hb
      · have hsub' : addrSet ρ' ⊆ addrSet ρ := by
          intro x hx
          rcases mem_insert.mp (hsub hx) with rfl | hx'
          · exact absurd hx (haddr_zero ρ')
          · exact hx'
        have : ρ' = ρ := haddr_incomp ρ' ρ hsub'
        rwa [← this]
    · intro htest
      exact Or.inr ⟨ρ, htest, singleton_subset_iff.mpr (mem_insert_self 0 _), subset_insert 0 _⟩
  -- Build the monotone program computing all `n₀` atoms
  have hbuild_one : ∀ (a : Fin n₀) (l : List (Table (Fin (d₀ + 1)))), MonoProgram l →
      ∃ l' : List (Table (Fin (d₀ + 1))), MonoProgram l' ∧
        l'.length ≤ l.length + 2 * R * (d₀ + 2) ∧
        (∀ g ∈ l, g ∈ l') ∧
        Has l'.toFinset (atoms a) ∧
        (∀ g ∈ l', g ∉ l → g = atoms a ∨ (∀ r, ¬ g false r) ∨ (∀ b r, (0 : Fin (d₀ + 1)) ∉ r → ¬ g b r)) := by
    intro a l hl
    -- Collect accepting rows of `a`
    let acc : List (Fin R) := (univ.filter fun ρ : Fin R => test a ρ = true).toList
    have hacc_ne : acc ≠ [] := by
      obtain ⟨ρ, hρ⟩ := huniv {a} (by simp; omega) (fun _ => true)
      have hmem : ρ ∈ univ.filter fun ρ : Fin R => test a ρ = true :=
        mem_filter.mpr ⟨mem_univ _, hρ a (mem_singleton_self a)⟩
      intro hemp
      have := mem_toList.mpr hmem
      change ρ ∈ acc at this
      rw [hemp] at this; simp at this
    have hacc_len : acc.length ≤ R := by
      rw [length_toList]; exact (card_filter_le _ _).trans (by simp)
    -- Step 1: build `term0 ρ` for all `ρ ∈ acc`
    have hterms0 : ∀ (rs : List (Fin R)) (l₀ : List (Table (Fin (d₀ + 1)))), MonoProgram l₀ →
        ∃ l₁, MonoProgram l₁ ∧ l₁.length ≤ l₀.length + rs.length * (d₀ / 2) ∧
          (∀ g ∈ l₀, g ∈ l₁) ∧
          (∀ ρ ∈ rs, Has l₁.toFinset (term0 ρ)) ∧
          (∀ g ∈ l₁, g ∉ l₀ → ∀ r, ¬ g false r) := by
      intro rs
      induction rs with
      | nil => intro l₀ hl₀; exact ⟨l₀, hl₀, by simp, fun _ h => h, by simp, fun _ h₁ h₂ => absurd h₁ h₂⟩
      | cons ρ rest ih =>
        intro l₀ hl₀
        obtain ⟨l₁, hl₁, hlen₁, hsub₁, hhas₁, himp₁⟩ := ih l₀ hl₀
        obtain ⟨l₂, hl₂, hlen₂, hsub₂, hhas₂, himp₂⟩ :=
          build_conj_chain (guard (Fin (d₀ + 1))) (addrSet ρ) l₁ hl₁ (Or.inl (Or.inl rfl))
        refine ⟨l₂, hl₂, by rw [haddr_card ρ] at hlen₂; rw [List.length_cons]; nlinarith,
          fun g hg => hsub₂ g (hsub₁ g hg), ?_, ?_⟩
        · intro ρ' hρ'
          rcases List.mem_cons.mp hρ' with rfl | hρ''
          · exact hhas₂
          · exact has_of_subset (fun g hg => List.mem_toFinset.mpr (hsub₂ g (List.mem_toFinset.mp hg)))
              (hhas₁ ρ' hρ'')
        · intro g hg hnl₀ r hgfalse
          by_cases hg₁ : g ∈ l₁
          · exact himp₁ g hg₁ hnl₀ r hgfalse
          · have := himp₂ g hg hg₁ false r hgfalse; simp [guard] at this
    -- Step 2: build `term1 ρ` for all `ρ ∈ acc`
    have hterms1 : ∀ (rs : List (Fin R)) (l₀ : List (Table (Fin (d₀ + 1)))), MonoProgram l₀ →
        ∃ l₁, MonoProgram l₁ ∧ l₁.length ≤ l₀.length + rs.length * (d₀ / 2) ∧
          (∀ g ∈ l₀, g ∈ l₁) ∧
          (∀ ρ ∈ rs, Has l₁.toFinset (term1 ρ)) ∧
          (∀ g ∈ l₁, g ∉ l₀ → ∀ b r, (0 : Fin (d₀ + 1)) ∉ r → ¬ g b r) := by
      intro rs
      induction rs with
      | nil => intro l₀ hl₀; exact ⟨l₀, hl₀, by simp, fun _ h => h, by simp, fun _ h₁ h₂ => absurd h₁ h₂⟩
      | cons ρ rest ih =>
        intro l₀ hl₀
        obtain ⟨l₁, hl₁, hlen₁, hsub₁, hhas₁, himp₁⟩ := ih l₀ hl₀
        obtain ⟨l₂, hl₂, hlen₂, hsub₂, hhas₂, himp₂⟩ :=
          build_conj_chain (mono ({0} : Finset (Fin (d₀ + 1)))) (addrSet ρ) l₁ hl₁ (Or.inl (Or.inr ⟨0, rfl⟩))
        refine ⟨l₂, hl₂, by rw [haddr_card ρ] at hlen₂; rw [List.length_cons]; nlinarith,
          fun g hg => hsub₂ g (hsub₁ g hg), ?_, ?_⟩
        · intro ρ' hρ'
          rcases List.mem_cons.mp hρ' with rfl | hρ''
          · exact hhas₂
          · exact has_of_subset (fun g hg => List.mem_toFinset.mpr (hsub₂ g (List.mem_toFinset.mp hg)))
              (hhas₁ ρ' hρ'')
        · intro g hg hnl₀ b r h0 hgr
          by_cases hg₁ : g ∈ l₁
          · exact himp₁ g hg₁ hnl₀ b r h0 hgr
          · exact h0 (himp₂ g hg hg₁ b r hgr (mem_singleton_self 0))
    obtain ⟨l₁, hl₁, hlen₁, hsub₁, hhas₁, himp₁⟩ := hterms0 acc l hl
    obtain ⟨l₂, hl₂, hlen₂, hsub₂, hhas₂, himp₂⟩ :=
      build_disj_list (guard (Fin (d₀ + 1))) (acc.map term0) (by simp [hacc_ne]) l₁ hl₁
        (fun t ht => by obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ht; exact hhas₁ ρ hρ)
        (fun t ht b r htr => by obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp ht; exact htr.1)
    have hside0_eq : (fun b r => ∃ t ∈ acc.map term0, t b r) = side0 a := by
      funext b r; apply propext
      simp only [List.mem_map, side0, acc, mem_toList, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨ρ, hρ, rfl⟩, h⟩ => ⟨ρ, hρ, h⟩, fun ⟨ρ, hρ, h⟩ => ⟨term0 ρ, ⟨ρ, hρ, rfl⟩, h⟩⟩
    rw [hside0_eq] at hhas₂
    obtain ⟨l₃, hl₃, hlen₃, hsub₃, hhas₃, himp₃⟩ := hterms1 acc l₂ hl₂
    obtain ⟨l₄, hl₄, hlen₄, hsub₄, hhas₄, himp₄⟩ :=
      build_disj_list (mono ({0} : Finset (Fin (d₀ + 1)))) (acc.map term1) (by simp [hacc_ne]) l₃ hl₃
        (fun t ht => by obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ht; exact hhas₃ ρ hρ)
        (fun t ht b r htr => by obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp ht; exact htr.1)
    have hside1_eq : (fun b r => ∃ t ∈ acc.map term1, t b r) = side1 a := by
      funext b r; apply propext
      simp only [List.mem_map, side1, acc, mem_toList, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨ρ, hρ, rfl⟩, h⟩ => ⟨ρ, hρ, h⟩, fun ⟨ρ, hρ, h⟩ => ⟨term1 ρ, ⟨ρ, hρ, rfl⟩, h⟩⟩
    rw [hside1_eq] at hhas₄
    have hside0_in4 : Has l₄.toFinset (side0 a) :=
      has_of_subset (fun g hg => List.mem_toFinset.mpr (hsub₄ g (hsub₃ g (List.mem_toFinset.mp hg)))) hhas₂
    have hstep_atom : MonoStep l₄.toFinset (atoms a) := .disj hside0_in4 hhas₄
    have hRpos : 1 ≤ R := by
      have : 0 < acc.length := List.length_pos_of_ne_nil hacc_ne
      omega
    refine ⟨atoms a :: l₄, .cons hl₄ hstep_atom, ?_,
      fun g hg => List.mem_cons_of_mem _ (hsub₄ g (hsub₃ g (hsub₂ g (hsub₁ g hg)))),
      Or.inr (List.mem_toFinset.mpr (List.mem_cons_self ..)), ?_⟩
    · rw [List.length_cons]
      simp only [List.length_map] at hlen₂ hlen₄
      have hdiv : d₀ / 2 ≤ d₀ := Nat.div_le_self d₀ 2
      have hmul : acc.length * (d₀ / 2) ≤ R * d₀ := Nat.mul_le_mul hacc_len hdiv
      nlinarith
    · intro g hg hnl
      rcases List.mem_cons.mp hg with rfl | hg₄
      · exact Or.inl rfl
      · by_cases hg₃ : g ∈ l₃
        · by_cases hg₂ : g ∈ l₂
          · by_cases hg₁ : g ∈ l₁
            · exact Or.inr (Or.inl (himp₁ g hg₁ hnl))
            · exact Or.inr (Or.inl fun r hgr => by have := himp₂ g hg₂ hg₁ false r hgr; simp [guard] at this)
          · exact Or.inr (Or.inr (himp₃ g hg₃ hg₂))
        · exact Or.inr (Or.inr fun b r h0 hgr => h0 (himp₄ g hg₄ hg₃ b r hgr (mem_singleton_self 0)))
  -- Iterate `hbuild_one` over all `n₀` atoms
  have hbuild_all : ∀ k ≤ n₀, ∃ l : List (Table (Fin (d₀ + 1))), MonoProgram l ∧
      l.length ≤ k * (2 * R * (d₀ + 2)) ∧
      (∀ a : Fin n₀, a.val < k → Has l.toFinset (atoms a)) ∧
      (∀ g ∈ l, (∃ a : Fin n₀, g = atoms a) ∨ (∀ r, ¬ g false r) ∨
        (∀ b r, (0 : Fin (d₀ + 1)) ∉ r → ¬ g b r)) := by
    intro k hk
    induction k with
    | zero => exact ⟨[], .nil, by simp, fun a ha => by omega, by simp⟩
    | succ k ih =>
      obtain ⟨l, hl, hlen, hhas, hprop⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨l', hl', hlen', hsub', hhas_k, hprop'⟩ := hbuild_one ⟨k, hk⟩ l hl
      refine ⟨l', hl', by nlinarith, ?_, ?_⟩
      · intro a ha
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · exact has_of_subset (fun g hg => List.mem_toFinset.mpr (hsub' g (List.mem_toFinset.mp hg))) (hhas a hlt)
        · have : a = ⟨k, hk⟩ := Fin.ext heq; subst this; exact hhas_k
      · intro g hg
        by_cases hgl : g ∈ l
        · exact hprop g hgl
        · rcases hprop' g hg hgl with rfl | h1 | h2
          · exact Or.inl ⟨⟨k, hk⟩, rfl⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
  obtain ⟨l₀, hl₀, hlen₀, hhas₀, hprop₀⟩ := hbuild_all n₀ le_rfl
  obtain ⟨l, hl, hnd, hnf, hlen_le, hl_sub, hcov⟩ := prune_monoProgram hl₀
  -- Verify atom properties
  have hatom_vanish_both : ∀ a r, (0 : Fin (d₀ + 1)) ∉ r → ¬ atoms a false r := by
    intro a r h0 h
    rcases h with ⟨_, _, hb, _⟩ | ⟨_, _, h0', _⟩
    · simp [guard] at hb
    · exact h0 (h0' (mem_singleton_self 0))
  have hatom_false_empty : ∀ a, ¬ atoms a true ∅ := by
    intro a h
    rcases h with ⟨ρ, _, _, hsub⟩ | ⟨_, _, h0, _⟩
    · obtain ⟨x, hx⟩ := haddr_nonempty ρ
      exact notMem_empty x (hsub hx)
    · exact notMem_empty 0 (h0 (mem_singleton_self 0))
  have hatom_false_zero : ∀ a, ¬ atoms a false {0} := by
    intro a h
    rcases h with ⟨_, _, hb, _⟩ | ⟨ρ, _, _, hsub⟩
    · simp [guard] at hb
    · obtain ⟨x, hx⟩ := haddr_nonempty ρ
      have hx0 : x = 0 := mem_singleton.mp (hsub hx)
      exact haddr_zero ρ (hx0 ▸ hx)
  have hatom_nonfree : ∀ a, ¬ Free (atoms a) := by
    intro a hfr
    rcases hfr with heq | ⟨i, heq⟩
    · exact hatom_false_empty a (heq ▸ (rfl : guard _ true ∅))
    · by_cases hi0 : i = 0
      · subst hi0; exact hatom_false_zero a (heq ▸ subset_rfl)
      · exact hatom_vanish_both a {i} (by simp [Ne.symm hi0]) (heq ▸ subset_rfl)
  have hatom_mem : ∀ a, atoms a ∈ l.toFinset := fun a =>
    (hcov (atoms a) (hhas₀ a a.isLt)).resolve_left (hatom_nonfree a)
  have hatom_inj : Function.Injective atoms := by
    intro a₁ a₂ heq
    by_contra hne
    obtain ⟨ρ, hρ⟩ := huniv {a₁, a₂} (by rw [card_pair hne]; exact hm) (fun x => decide (x = a₁))
    have h1 : atoms a₁ true (addrSet ρ) := (heval_z0 a₁ ρ).mpr (by simpa using hρ a₁ (mem_insert_self ..))
    have h2 : ¬ atoms a₂ true (addrSet ρ) := by
      rw [heval_z0 a₂ ρ, hρ a₂ (mem_insert_of_mem (mem_singleton_self a₂))]
      simp [Ne.symm hne]
    exact h2 (heq ▸ h1)
  have huniv_z0 : ∀ (S : Finset (Fin n₀)), S.card ≤ m → ∀ assign : Fin n₀ → Bool,
      ∃ r : Finset (Fin (d₀ + 1)), (0 : Fin (d₀ + 1)) ∉ r ∧ ∀ a ∈ S, atoms a true r ↔ assign a = true := by
    intro S hS assign
    obtain ⟨ρ, hρ⟩ := huniv S hS assign
    exact ⟨addrSet ρ, haddr_zero ρ, fun a ha => by rw [heval_z0 a ρ, hρ a ha]⟩
  have huniv_z1 : ∀ (S : Finset (Fin n₀)), S.card ≤ m → ∀ assign : Fin n₀ → Bool,
      ∃ r : Finset (Fin (d₀ + 1)), (0 : Fin (d₀ + 1)) ∈ r ∧ ∀ a ∈ S, atoms a false r ↔ assign a = true := by
    intro S hS assign
    obtain ⟨ρ, hρ⟩ := huniv S hS assign
    exact ⟨insert 0 (addrSet ρ), mem_insert_self 0 _, fun a ha => by rw [heval_z1 a ρ, hρ a ha]⟩
  have hproper : ∀ g ∈ l.toFinset, (∀ a : Fin n₀, g ≠ atoms a) →
      (∀ r, ¬ g false r) ∨ (∀ b r, (0 : Fin (d₀ + 1)) ∉ r → ¬ g b r) := by
    intro g hg hna
    rcases hprop₀ g (hl_sub g (List.mem_toFinset.mp hg)) with ⟨a, rfl⟩ | h1 | h2
    · exact absurd rfl (hna a)
    · exact Or.inl h1
    · exact Or.inr h2
  refine ⟨⟨atoms, l, hl, hnd, hnf, hatom_mem, hatom_inj, hatom_vanish_both,
    hatom_false_empty, hatom_false_zero, hproper, huniv_z0, huniv_z1⟩, ?_⟩
  calc l.length ≤ l₀.length := hlen_le
    _ ≤ n₀ * (2 * R * (d₀ + 2)) := hlen₀
    _ = 2 * n₀ * R * (d₀ + 2) := by ring

/-! ### Section 4c: Layered Read-Once DAG Construction and Unordered Recovery -/

/-- A formal read-once monotone formula over `n₀` atoms. -/
private inductive ReadOnce (n₀ : ℕ) where
  | atom (a : Fin n₀)
  | gate (isOr : Bool) (l r : ReadOnce n₀)
  deriving DecidableEq

private def ReadOnce.supp {n₀ : ℕ} : ReadOnce n₀ → Finset (Fin n₀)
  | .atom a => {a}
  | .gate _ l r => l.supp ∪ r.supp

private def ReadOnce.Valid {n₀ : ℕ} : ReadOnce n₀ → Prop
  | .atom _ => True
  | .gate _ l r => l.Valid ∧ r.Valid ∧ Disjoint l.supp r.supp

private def ReadOnce.eval {n₀ : ℕ} (assign : Fin n₀ → Bool) : ReadOnce n₀ → Bool
  | .atom a => assign a
  | .gate false l r => l.eval assign && r.eval assign
  | .gate true l r => l.eval assign || r.eval assign

private def ReadOnce.table {D : Type} {n₀ : ℕ} (atoms : Fin n₀ → Table D) : ReadOnce n₀ → Table D
  | .atom a => atoms a
  | .gate false l r => both (l.table atoms) (r.table atoms)
  | .gate true l r => either (l.table atoms) (r.table atoms)

private theorem ReadOnce.supp_nonempty {n₀ : ℕ} (φ : ReadOnce n₀) : φ.supp.Nonempty := by
  induction φ with
  | atom a => exact ⟨a, mem_singleton_self a⟩
  | gate _ l _ ihl _ => exact ihl.mono subset_union_left

private theorem ReadOnce.eval_congr {n₀ : ℕ} (φ : ReadOnce n₀) {x y : Fin n₀ → Bool}
    (h : ∀ a ∈ φ.supp, x a = y a) : φ.eval x = φ.eval y := by
  induction φ with
  | atom a => exact h a (mem_singleton_self a)
  | gate isOr l r ihl ihr =>
    have hl := ihl fun a ha => h a (mem_union_left _ ha)
    have hr := ihr fun a ha => h a (mem_union_right _ ha)
    cases isOr <;> simp [eval, hl, hr]

private theorem ReadOnce.eval_const_true {n₀ : ℕ} (φ : ReadOnce n₀) :
    φ.eval (fun _ => true) = true := by
  induction φ with
  | atom _ => rfl
  | gate isOr l r ihl ihr => cases isOr <;> simp [eval, ihl, ihr]

private theorem ReadOnce.eval_const_false {n₀ : ℕ} (φ : ReadOnce n₀) :
    φ.eval (fun _ => false) = false := by
  induction φ with
  | atom _ => rfl
  | gate isOr l r ihl ihr => cases isOr <;> simp [eval, ihl, ihr]

private theorem ReadOnce.table_iff_eval {D : Type} {n₀ : ℕ} (atoms : Fin n₀ → Table D)
    (φ : ReadOnce n₀) (assign : Fin n₀ → Bool) (b : Bool) (r : Finset D)
    (h : ∀ a ∈ φ.supp, atoms a b r ↔ assign a = true) :
    φ.table atoms b r ↔ φ.eval assign = true := by
  induction φ with
  | atom a => exact h a (mem_singleton_self a)
  | gate isOr l r' ihl ihr =>
    have hl := ihl fun a ha => h a (mem_union_left _ ha)
    have hr := ihr fun a ha => h a (mem_union_right _ ha)
    cases isOr
    · simp only [table, both, eval, Bool.and_eq_true, hl, hr]
    · simp only [table, either, eval, Bool.or_eq_true, hl, hr]

/-- Every atom in the support of a valid read-once formula is essential. -/
private theorem ReadOnce.essential {n₀ : ℕ} {φ : ReadOnce n₀} (hφ : φ.Valid)
    {a : Fin n₀} (ha : a ∈ φ.supp) :
    ∃ assign : Fin n₀ → Bool,
      φ.eval (Function.update assign a true) = true ∧
      φ.eval (Function.update assign a false) = false := by
  induction φ with
  | atom a' =>
    have hEq : a = a' := mem_singleton.mp ha
    subst hEq
    exact ⟨fun _ => false, by simp [eval], by simp [eval]⟩
  | gate isOr l r ihl ihr =>
    obtain ⟨hlV, hrV, hdisj⟩ := hφ
    rcases mem_union.mp ha with haL | haR
    · obtain ⟨x, hxt, hxf⟩ := ihl hlV haL
      let c : Bool := !isOr
      let y : Fin n₀ → Bool := fun k => if k ∈ l.supp then x k else c
      have ha_notR : a ∉ r.supp := disjoint_left.mp hdisj haL
      have hL_t : l.eval (Function.update y a true) = true := by
        rw [l.eval_congr (y := Function.update x a true)]
        · exact hxt
        · intro k hk
          by_cases hka : k = a
          · subst hka; simp
          · simp [y, hka, hk]
      have hL_f : l.eval (Function.update y a false) = false := by
        rw [l.eval_congr (y := Function.update x a false)]
        · exact hxf
        · intro k hk
          by_cases hka : k = a
          · subst hka; simp
          · simp [y, hka, hk]
      have hR_c : ∀ v : Bool, r.eval (Function.update y a v) = c := by
        intro v
        rw [r.eval_congr (y := fun _ => c)]
        · cases isOr
          · exact r.eval_const_true
          · exact r.eval_const_false
        · intro k hk
          have hka : k ≠ a := fun h => ha_notR (h ▸ hk)
          have hkL : k ∉ l.supp := disjoint_right.mp hdisj hk
          simp [y, hka, hkL]
      refine ⟨y, ?_, ?_⟩ <;> cases isOr <;> simp [eval, hL_t, hL_f, hR_c, c]
    · obtain ⟨x, hxt, hxf⟩ := ihr hrV haR
      let c : Bool := !isOr
      let y : Fin n₀ → Bool := fun k => if k ∈ r.supp then x k else c
      have ha_notL : a ∉ l.supp := disjoint_right.mp hdisj haR
      have hR_t : r.eval (Function.update y a true) = true := by
        rw [r.eval_congr (y := Function.update x a true)]
        · exact hxt
        · intro k hk
          by_cases hka : k = a
          · subst hka; simp
          · simp [y, hka, hk]
      have hR_f : r.eval (Function.update y a false) = false := by
        rw [r.eval_congr (y := Function.update x a false)]
        · exact hxf
        · intro k hk
          by_cases hka : k = a
          · subst hka; simp
          · simp [y, hka, hk]
      have hL_c : ∀ v : Bool, l.eval (Function.update y a v) = c := by
        intro v
        rw [l.eval_congr (y := fun _ => c)]
        · cases isOr
          · exact l.eval_const_true
          · exact l.eval_const_false
        · intro k hk
          have hka : k ≠ a := fun h => ha_notL (h ▸ hk)
          have hkR : k ∉ r.supp := disjoint_left.mp hdisj hk
          simp [y, hka, hkR]
      refine ⟨y, ?_, ?_⟩ <;> cases isOr <;> simp [eval, hR_t, hR_f, hL_c, c]

/-- Under a `2K`-universal `AtomDict`, the truth table of a valid read-once formula of support size `≤ K`
    uniquely determines its support. -/
private theorem ReadOnce.table_eq_implies_supp_eq {d₀ n₀ K : ℕ} (dict : AtomDict d₀ n₀ (2 * K))
    {φ₁ φ₂ : ReadOnce n₀} (h₁ : φ₁.Valid) (h₂ : φ₂.Valid)
    (hc₁ : φ₁.supp.card ≤ K) (hc₂ : φ₂.supp.card ≤ K)
    (heq : φ₁.table dict.atoms = φ₂.table dict.atoms) : φ₁.supp = φ₂.supp := by
  have hsub : ∀ {ψ₁ ψ₂ : ReadOnce n₀}, ψ₁.Valid → ψ₁.supp.card ≤ K → ψ₂.supp.card ≤ K →
      ψ₁.table dict.atoms = ψ₂.table dict.atoms → ψ₁.supp ⊆ ψ₂.supp := by
    intro ψ₁ ψ₂ hψ₁ hcs₁ hcs₂ hteq a ha₁
    by_contra ha₂
    obtain ⟨x, hxt, hxf⟩ := ψ₁.essential hψ₁ ha₁
    have hucard : (ψ₁.supp ∪ ψ₂.supp).card ≤ 2 * K :=
      (card_union_le _ _).trans (by omega)
    obtain ⟨rT, _, hrT⟩ := dict.univ_z0 (ψ₁.supp ∪ ψ₂.supp) hucard (Function.update x a true)
    obtain ⟨rF, _, hrF⟩ := dict.univ_z0 (ψ₁.supp ∪ ψ₂.supp) hucard (Function.update x a false)
    have hψ₁T : ψ₁.table dict.atoms true rT :=
      (ψ₁.table_iff_eval dict.atoms _ true rT fun k hk => hrT k (mem_union_left _ hk)).mpr hxt
    have hψ₁F : ¬ ψ₁.table dict.atoms true rF := by
      rw [ψ₁.table_iff_eval dict.atoms _ true rF fun k hk => hrF k (mem_union_left _ hk), hxf]
      simp
    have hψ₂T : ψ₂.table dict.atoms true rT ↔ ψ₂.eval (Function.update x a true) = true :=
      ψ₂.table_iff_eval dict.atoms _ true rT fun k hk => hrT k (mem_union_right _ hk)
    have hψ₂F : ψ₂.table dict.atoms true rF ↔ ψ₂.eval (Function.update x a false) = true :=
      ψ₂.table_iff_eval dict.atoms _ true rF fun k hk => hrF k (mem_union_right _ hk)
    have hsame : ψ₂.eval (Function.update x a true) = ψ₂.eval (Function.update x a false) := by
      apply ψ₂.eval_congr
      intro k hk
      have hka : k ≠ a := fun h => ha₂ (h ▸ hk)
      simp [hka]
    rw [hteq] at hψ₁T hψ₁F
    rw [hψ₂T, hsame, ← hψ₂F] at hψ₁T
    exact hψ₁F hψ₁T
  exact Subset.antisymm (hsub h₁ hc₁ hc₂ heq) (hsub h₂ hc₂ hc₁ heq.symm)

/-- Under a `2K`-universal `AtomDict`, the truth table of a gate with disjoint parents of combined
    support `≤ 2K` uniquely determines its gate type (AND vs OR). -/
private theorem ReadOnce.table_eq_implies_op_eq {d₀ n₀ K : ℕ} (dict : AtomDict d₀ n₀ (2 * K))
    {o₁ o₂ : Bool} {l₁ r₁ l₂ r₂ : ReadOnce n₀}
    (hdisj₁ : Disjoint l₁.supp r₁.supp) (hc : (l₁.supp ∪ r₁.supp).card ≤ 2 * K)
    (hl : l₁.supp = l₂.supp) (hr : r₁.supp = r₂.supp)
    (heq : (ReadOnce.gate o₁ l₁ r₁).table dict.atoms = (ReadOnce.gate o₂ l₂ r₂).table dict.atoms) :
    o₁ = o₂ := by
  let assign : Fin n₀ → Bool := fun a => decide (a ∈ l₁.supp)
  obtain ⟨row, _, hrow⟩ := dict.univ_z0 (l₁.supp ∪ r₁.supp) hc assign
  have hl₁ : l₁.eval assign = true := by
    rw [l₁.eval_congr (y := fun _ => true) (fun a ha => by simp [assign, ha])]
    exact l₁.eval_const_true
  have hl₂ : l₂.eval assign = true := by
    rw [l₂.eval_congr (y := fun _ => true) (fun a ha => by simp [assign, hl ▸ ha])]
    exact l₂.eval_const_true
  have hr₁ : r₁.eval assign = false := by
    rw [r₁.eval_congr (y := fun _ => false) (fun a ha => by simp [assign, disjoint_right.mp hdisj₁ ha])]
    exact r₁.eval_const_false
  have hr₂ : r₂.eval assign = false := by
    rw [r₂.eval_congr (y := fun _ => false) (fun a ha => by simp [assign, disjoint_right.mp hdisj₁ (hr ▸ ha)])]
    exact r₂.eval_const_false
  have h1 := (ReadOnce.gate o₁ l₁ r₁).table_iff_eval dict.atoms assign true row
    (fun a ha => hrow a ha)
  have h2 := (ReadOnce.gate o₂ l₂ r₂).table_iff_eval dict.atoms assign true row
    (fun a ha => hrow a (by simpa [ReadOnce.supp, hl, hr] using ha))
  rw [heq] at h1
  have hiff : (ReadOnce.gate o₁ l₁ r₁).eval assign = true ↔ (ReadOnce.gate o₂ l₂ r₂).eval assign = true :=
    h1.symm.trans h2
  cases o₁ <;> cases o₂ <;> simp [ReadOnce.eval, hl₁, hl₂, hr₁, hr₂] at hiff ⊢

/-- Any valid read-once gate with `2 ≤ |supp| ≤ K` is neither in `dict.dictProg` nor `Free`. -/
private theorem ReadOnce.new_gate_not_dict_not_free {d₀ n₀ K : ℕ} (dict : AtomDict d₀ n₀ (2 * K))
    {φ : ReadOnce n₀} (hφ : φ.Valid) (h2 : 2 ≤ φ.supp.card) (hK : φ.supp.card ≤ K) :
    φ.table dict.atoms ∉ dict.dictProg.toFinset ∧ ¬ Free (φ.table dict.atoms) := by
  have hcard2K : φ.supp.card ≤ 2 * K := by omega
  -- True on some `(true, r₀)` with `0 ∉ r₀`
  obtain ⟨r₀, hr₀_zero, hr₀⟩ := dict.univ_z0 φ.supp hcard2K (fun _ => true)
  have htrue0 : φ.table dict.atoms true r₀ :=
    (φ.table_iff_eval dict.atoms (fun _ => true) true r₀ hr₀).mpr φ.eval_const_true
  -- True on some `(false, r₁)` with `0 ∈ r₁`
  obtain ⟨r₁, _, hr₁⟩ := dict.univ_z1 φ.supp hcard2K (fun _ => true)
  have htrue1 : φ.table dict.atoms false r₁ :=
    (φ.table_iff_eval dict.atoms (fun _ => true) false r₁ hr₁).mpr φ.eval_const_true
  -- False when `b = false` and `0 ∉ r`
  have hfalse_both : ∀ r : Finset (Fin (d₀ + 1)), (0 : Fin (d₀ + 1)) ∉ r → ¬ φ.table dict.atoms false r := by
    intro r h0
    rw [φ.table_iff_eval dict.atoms (fun _ => false) false r
      (fun a _ => by simp [dict.atom_vanish_both a r h0]), φ.eval_const_false]
    simp
  -- False at `(true, ∅)` and `(false, {0})`
  have hfalse_empty : ¬ φ.table dict.atoms true ∅ := by
    rw [φ.table_iff_eval dict.atoms (fun _ => false) true ∅
      (fun a _ => by simp [dict.atom_false_empty a]), φ.eval_const_false]
    simp
  have hfalse_zero : ¬ φ.table dict.atoms false {0} := by
    rw [φ.table_iff_eval dict.atoms (fun _ => false) false {0}
      (fun a _ => by simp [dict.atom_false_zero a]), φ.eval_const_false]
    simp
  constructor
  · intro hmem
    have hnot_atom : ∀ a : Fin n₀, φ.table dict.atoms ≠ dict.atoms a := by
      intro a heq
      have hsupp := ReadOnce.table_eq_implies_supp_eq dict hφ (φ₂ := .atom a) trivial hK
        (by simp [ReadOnce.supp]; omega) heq
      have hcard := congrArg Finset.card hsupp
      simp [ReadOnce.supp] at hcard; omega
    rcases dict.proper_vanish _ hmem hnot_atom with hv0 | hv1
    · exact hv0 r₁ htrue1
    · exact hv1 true r₀ hr₀_zero htrue0
  · intro hfr
    rcases hfr with heq | ⟨i, heq⟩
    · exact hfalse_empty (heq ▸ (rfl : guard _ true ∅))
    · by_cases hi0 : i = 0
      · subst hi0; exact hfalse_zero (heq ▸ subset_rfl)
      · exact hfalse_both {i} (by simp [Ne.symm hi0]) (heq ▸ subset_rfl)

/-! ### Layered history construction, ancestry = support inclusion, and branching lower bound -/

/-- A node in the layered construction: its read-once formula, its layer, and its parents (if layer ≥ 1). -/
private structure LNode (n₀ : ℕ) where
  formula : ReadOnce n₀
  layer : ℕ
  parents : Option (ℕ × ℕ × Bool)
  deriving DecidableEq

/-- Initial state of `n₀` atom nodes at layer `0`. -/
private def initNodes (n₀ : ℕ) : List (LNode n₀) :=
  (List.finRange n₀).map fun a => ⟨.atom a, 0, none⟩

private theorem initNodes_length (n₀ : ℕ) : (initNodes n₀).length = n₀ := by
  simp [initNodes]

/-- Count how many times vertex index `u` appears as a parent in `nodes`. -/
private def fanoutOf {n₀ : ℕ} (nodes : List (LNode n₀)) (u : ℕ) : ℕ :=
  (nodes.filter fun nd =>
    match nd.parents with
    | none => false
    | some (p, q, _) => decide (p = u ∨ q = u)).length

/-- Whether `(p, q, isOr)` is a valid next step in layer `lay` (`1 ≤ lay`) with fanout cap `D_cap`. -/
private def ValidStep {n₀ : ℕ} (D_cap lay : ℕ) (nodes : List (LNode n₀))
    (p q : ℕ) : Prop :=
  ∃ (hp : p < nodes.length) (hq : q < nodes.length),
    (nodes[p]'hp).layer = lay - 1 ∧
    (if lay = 1 then (nodes[q]'hq).layer = 0 else (nodes[q]'hq).layer ≤ lay - 2) ∧
    fanoutOf nodes p < D_cap ∧
    fanoutOf nodes q < D_cap ∧
    ∀ w ∈ nodes, ¬ ((w.formula.supp ∩ (nodes[p]'hp).formula.supp).Nonempty ∧
                    (w.formula.supp ∩ (nodes[q]'hq).formula.supp).Nonempty)

/-- Append a new gate `(p, q, isOr)` at layer `lay` to `nodes`. -/
private def addNode {n₀ : ℕ} (lay : ℕ) (nodes : List (LNode n₀)) (p q : ℕ) (isOr : Bool) :
    List (LNode n₀) :=
  if h : p < nodes.length ∧ q < nodes.length then
    nodes ++ [⟨.gate isOr (nodes[p]'h.1).formula (nodes[q]'h.2).formula, lay, some (p, q, isOr)⟩]
  else nodes

/-- Ancestor relation on vertex indices in `nodes`. -/
private inductive Anc {n₀ : ℕ} (nodes : List (LNode n₀)) : ℕ → ℕ → Prop where
  | refl (u : ℕ) : Anc nodes u u
  | stepL {u v p q : ℕ} {isOr : Bool} (hv : v < nodes.length)
      (hp : (nodes[v]'hv).parents = some (p, q, isOr)) : Anc nodes u p → Anc nodes u v
  | stepR {u v p q : ℕ} {isOr : Bool} (hv : v < nodes.length)
      (hp : (nodes[v]'hv).parents = some (p, q, isOr)) : Anc nodes u q → Anc nodes u v

/-- Structural invariants preserved by every valid step of the layered construction. -/
private structure StateInv {n₀ : ℕ} (D_cap : ℕ) (nodes : List (LNode n₀)) : Prop where
  init_le : n₀ ≤ nodes.length
  init_atoms : ∀ a : Fin n₀, nodes[a.val]'(by omega) = ⟨.atom a, 0, none⟩
  valid_form : ∀ u (hu : u < nodes.length), (nodes[u]'hu).formula.Valid
  supp_size : ∀ u (hu : u < nodes.length), (nodes[u]'hu).formula.supp.card ≤ 2 ^ (nodes[u]'hu).layer
  layer_zero_iff : ∀ u (hu : u < nodes.length), (nodes[u]'hu).layer = 0 ↔ u < n₀
  new_supp_ge2 : ∀ u (hu : u < nodes.length), n₀ ≤ u → 2 ≤ (nodes[u]'hu).formula.supp.card
  parents_spec : ∀ u (hu : u < nodes.length),
    match (nodes[u]'hu).parents with
    | none => u < n₀
    | some (p, q, isOr) =>
      ∃ (hp : p < u) (hq : q < u),
        (nodes[u]'hu).formula = .gate isOr (nodes[p]'(lt_trans hp hu)).formula (nodes[q]'(lt_trans hq hu)).formula ∧
        (nodes[p]'(lt_trans hp hu)).layer = (nodes[u]'hu).layer - 1 ∧
        (if (nodes[u]'hu).layer = 1 then (nodes[q]'(lt_trans hq hu)).layer = 0
         else (nodes[q]'(lt_trans hq hu)).layer ≤ (nodes[u]'hu).layer - 2)
  supp_sub_iff_anc : ∀ u v (hu : u < nodes.length) (hv : v < nodes.length),
    (nodes[u]'hu).formula.supp ⊆ (nodes[v]'hv).formula.supp ↔ Anc nodes u v
  fanout_le : ∀ u, fanoutOf nodes u ≤ D_cap

private theorem initNodes_inv (n₀ D_cap : ℕ) : StateInv D_cap (initNodes n₀) := by
  have hlen : (initNodes n₀).length = n₀ := initNodes_length n₀
  have hget : ∀ u (hu : u < (initNodes n₀).length),
      (initNodes n₀)[u]'hu = ⟨.atom ⟨u, by omega⟩, 0, none⟩ := by
    intro u hu; simp [initNodes]
  refine ⟨by omega, fun a => by simp [initNodes], fun u hu => by rw [hget u hu]; trivial,
    fun u hu => by rw [hget u hu]; simp [ReadOnce.supp],
    fun u hu => by rw [hget u hu]; simp; omega,
    fun u hu hge => by omega,
    fun u hu => by rw [hget u hu]; dsimp only; omega, ?_, ?_⟩
  · intro u v hu hv
    rw [hget u hu, hget v hv]
    simp only [ReadOnce.supp, singleton_subset_iff, mem_singleton, Fin.ext_iff]
    constructor
    · intro hEq; subst hEq; exact .refl u
    · intro hanc
      cases hanc with
      | refl => rfl
      | stepL hv' hp _ => rw [hget _ hv'] at hp; simp at hp
      | stepR hv' hp _ => rw [hget _ hv'] at hp; simp at hp
  · intro u
    have : fanoutOf (initNodes n₀) u = 0 := by
      unfold fanoutOf
      have : (initNodes n₀).filter (fun nd => match nd.parents with | none => false | some (p, q, _) => decide (p = u ∨ q = u)) = [] := by
        simp [initNodes, List.filter_map]
      rw [this]; rfl
    omega

private theorem anc_le {n₀ : ℕ} {D_cap : ℕ} {nodes : List (LNode n₀)} (hinv : StateInv D_cap nodes)
    {u v : ℕ} (hv : v < nodes.length) (hanc : Anc nodes u v) : u ≤ v := by
  induction hanc with
  | refl => exact le_rfl
  | @stepL w p q isOr hw hp _ ih =>
    have hps := hinv.parents_spec w hw; rw [hp] at hps
    obtain ⟨hp_lt, _, _, _, _⟩ := hps
    exact le_trans (ih (lt_trans hp_lt hw)) (le_of_lt hp_lt)
  | @stepR w p q isOr hw hp _ ih =>
    have hps := hinv.parents_spec w hw; rw [hp] at hps
    obtain ⟨_, hq_lt, _, _, _⟩ := hps
    exact le_trans (ih (lt_trans hq_lt hw)) (le_of_lt hq_lt)

private theorem stateInv_supp_inj {n₀ D_cap : ℕ} {nodes : List (LNode n₀)} (hinv : StateInv D_cap nodes)
    {u v : ℕ} (hu : u < nodes.length) (hv : v < nodes.length)
    (heq : (nodes[u]'hu).formula.supp = (nodes[v]'hv).formula.supp) : u = v := by
  have h1 : Anc nodes u v := (hinv.supp_sub_iff_anc u v hu hv).mp (le_of_eq heq)
  have h2 : Anc nodes v u := (hinv.supp_sub_iff_anc v u hv hu).mp (le_of_eq heq.symm)
  exact le_antisymm (anc_le hinv hv h1) (anc_le hinv hu h2)

/-- `StateInv` is preserved by `addNode` under `ValidStep`. -/
private theorem addNode_inv {n₀ D_cap lay : ℕ} (hlay : 1 ≤ lay)
    {nodes : List (LNode n₀)} (hinv : StateInv D_cap nodes)
    {p q : ℕ} (hstep : ValidStep D_cap lay nodes p q) (isOr : Bool) :
    StateInv D_cap (addNode lay nodes p q isOr) := by
  obtain ⟨hp, hq, hplay, hqlay, hfp, hfq, hnointer⟩ := hstep
  let newNd : LNode n₀ := ⟨.gate isOr (nodes[p]'hp).formula (nodes[q]'hq).formula, lay, some (p, q, isOr)⟩
  have hadd_eq : addNode lay nodes p q isOr = nodes ++ [newNd] := by
    simp [addNode, hp, hq, newNd]
  rw [hadd_eq]
  have hlen : (nodes ++ [newNd]).length = nodes.length + 1 := by simp
  have hget_old : ∀ u (hu : u < nodes.length), (nodes ++ [newNd])[u]'(by omega) = nodes[u]'hu :=
    fun u hu => List.getElem_append_left hu
  have hget_new : (nodes ++ [newNd])[nodes.length]'(by omega) = newNd := by
    rw [List.getElem_append_right le_rfl]; simp
  -- Disjointness of parent supports: if `a ∈ supp P ∩ supp Q`, then atom `a` violates `hnointer`!
  have hdisj : Disjoint (nodes[p]'hp).formula.supp (nodes[q]'hq).formula.supp := by
    rw [disjoint_left]
    intro a haP haQ
    have ha_lt : a.val < nodes.length := lt_of_lt_of_le a.isLt hinv.init_le
    have ha_mem : nodes[a.val]'ha_lt ∈ nodes := List.getElem_mem ha_lt
    have ha_nd := hinv.init_atoms a
    apply hnointer (nodes[a.val]'ha_lt) ha_mem
    rw [ha_nd]
    exact ⟨⟨a, mem_inter.mpr ⟨mem_singleton_self a, haP⟩⟩, ⟨a, mem_inter.mpr ⟨mem_singleton_self a, haQ⟩⟩⟩
  have hpne : p ≠ q := by
    intro hEq; subst hEq
    obtain ⟨a, ha⟩ := (nodes[p]'hp).formula.supp_nonempty
    exact disjoint_left.mp hdisj ha ha
  -- Ancestor preservation for old nodes
  have hanc_old_to_new : ∀ {u v : ℕ}, Anc nodes u v → Anc (nodes ++ [newNd]) u v := by
    intro u v h
    induction h with
    | refl => exact .refl _
    | @stepL v' p' q' o' hv' hp' _ ih =>
      exact .stepL (q := q') (isOr := o') (by omega) (by rwa [List.getElem_append_left hv']) ih
    | @stepR v' p' q' o' hv' hp' _ ih =>
      exact .stepR (p := p') (isOr := o') (by omega) (by rwa [List.getElem_append_left hv']) ih
  have hanc_new_to_old : ∀ {u v : ℕ}, v < nodes.length → Anc (nodes ++ [newNd]) u v → Anc nodes u v := by
    intro u v hv h
    induction h with
    | refl => exact .refl _
    | @stepL w p' q' o' hw hp' _ ih =>
      have hw' : w < nodes.length := hv
      rw [List.getElem_append_left hw'] at hp'
      have hps := hinv.parents_spec w hw'; rw [hp'] at hps
      obtain ⟨hp_lt, _, _, _, _⟩ := hps
      exact .stepL hw' hp' (ih (lt_trans hp_lt hw'))
    | @stepR w p' q' o' hw hp' _ ih =>
      have hw' : w < nodes.length := hv
      rw [List.getElem_append_left hw'] at hp'
      have hps := hinv.parents_spec w hw'; rw [hp'] at hps
      obtain ⟨_, hq_lt, _, _, _⟩ := hps
      exact .stepR hw' hp' (ih (lt_trans hq_lt hw'))
  refine ⟨by have := hinv.init_le; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [List.getElem_append_left (lt_of_lt_of_le a.isLt hinv.init_le)]
    exact hinv.init_atoms a
  · intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : u < nodes.length + 1) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hinv.valid_form u hlt
    · rw [hget_new]; exact ⟨hinv.valid_form p hp, hinv.valid_form q hq, hdisj⟩
  · intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : u < nodes.length + 1) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hinv.supp_size u hlt
    · rw [hget_new]
      simp only [newNd, ReadOnce.supp]
      have hcP := hinv.supp_size p hp
      have hcQ := hinv.supp_size q hq
      have hql : (nodes[q]'hq).layer ≤ lay - 1 := by
        by_cases h1 : lay = 1
        · rw [ite_eq_left h1] at hqlay; omega
        · rw [ite_eq_right h1] at hqlay; omega
      have hpowQ : 2 ^ (nodes[q]'hq).layer ≤ 2 ^ (lay - 1) := Nat.pow_le_pow_right (by decide) hql
      have hpow_add : 2 ^ (lay - 1) + 2 ^ (lay - 1) = 2 ^ lay := by
        have : lay = (lay - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        ring
      calc ((nodes[p]'hp).formula.supp ∪ (nodes[q]'hq).formula.supp).card
          ≤ (nodes[p]'hp).formula.supp.card + (nodes[q]'hq).formula.supp.card := card_union_le _ _
        _ ≤ 2 ^ (lay - 1) + 2 ^ (lay - 1) := by rw [hplay] at hcP; omega
        _ = 2 ^ lay := hpow_add
  · intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : u < nodes.length + 1) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hinv.layer_zero_iff u hlt
    · rw [hget_new]; simp only [newNd]; have := hinv.init_le; omega
  · intro u hu hge
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : u < nodes.length + 1) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hinv.new_supp_ge2 u hlt hge
    · rw [hget_new]
      simp only [newNd, ReadOnce.supp, card_union_of_disjoint hdisj]
      have h1 : 1 ≤ (nodes[p]'hp).formula.supp.card := (nodes[p]'hp).formula.supp_nonempty.card_pos
      have h2 : 1 ≤ (nodes[q]'hq).formula.supp.card := (nodes[q]'hq).formula.supp_nonempty.card_pos
      omega
  · intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : u < nodes.length + 1) with hlt | rfl
    · rw [List.getElem_append_left hlt]
      have hps := hinv.parents_spec u hlt
      cases hpar : (nodes[u]'hlt).parents with
      | none => rw [hpar] at hps; exact hps
      | some triple =>
        rcases triple with ⟨p', q', o'⟩
        rw [hpar] at hps
        obtain ⟨hp', hq', hf', hpl', hql'⟩ := hps
        refine ⟨hp', hq', ?_, ?_, ?_⟩
        · simpa only [List.getElem_append_left (lt_trans hp' hlt), List.getElem_append_left (lt_trans hq' hlt)] using hf'
        · simpa only [List.getElem_append_left (lt_trans hp' hlt)] using hpl'
        · simpa only [List.getElem_append_left (lt_trans hq' hlt)] using hql'
    · rw [hget_new]
      refine ⟨hp, hq, ?_, ?_, ?_⟩
      · simp only [newNd, List.getElem_append_left hp, List.getElem_append_left hq]
      · simp only [newNd, List.getElem_append_left hp, hplay]
      · simp only [newNd, List.getElem_append_left hq, hqlay]
  · -- Support inclusion ↔ Ancestry
    intro u v hu hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : u < nodes.length + 1) with hu_lt | rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : v < nodes.length + 1) with hv_lt | rfl
    · rw [List.getElem_append_left hu_lt, List.getElem_append_left hv_lt, hinv.supp_sub_iff_anc u v hu_lt hv_lt]
      exact ⟨hanc_old_to_new, hanc_new_to_old hv_lt⟩
    · rw [List.getElem_append_left hu_lt, hget_new]
      simp only [newNd, ReadOnce.supp]
      constructor
      · intro hsub
        have hnotboth := hnointer (nodes[u]'hu_lt) (List.getElem_mem hu_lt)
        have hsub_or : (nodes[u]'hu_lt).formula.supp ⊆ (nodes[p]'hp).formula.supp ∨
            (nodes[u]'hu_lt).formula.supp ⊆ (nodes[q]'hq).formula.supp := by
          by_cases hmP : ((nodes[u]'hu_lt).formula.supp ∩ (nodes[p]'hp).formula.supp).Nonempty
          · left
            have hnotQ : ¬ ((nodes[u]'hu_lt).formula.supp ∩ (nodes[q]'hq).formula.supp).Nonempty :=
              fun hmQ => hnotboth ⟨hmP, hmQ⟩
            intro a ha
            rcases mem_union.mp (hsub ha) with h1 | h2
            · exact h1
            · exfalso; exact hnotQ ⟨a, mem_inter.mpr ⟨ha, h2⟩⟩
          · right
            intro a ha
            rcases mem_union.mp (hsub ha) with h1 | h2
            · exfalso; exact hmP ⟨a, mem_inter.mpr ⟨ha, h1⟩⟩
            · exact h2
        rcases hsub_or with h1 | h2
        · exact .stepL (by omega) (by rw [hget_new]) (hanc_old_to_new ((hinv.supp_sub_iff_anc u p hu_lt hp).mp h1))
        · exact .stepR (by omega) (by rw [hget_new]) (hanc_old_to_new ((hinv.supp_sub_iff_anc u q hu_lt hq).mp h2))
      · intro hanc
        cases hanc with
        | refl => omega
        | @stepL _ p' q' o' hv' hp' hrec =>
          rw [hget_new] at hp'; simp only [newNd, Option.some.injEq, Prod.mk.injEq] at hp'
          obtain ⟨rfl, rfl, rfl⟩ := hp'
          exact ((hinv.supp_sub_iff_anc u p hu_lt hp).mpr (hanc_new_to_old hp hrec)).trans subset_union_left
        | @stepR _ p' q' o' hv' hp' hrec =>
          rw [hget_new] at hp'; simp only [newNd, Option.some.injEq, Prod.mk.injEq] at hp'
          obtain ⟨rfl, rfl, rfl⟩ := hp'
          exact ((hinv.supp_sub_iff_anc u q hu_lt hq).mpr (hanc_new_to_old hq hrec)).trans subset_union_right
    · -- `u = nodes.length`, `v < nodes.length`: impossible both ways!
      rw [hget_new, List.getElem_append_left hv_lt]
      simp only [newNd, ReadOnce.supp]
      constructor
      · intro hsub
        exfalso
        apply hnointer (nodes[v]'hv_lt) (List.getElem_mem hv_lt)
        obtain ⟨a, haP⟩ := (nodes[p]'hp).formula.supp_nonempty
        obtain ⟨b, hbQ⟩ := (nodes[q]'hq).formula.supp_nonempty
        exact ⟨⟨a, mem_inter.mpr ⟨hsub (mem_union_left _ haP), haP⟩⟩,
               ⟨b, mem_inter.mpr ⟨hsub (mem_union_right _ hbQ), hbQ⟩⟩⟩
      · intro hanc
        exfalso
        have h1 := anc_le hinv hv_lt (hanc_new_to_old hv_lt hanc)
        omega
    · rw [hget_new]
      exact ⟨fun _ => .refl _, fun _ => subset_rfl⟩
  · -- Fanout cap preserved
    intro u
    unfold fanoutOf
    rw [List.filter_append, List.length_append]
    have hnew_f : ([newNd].filter fun nd =>
        match nd.parents with | none => false | some (p', q', _) => decide (p' = u ∨ q' = u)).length =
        if p = u ∨ q = u then 1 else 0 := by
      simp only [newNd, List.filter_cons, List.filter_nil]
      by_cases h : p = u ∨ q = u <;> simp [h]
    rw [hnew_f]
    by_cases h : p = u ∨ q = u
    · rw [ite_eq_left h]
      rcases h with rfl | rfl
      · exact hfp
      · exact hfq
    · rw [ite_eq_right h, add_zero]
      exact hinv.fanout_le u

/-- Number of saturated vertices (fanout `≥ D_cap`) is at most `2 * newGates / D_cap`. -/
private theorem card_saturated_le {n₀ D_cap : ℕ} (hD : 1 ≤ D_cap)
    (nodes : List (LNode n₀)) (hinv : StateInv D_cap nodes) :
    ((range nodes.length).filter fun u => D_cap ≤ fanoutOf nodes u).card ≤
      2 * (nodes.length - n₀) / D_cap := by
  have hsum : ∑ u ∈ range nodes.length, fanoutOf nodes u ≤ 2 * (nodes.length - n₀) := by
    -- Sum of fanouts = number of parent incidences (2 per non-atom node)
    have hpair : ∀ (l : List (LNode n₀)),
        ∑ u ∈ range nodes.length,
          (l.filter fun nd => match nd.parents with | none => false | some (p, q, _) => decide (p = u ∨ q = u)).length ≤
        2 * (l.filter fun nd => nd.parents.isSome).length := by
      intro l
      induction l with
      | nil => simp
      | cons nd tl ih =>
        cases hpar : nd.parents with
        | none =>
          simp only [List.filter_cons, hpar, Option.isSome_none, Bool.false_eq_true, ite_false]
          exact ih
        | some triple =>
          rcases triple with ⟨p, q, o⟩
          simp only [List.filter_cons, hpar, Option.isSome_some, ite_true, List.length_cons]
          have hadd : ∑ u ∈ range nodes.length,
              ((if decide (p = u ∨ q = u) = true then 1 else 0) +
                (tl.filter fun nd => match nd.parents with | none => false | some (p, q, _) => decide (p = u ∨ q = u)).length) ≤
              2 + ∑ u ∈ range nodes.length,
                (tl.filter fun nd => match nd.parents with | none => false | some (p, q, _) => decide (p = u ∨ q = u)).length := by
            rw [sum_add_distrib]
            have h2 : ∑ u ∈ range nodes.length, (if decide (p = u ∨ q = u) = true then 1 else 0) ≤ 2 := by
              rw [sum_boole]
              have hsub : ((range nodes.length).filter fun u => decide (p = u ∨ q = u) = true) ⊆ {p, q} := by
                intro u hu
                simp only [mem_filter, decide_eq_true_eq] at hu
                rcases hu.2 with rfl | rfl
                · exact mem_insert_self ..
                · exact mem_insert_of_mem (mem_singleton_self _)
              exact (card_le_card hsub).trans (card_le_two)
            omega
          have hrew : ∀ u ∈ range nodes.length,
              ((if decide (p = u ∨ q = u) = true then
                  nd :: tl.filter fun nd => match nd.parents with | none => false | some (p, q, _) => decide (p = u ∨ q = u)
                else tl.filter fun nd => match nd.parents with | none => false | some (p, q, _) => decide (p = u ∨ q = u)).length) =
              (if decide (p = u ∨ q = u) = true then 1 else 0) +
                (tl.filter fun nd => match nd.parents with | none => false | some (p, q, _) => decide (p = u ∨ q = u)).length := by
            intro u _
            by_cases h : decide (p = u ∨ q = u) = true <;> simp [h, add_comm]
          have hEq := sum_congr rfl hrew
          omega
    have hsome_le : (nodes.filter fun nd => nd.parents.isSome).length ≤ nodes.length - n₀ := by
      -- The first `n₀` elements have `parents = none`
      have hdrop : nodes = nodes.take n₀ ++ nodes.drop n₀ := (List.take_append_drop n₀ nodes).symm
      have htake_none : (nodes.take n₀).filter (fun nd => nd.parents.isSome) = [] := by
        rw [List.filter_eq_nil_iff]
        intro nd hnd
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnd
        rw [List.length_take] at hk
        have hkn : k < n₀ := by omega
        have hklen : k < nodes.length := lt_of_lt_of_le hkn hinv.init_le
        rw [List.getElem_take, hinv.init_atoms ⟨k, hkn⟩]
        simp
      conv_lhs => rw [hdrop, List.filter_append, htake_none, List.nil_append]
      exact (List.length_filter_le _ _).trans (by rw [List.length_drop])
    calc ∑ u ∈ range nodes.length, fanoutOf nodes u
        ≤ 2 * (nodes.filter fun nd => nd.parents.isSome).length := hpair nodes
      _ ≤ 2 * (nodes.length - n₀) := Nat.mul_le_mul_left 2 hsome_le
  rw [Nat.le_div_iff_mul_le hD]
  calc ((range nodes.length).filter fun u => D_cap ≤ fanoutOf nodes u).card * D_cap
      = ∑ _u ∈ (range nodes.length).filter fun u => D_cap ≤ fanoutOf nodes u, D_cap := by
        simp [sum_const, smul_eq_mul]
    _ ≤ ∑ u ∈ (range nodes.length).filter fun u => D_cap ≤ fanoutOf nodes u, fanoutOf nodes u :=
        sum_le_sum fun u hu => (mem_filter.mp hu).2
    _ ≤ ∑ u ∈ range nodes.length, fanoutOf nodes u :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ 2 * (nodes.length - n₀) := hsum

/-- Generic lemma: cardinality of `{u < l.length | pred l[u]}` equals `(l.filter pred).length`. -/
private theorem card_range_filter_eq_list_filter {α : Type} (l : List α) (pred : α → Bool) :
    ((range l.length).filter fun u => ∃ hu : u < l.length, pred (l[u]'hu) = true).card =
      (l.filter pred).length := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.filter_cons]
    have hsplit : range (hd :: tl).length = insert 0 ((range tl.length).image (· + 1)) := by
      ext u; simp only [List.length_cons, mem_range, mem_insert, mem_image]
      constructor
      · intro hu; rcases u with _ | u'
        · exact Or.inl rfl
        · exact Or.inr ⟨u', by omega, rfl⟩
      · rintro (rfl | ⟨u', hu', rfl⟩) <;> omega
    have h0not : 0 ∉ (range tl.length).image (· + 1) := by simp
    have hfilt_img :
        (((range tl.length).image (· + 1)).filter fun u =>
          ∃ hu : u < (hd :: tl).length, pred ((hd :: tl)[u]'hu) = true) =
        ((range tl.length).filter fun u =>
          ∃ hu : u < tl.length, pred (tl[u]'hu) = true).image (· + 1) := by
      ext u; simp only [mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hu, hpr⟩; exact ⟨k, ⟨hk, hk, hpr⟩, rfl⟩
      · rintro ⟨k, ⟨hk, _, hpr⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, Nat.succ_lt_succ hk, hpr⟩
    rw [hsplit, filter_insert]
    by_cases hhd : pred hd = true
    · rw [ite_eq_left (⟨Nat.succ_pos _, hhd⟩ : ∃ hu : 0 < (hd :: tl).length, pred ((hd :: tl)[0]'hu) = true),
        ite_eq_left hhd, card_insert_of_notMem (fun h => h0not (filter_subset _ _ h)),
        hfilt_img, card_image_of_injective _ (fun _ _ h => by omega), ih, List.length_cons, add_comm]
    · rw [ite_eq_right (fun ⟨_, h⟩ => hhd h), ite_eq_right hhd,
        hfilt_img, card_image_of_injective _ (fun _ _ h => by omega), ih]

/-- Each atom `a` occurs in at most `2 * D_cap^h` existing supports when all nodes have layer `≤ h`
    and `2 ≤ D_cap`. -/
private theorem card_supports_containing_atom {n₀ D_cap h : ℕ} (hD : 2 ≤ D_cap)
    (nodes : List (LNode n₀)) (hinv : StateInv D_cap nodes)
    (hmax_lay : ∀ u (hu : u < nodes.length), (nodes[u]'hu).layer ≤ h)
    (a : Fin n₀) :
    ((range nodes.length).filter fun u => ∃ hu : u < nodes.length, a ∈ (nodes[u]'hu).formula.supp).card ≤
      2 * D_cap ^ h := by
  let C (k : ℕ) : Finset ℕ :=
    (range nodes.length).filter fun u => ∃ hu : u < nodes.length, (nodes[u]'hu).layer ≤ k ∧ a ∈ (nodes[u]'hu).formula.supp
  have hC0 : (C 0).card ≤ 1 := by
    have hsub : C 0 ⊆ {a.val} := by
      intro u hu
      obtain ⟨_, hu_lt, hlay0, ha⟩ := mem_filter.mp hu
      have hu_n0 : u < n₀ := (hinv.layer_zero_iff u hu_lt).mp (Nat.eq_zero_of_le_zero hlay0)
      have hnd := hinv.init_atoms ⟨u, hu_n0⟩
      rw [hnd] at ha
      simp only [ReadOnce.supp, mem_singleton, Fin.ext_iff] at ha
      exact mem_singleton.mpr ha.symm
    exact (card_le_card hsub).trans (by simp)
  have hCstep : ∀ k, (C (k + 1)).card ≤ 1 + D_cap * (C k).card := by
    intro k
    let childrenOf (v : ℕ) : Finset ℕ :=
      (range nodes.length).filter fun u =>
        ∃ hu : u < nodes.length, match (nodes[u]'hu).parents with
        | none => false
        | some (p, q, _) => decide (p = v ∨ q = v)
    have hch_card : ∀ v, (childrenOf v).card ≤ D_cap := by
      intro v
      let pred : LNode n₀ → Bool := fun nd =>
        match nd.parents with | none => false | some (p, q, _) => decide (p = v ∨ q = v)
      have hEq : childrenOf v = (range nodes.length).filter fun u => ∃ hu : u < nodes.length, pred (nodes[u]'hu) = true := by
        ext u; simp only [childrenOf, pred, mem_filter]
        constructor <;> rintro ⟨hr, hu, h⟩ <;> refine ⟨hr, hu, ?_⟩ <;> cases hp : (nodes[u]'hu).parents <;> simp [hp] at h ⊢ <;> exact h
      have hle : (childrenOf v).card ≤ fanoutOf nodes v := by
        rw [hEq]
        exact le_of_eq (card_range_filter_eq_list_filter nodes pred)
      exact hle.trans (hinv.fanout_le v)
    have hsub : C (k + 1) ⊆ insert a.val ((C k).biUnion childrenOf) := by
      intro u hu
      obtain ⟨hu_r, hu_lt, hlay, ha_supp⟩ := mem_filter.mp hu
      by_cases hu0 : u < n₀
      · have hnd := hinv.init_atoms ⟨u, hu0⟩
        rw [hnd] at ha_supp
        simp only [ReadOnce.supp, mem_singleton, Fin.ext_iff] at ha_supp
        exact mem_insert.mpr (Or.inl ha_supp.symm)
      · apply mem_insert_of_mem
        have hps := hinv.parents_spec u hu_lt
        cases hpar : (nodes[u]'hu_lt).parents with
        | none => rw [hpar] at hps; omega
        | some triple =>
          rcases triple with ⟨p, q, o⟩
          rw [hpar] at hps
          obtain ⟨hp_lt, hq_lt, hform, hplay, hqlay⟩ := hps
          have hp_len : p < nodes.length := lt_trans hp_lt hu_lt
          have hq_len : q < nodes.length := lt_trans hq_lt hu_lt
          have hu_lay_pos : 1 ≤ (nodes[u]'hu_lt).layer := by
            have := (hinv.layer_zero_iff u hu_lt).not.mpr hu0; omega
          have hql_le : (nodes[q]'hq_len).layer ≤ k := by
            by_cases h1 : (nodes[u]'hu_lt).layer = 1
            · rw [ite_eq_left h1] at hqlay; omega
            · rw [ite_eq_right h1] at hqlay; omega
          rw [hform] at ha_supp
          rcases mem_union.mp ha_supp with haP | haQ
          · refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr hp_len, hp_len, by omega, haP⟩,
              mem_filter.mpr ⟨hu_r, hu_lt, ?_⟩⟩
            rw [hpar]; simp
          · refine mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨mem_range.mpr hq_len, hq_len, hql_le, haQ⟩,
              mem_filter.mpr ⟨hu_r, hu_lt, ?_⟩⟩
            rw [hpar]; simp
    calc (C (k + 1)).card ≤ (insert a.val ((C k).biUnion childrenOf)).card := card_le_card hsub
      _ ≤ 1 + ((C k).biUnion childrenOf).card := by
          have := card_insert_le a.val ((C k).biUnion childrenOf); omega
      _ ≤ 1 + ∑ v ∈ C k, (childrenOf v).card := Nat.add_le_add_left card_biUnion_le 1
      _ ≤ 1 + ∑ _v ∈ C k, D_cap := Nat.add_le_add_left (sum_le_sum fun v _ => hch_card v) 1
      _ = 1 + D_cap * (C k).card := by simp [sum_const, smul_eq_mul, mul_comm]
  have hC_sum : ∀ k, (C k).card ≤ ∑ j ∈ range (k + 1), D_cap ^ j := by
    intro k
    induction k with
    | zero => simpa using hC0
    | succ k ih =>
      calc (C (k + 1)).card ≤ 1 + D_cap * (C k).card := hCstep k
        _ ≤ 1 + D_cap * ∑ j ∈ range (k + 1), D_cap ^ j :=
            Nat.add_le_add_left (Nat.mul_le_mul_left D_cap ih) 1
        _ = ∑ j ∈ range (k + 2), D_cap ^ j := by
            conv_rhs => rw [sum_range_succ']
            rw [mul_sum]
            have : ∀ j ∈ range (k + 1), D_cap * D_cap ^ j = D_cap ^ (j + 1) :=
              fun j _ => by rw [pow_succ, mul_comm]
            rw [sum_congr rfl this]; simp [add_comm]
  have hpow_sum : ∀ k, ∑ j ∈ range (k + 1), D_cap ^ j ≤ 2 * D_cap ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ]
      have h1 : 2 * D_cap ^ k ≤ D_cap ^ k * D_cap := by
        calc 2 * D_cap ^ k = D_cap ^ k * 2 := mul_comm _ _
          _ ≤ D_cap ^ k * D_cap := Nat.mul_le_mul_left _ hD
      omega
  have hCh_eq : ((range nodes.length).filter fun u => ∃ hu : u < nodes.length, a ∈ (nodes[u]'hu).formula.supp) = C h := by
    ext u
    simp only [C, mem_filter, mem_range]
    exact ⟨fun ⟨hr, hu, ha⟩ => ⟨hr, hu, hmax_lay u hu, ha⟩, fun ⟨hr, hu, _, ha⟩ => ⟨hr, hu, ha⟩⟩
  rw [hCh_eq]
  exact (hC_sum h).trans (hpow_sum h)

/-- Uniform branching lower bound: at any state in layer `lay` (`1 ≤ lay ≤ h`) with `s` total steps bound,
    the number of valid `(p, q)` pairs is at least
    `(pPool.card - 2 * newGates / D_cap) * (qPool.card - 2 * newGates / D_cap - 4 * K^2 * D_cap^(2*h))`. -/
private theorem card_validStep_ge {n₀ D_cap h lay : ℕ} (hD : 2 ≤ D_cap)
    (nodes : List (LNode n₀)) (hinv : StateInv D_cap nodes)
    (hmax_lay : ∀ u (hu : u < nodes.length), (nodes[u]'hu).layer ≤ h) :
    let K := 2 ^ h
    let pPool := (range nodes.length).filter fun u => ∃ hu : u < nodes.length, (nodes[u]'hu).layer = lay - 1
    let qPool := (range nodes.length).filter fun u => ∃ hu : u < nodes.length,
      if lay = 1 then (nodes[u]'hu).layer = 0 else (nodes[u]'hu).layer ≤ lay - 2
    let validPairs := (pPool ×ˢ qPool).filter fun pq => ValidStep D_cap lay nodes pq.1 pq.2
    (pPool.card - 2 * (nodes.length - n₀) / D_cap) *
      (qPool.card - 2 * (nodes.length - n₀) / D_cap - 4 * K ^ 2 * D_cap ^ (2 * h)) ≤
    validPairs.card := by
  intro K pPool qPool validPairs
  let sat := (range nodes.length).filter fun u => D_cap ≤ fanoutOf nodes u
  have hsat_le : sat.card ≤ 2 * (nodes.length - n₀) / D_cap :=
    card_saturated_le (by omega) nodes hinv
  let goodP := pPool \ sat
  have hgoodP_card : pPool.card - 2 * (nodes.length - n₀) / D_cap ≤ goodP.card := by
    have h1 : pPool.card - sat.card ≤ goodP.card := le_card_sdiff sat pPool
    omega
  -- For each `p ∈ goodP`, bound the number of `q ∈ qPool \ sat` that fail `ValidStep`
  have hgoodQ_for_p : ∀ p ∈ goodP,
      qPool.card - 2 * (nodes.length - n₀) / D_cap - 4 * K ^ 2 * D_cap ^ (2 * h) ≤
      (qPool.filter fun q => ValidStep D_cap lay nodes p q).card := by
    intro p hp_good
    have hp_pool : p ∈ pPool := (mem_sdiff.mp hp_good).1
    have hp_nsat : p ∉ sat := (mem_sdiff.mp hp_good).2
    obtain ⟨_, hp_lt, hplay⟩ := mem_filter.mp hp_pool
    have hfp : fanoutOf nodes p < D_cap := by
      by_contra hge
      exact hp_nsat (mem_filter.mpr ⟨mem_range.mpr hp_lt, Nat.le_of_not_lt hge⟩)
    let suppOf (u : ℕ) : Finset (Fin n₀) :=
      if hu : u < nodes.length then (nodes[u]'hu).formula.supp else ∅
    have hsupp_card : ∀ u, (suppOf u).card ≤ K := by
      intro u
      by_cases hu : u < nodes.length
      · simp only [suppOf, dite_eq_left hu]
        exact (hinv.supp_size u hu).trans (Nat.pow_le_pow_right (by decide) (hmax_lay u hu))
      · simp [suppOf, dite_eq_right hu]
    let nodesWith (a : Fin n₀) : Finset ℕ :=
      (range nodes.length).filter fun u => ∃ hu : u < nodes.length, a ∈ (nodes[u]'hu).formula.supp
    have hnodesWith_card : ∀ a : Fin n₀, (nodesWith a).card ≤ 2 * D_cap ^ h :=
      card_supports_containing_atom hD nodes hinv hmax_lay
    let badQ : Finset ℕ :=
      (suppOf p).biUnion fun a => (nodesWith a).biUnion fun w =>
        (suppOf w).biUnion fun b => nodesWith b
    have hbadQ_card : badQ.card ≤ 4 * K ^ 2 * D_cap ^ (2 * h) := by
      have h1 : ∀ w, ((suppOf w).biUnion fun b => nodesWith b).card ≤ K * (2 * D_cap ^ h) := by
        intro w
        calc ((suppOf w).biUnion fun b => nodesWith b).card
            ≤ ∑ b ∈ suppOf w, (nodesWith b).card := card_biUnion_le
          _ ≤ ∑ _b ∈ suppOf w, (2 * D_cap ^ h) := sum_le_sum fun b _ => hnodesWith_card b
          _ = (suppOf w).card * (2 * D_cap ^ h) := by simp [sum_const, smul_eq_mul]
          _ ≤ K * (2 * D_cap ^ h) := Nat.mul_le_mul_right _ (hsupp_card w)
      have h2 : ∀ a, ((nodesWith a).biUnion fun w => (suppOf w).biUnion fun b => nodesWith b).card ≤
          (2 * D_cap ^ h) * (K * (2 * D_cap ^ h)) := by
        intro a
        calc ((nodesWith a).biUnion fun w => (suppOf w).biUnion fun b => nodesWith b).card
            ≤ ∑ w ∈ nodesWith a, ((suppOf w).biUnion fun b => nodesWith b).card := card_biUnion_le
          _ ≤ ∑ _w ∈ nodesWith a, (K * (2 * D_cap ^ h)) := sum_le_sum fun w _ => h1 w
          _ = (nodesWith a).card * (K * (2 * D_cap ^ h)) := by simp [sum_const, smul_eq_mul]
          _ ≤ (2 * D_cap ^ h) * (K * (2 * D_cap ^ h)) := Nat.mul_le_mul_right _ (hnodesWith_card a)
      calc badQ.card
          ≤ ∑ a ∈ suppOf p, ((nodesWith a).biUnion fun w => (suppOf w).biUnion fun b => nodesWith b).card :=
            card_biUnion_le
        _ ≤ ∑ _a ∈ suppOf p, ((2 * D_cap ^ h) * (K * (2 * D_cap ^ h))) := sum_le_sum fun a _ => h2 a
        _ = (suppOf p).card * ((2 * D_cap ^ h) * (K * (2 * D_cap ^ h))) := by simp [sum_const, smul_eq_mul]
        _ ≤ K * ((2 * D_cap ^ h) * (K * (2 * D_cap ^ h))) := Nat.mul_le_mul_right _ (hsupp_card p)
        _ = 4 * K ^ 2 * D_cap ^ (2 * h) := by
            have : D_cap ^ (2 * h) = D_cap ^ h * D_cap ^ h := by rw [two_mul, pow_add]
            rw [this]; ring
    have hsub : (qPool \ sat) \ badQ ⊆ qPool.filter fun q => ValidStep D_cap lay nodes p q := by
      intro q hq
      obtain ⟨hq1, hq_nbad⟩ := mem_sdiff.mp hq
      obtain ⟨hq_pool, hq_nsat⟩ := mem_sdiff.mp hq1
      obtain ⟨_, hq_lt, hqlay⟩ := mem_filter.mp hq_pool
      have hfq : fanoutOf nodes q < D_cap := by
        by_contra hge
        exact hq_nsat (mem_filter.mpr ⟨mem_range.mpr hq_lt, Nat.le_of_not_lt hge⟩)
      refine mem_filter.mpr ⟨hq_pool, hp_lt, hq_lt, hplay, hqlay, hfp, hfq, ?_⟩
      intro w hw ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      obtain ⟨wIdx, hw_lt, rfl⟩ := List.getElem_of_mem hw
      apply hq_nbad
      refine mem_biUnion.mpr ⟨a, by simp only [suppOf, dite_eq_left hp_lt]; exact (mem_inter.mp ha).2,
        mem_biUnion.mpr ⟨wIdx, mem_filter.mpr ⟨mem_range.mpr hw_lt, hw_lt, (mem_inter.mp ha).1⟩,
          mem_biUnion.mpr ⟨b, by simp only [suppOf, dite_eq_left hw_lt]; exact (mem_inter.mp hb).1,
            mem_filter.mpr ⟨mem_range.mpr hq_lt, hq_lt, (mem_inter.mp hb).2⟩⟩⟩⟩
    have hcard1 : qPool.card - sat.card - badQ.card ≤ ((qPool \ sat) \ badQ).card := by
      have h1 : qPool.card - sat.card ≤ (qPool \ sat).card := le_card_sdiff sat qPool
      have h2 : (qPool \ sat).card - badQ.card ≤ ((qPool \ sat) \ badQ).card := le_card_sdiff badQ (qPool \ sat)
      omega
    calc qPool.card - 2 * (nodes.length - n₀) / D_cap - 4 * K ^ 2 * D_cap ^ (2 * h)
        ≤ qPool.card - sat.card - badQ.card := by omega
      _ ≤ ((qPool \ sat) \ badQ).card := hcard1
      _ ≤ (qPool.filter fun q => ValidStep D_cap lay nodes p q).card := card_le_card hsub
  -- Sum over `p ∈ goodP`
  have hvalid_ge : ∑ p ∈ goodP, (qPool.filter fun q => ValidStep D_cap lay nodes p q).card ≤ validPairs.card := by
    let sub : Finset (ℕ × ℕ) := goodP.biUnion fun p =>
      (qPool.filter fun q => ValidStep D_cap lay nodes p q).image (p, ·)
    have hdisj : Set.PairwiseDisjoint (↑goodP : Set ℕ)
        (fun p => (qPool.filter fun q => ValidStep D_cap lay nodes p q).image (p, ·)) := by
      intro p₁ _ p₂ _ hne
      simp only [Function.onFun, disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨q₁, _, rfl⟩ := mem_image.mp hx₁
      obtain ⟨q₂, _, hEq⟩ := mem_image.mp hx₂
      exact hne (Prod.mk.inj hEq).1.symm
    have hsub_valid : sub ⊆ validPairs := by
      intro pq hpq
      obtain ⟨p, hp, hq⟩ := mem_biUnion.mp hpq
      obtain ⟨q, hq', rfl⟩ := mem_image.mp hq
      obtain ⟨hq_pool, hvs⟩ := mem_filter.mp hq'
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp hp).1, hq_pool⟩, hvs⟩
    calc ∑ p ∈ goodP, (qPool.filter fun q => ValidStep D_cap lay nodes p q).card
        = ∑ p ∈ goodP, ((qPool.filter fun q => ValidStep D_cap lay nodes p q).image (p, ·)).card :=
          sum_congr rfl fun p _ => (card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
      _ = sub.card := (card_biUnion hdisj).symm
      _ ≤ validPairs.card := card_le_card hsub_valid
  calc (pPool.card - 2 * (nodes.length - n₀) / D_cap) *
          (qPool.card - 2 * (nodes.length - n₀) / D_cap - 4 * K ^ 2 * D_cap ^ (2 * h))
      ≤ goodP.card * (qPool.card - 2 * (nodes.length - n₀) / D_cap - 4 * K ^ 2 * D_cap ^ (2 * h)) :=
        Nat.mul_le_mul_right _ hgoodP_card
    _ = ∑ _p ∈ goodP, (qPool.card - 2 * (nodes.length - n₀) / D_cap - 4 * K ^ 2 * D_cap ^ (2 * h)) := by
        simp [sum_const, smul_eq_mul]
    _ ≤ ∑ p ∈ goodP, (qPool.filter fun q => ValidStep D_cap lay nodes p q).card :=
        sum_le_sum hgoodQ_for_p
    _ ≤ validPairs.card := hvalid_ge

/-! ### Full layered family, unordered recovery, and finite lower bound on `|F_s|` -/

/-- Build the finite set of all valid node-lists after `steps` steps in layer `lay`,
    starting from a set of states `S`. -/
private def extendLayer {n₀ : ℕ} (D_cap lay : ℕ) :
    ℕ → Finset (List (LNode n₀)) → Finset (List (LNode n₀))
  | 0, S => S
  | k + 1, S =>
    let S' := extendLayer D_cap lay k S
    S'.biUnion fun nodes =>
      let choices := ((range nodes.length ×ˢ range nodes.length) ×ˢ (univ : Finset Bool)).filter
        fun c => ValidStep D_cap lay nodes c.1.1 c.1.2
      choices.image fun c => addNode lay nodes c.1.1 c.1.2 c.2

/-- Build the finite set of all valid states across layers `1, ..., h` with layer sizes `n : Fin (h + 1) → ℕ`. -/
private def allValidStates {h : ℕ} (D_cap : ℕ) (n : Fin (h + 1) → ℕ) :
    (k : ℕ) → k ≤ h → Finset (List (LNode (n 0)))
  | 0, _ => {initNodes (n 0)}
  | k + 1, hk => extendLayer D_cap (k + 1) (n ⟨k + 1, Nat.lt_succ_of_le hk⟩)
      (allValidStates D_cap n k (Nat.le_of_succ_le hk))

private def layerCount {n₀ : ℕ} (nodes : List (LNode n₀)) (l : ℕ) : ℕ :=
  (nodes.filter fun nd => decide (nd.layer = l)).length

private theorem layerCount_addNode {n₀ : ℕ} {lay : ℕ} {nodes : List (LNode n₀)}
    {p q : ℕ} (hp : p < nodes.length) (hq : q < nodes.length) (isOr : Bool) (l : ℕ) :
    layerCount (addNode lay nodes p q isOr) l = layerCount nodes l + if lay = l then 1 else 0 := by
  simp only [addNode, hp, hq, and_self, dite_true, layerCount, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil]
  by_cases h : lay = l <;> simp [h]

private theorem card_layer_eq_layerCount {n₀ : ℕ} (nodes : List (LNode n₀)) (l : ℕ) :
    ((range nodes.length).filter fun u => ∃ hu : u < nodes.length, (nodes[u]'hu).layer = l).card =
      layerCount nodes l := by
  have heq : ((range nodes.length).filter fun u => ∃ hu : u < nodes.length, (nodes[u]'hu).layer = l) =
      ((range nodes.length).filter fun u => ∃ hu : u < nodes.length, decide ((nodes[u]'hu).layer = l) = true) := by
    ext u; simp
  rw [heq]
  exact card_range_filter_eq_list_filter nodes (fun nd => decide (nd.layer = l))

private theorem card_layer_le_eq_sum {n₀ : ℕ} (nodes : List (LNode n₀)) (m : ℕ) :
    ((range nodes.length).filter fun u => ∃ hu : u < nodes.length, (nodes[u]'hu).layer ≤ m).card =
      ∑ l ∈ range (m + 1), layerCount nodes l := by
  have hpart : ((range nodes.length).filter fun u => ∃ hu : u < nodes.length, (nodes[u]'hu).layer ≤ m) =
      (range (m + 1)).biUnion fun l =>
        (range nodes.length).filter fun u => ∃ hu : u < nodes.length, (nodes[u]'hu).layer = l := by
    ext u; simp only [mem_filter, mem_biUnion, mem_range]
    constructor
    · rintro ⟨hr, hu, hle⟩; exact ⟨(nodes[u]'hu).layer, Nat.lt_succ_of_le hle, hr, hu, rfl⟩
    · rintro ⟨l, hl, hr, hu, heq⟩; exact ⟨hr, hu, by omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(range (m + 1)) : Set ℕ)
      (fun l => (range nodes.length).filter fun u => ∃ hu : u < nodes.length, (nodes[u]'hu).layer = l) := by
    intro l₁ _ l₂ _ hne
    simp only [Function.onFun, disjoint_left]
    intro u h1 h2
    obtain ⟨_, hu1, heq1⟩ := mem_filter.mp h1
    obtain ⟨_, _, heq2⟩ := mem_filter.mp h2
    exact hne (heq1.symm.trans heq2)
  rw [hpart, card_biUnion hdisj]
  exact sum_congr rfl fun l _ => card_layer_eq_layerCount nodes l

private theorem addNode_inj {n₀ lay : ℕ} {nodes₁ nodes₂ : List (LNode n₀)}
    {p₁ q₁ p₂ q₂ : ℕ} {o₁ o₂ : Bool}
    (h₁ : p₁ < nodes₁.length ∧ q₁ < nodes₁.length)
    (h₂ : p₂ < nodes₂.length ∧ q₂ < nodes₂.length)
    (heq : addNode lay nodes₁ p₁ q₁ o₁ = addNode lay nodes₂ p₂ q₂ o₂) :
    nodes₁ = nodes₂ ∧ p₁ = p₂ ∧ q₁ = q₂ ∧ o₁ = o₂ := by
  simp only [addNode, dite_eq_left h₁, dite_eq_left h₂] at heq
  have hn := List.append_inj_left' heq rfl
  have hnd := List.append_inj_right' heq rfl
  have hnd' := List.cons.inj hnd
  have hpar := congrArg LNode.parents hnd'.1
  simp only [Option.some.injEq, Prod.mk.injEq] at hpar
  exact ⟨hn, hpar.1, hpar.2.1, hpar.2.2⟩

/-- Structural invariants preserved by `extendLayer`. -/
private theorem extendLayer_inv {n₀ D_cap lay k m₀ : ℕ} (hlay : 1 ≤ lay) (cnt : ℕ → ℕ)
    {S : Finset (List (LNode n₀))}
    (hS : ∀ nodes ∈ S, StateInv D_cap nodes ∧
      (∀ u (hu : u < nodes.length), (nodes[u]'hu).layer ≤ lay) ∧
      nodes.length = m₀ ∧
      (∀ l < lay, layerCount nodes l = cnt l) ∧
      layerCount nodes lay = 0) :
    ∀ nodes ∈ extendLayer D_cap lay k S,
      StateInv D_cap nodes ∧
      (∀ u (hu : u < nodes.length), (nodes[u]'hu).layer ≤ lay) ∧
      nodes.length = m₀ + k ∧
      (∀ l < lay, layerCount nodes l = cnt l) ∧
      layerCount nodes lay = k := by
  induction k with
  | zero =>
    intro nodes hnodes
    simpa [extendLayer] using hS nodes hnodes
  | succ k ih =>
    intro nodes hnodes
    obtain ⟨prev, hprev, hmem_img⟩ := mem_biUnion.mp hnodes
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hmem_img
    obtain ⟨_, hstep⟩ := mem_filter.mp hc
    obtain ⟨hinv_p, hmax_p, hlen_p, hcnt_p, hlay_p⟩ := ih prev hprev
    have ⟨hp, hq, _, _, _, _, _⟩ := hstep
    refine ⟨addNode_inv hlay hinv_p hstep c.2, ?_, ?_, ?_, ?_⟩
    · intro u hu
      simp only [addNode, hp, hq, and_self, dite_true, List.length_append, List.length_singleton] at hu ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · rw [List.getElem_append_left hlt]; exact hmax_p u hlt
      · rw [List.getElem_append_right le_rfl]; simp
    · simp only [addNode, hp, hq, and_self, dite_true, List.length_append, List.length_singleton]
      omega
    · intro l hl
      rw [layerCount_addNode hp hq c.2 l, ite_eq_right (by omega), add_zero]
      exact hcnt_p l hl
    · rw [layerCount_addNode hp hq c.2 lay, ite_eq_left rfl, hlay_p]

/-- Cardinality lower bound for `extendLayer` given uniform per-step branching `B`. -/
private theorem card_extendLayer_ge {n₀ D_cap lay k m₀ B : ℕ}
    (hlay : 1 ≤ lay) (hD : 2 ≤ D_cap) (h : ℕ) (hlay_h : lay ≤ h) (cnt : ℕ → ℕ)
    (hB : ∀ nodes : List (LNode n₀),
      StateInv D_cap nodes →
      (∀ u (hu : u < nodes.length), (nodes[u]'hu).layer ≤ h) →
      nodes.length ≤ m₀ + k →
      (∀ l < lay, layerCount nodes l = cnt l) →
      B ≤ 2 * (cnt (lay - 1) - 2 * (nodes.length - n₀) / D_cap) *
        ((if lay = 1 then cnt 0 else ∑ l ∈ range (lay - 1), cnt l) -
          2 * (nodes.length - n₀) / D_cap - 4 * (2 ^ h) ^ 2 * D_cap ^ (2 * h)))
    {S : Finset (List (LNode n₀))}
    (hS : ∀ nodes ∈ S, StateInv D_cap nodes ∧
      (∀ u (hu : u < nodes.length), (nodes[u]'hu).layer ≤ lay) ∧
      nodes.length = m₀ ∧
      (∀ l < lay, layerCount nodes l = cnt l) ∧
      layerCount nodes lay = 0) :
    S.card * B ^ k ≤ (extendLayer D_cap lay k S).card := by
  induction k with
  | zero => simp [extendLayer]
  | succ k ih =>
    have hB_k : ∀ nodes : List (LNode n₀),
        StateInv D_cap nodes →
        (∀ u (hu : u < nodes.length), (nodes[u]'hu).layer ≤ h) →
        nodes.length ≤ m₀ + k →
        (∀ l < lay, layerCount nodes l = cnt l) →
        B ≤ 2 * (cnt (lay - 1) - 2 * (nodes.length - n₀) / D_cap) *
          ((if lay = 1 then cnt 0 else ∑ l ∈ range (lay - 1), cnt l) -
            2 * (nodes.length - n₀) / D_cap - 4 * (2 ^ h) ^ 2 * D_cap ^ (2 * h)) :=
      fun nodes hi hm hl hc => hB nodes hi hm (hl.trans (Nat.le_succ _)) hc
    have hprev_ge := ih hB_k
    let S' := extendLayer D_cap lay k S
    let choicesOf (nodes : List (LNode n₀)) :=
      ((range nodes.length ×ˢ range nodes.length) ×ˢ (univ : Finset Bool)).filter
        fun c => ValidStep D_cap lay nodes c.1.1 c.1.2
    -- Disjointness across `nodes ∈ S'`
    have hdisj : Set.PairwiseDisjoint (↑S' : Set (List (LNode n₀)))
        (fun nodes => (choicesOf nodes).image fun c => addNode lay nodes c.1.1 c.1.2 c.2) := by
      intro n₁ _ n₂ _ hne
      simp only [Function.onFun, disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨c₁, hc₁, rfl⟩ := mem_image.mp hx₁
      obtain ⟨c₂, hc₂, hEq⟩ := mem_image.mp hx₂
      have h1 := (mem_filter.mp hc₁).2
      have h2 := (mem_filter.mp hc₂).2
      exact hne (addNode_inj ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩ hEq.symm).1
    have hinj : ∀ nodes ∈ S', Set.InjOn (fun c : (ℕ × ℕ) × Bool => addNode lay nodes c.1.1 c.1.2 c.2)
        (choicesOf nodes : Set ((ℕ × ℕ) × Bool)) := by
      intro nodes _ c₁ hc₁ c₂ hc₂ hEq
      have h1 := (mem_filter.mp hc₁).2
      have h2 := (mem_filter.mp hc₂).2
      obtain ⟨_, hp, hq, ho⟩ := addNode_inj ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩ hEq
      exact Prod.ext (Prod.ext hp hq) ho
    have hch_ge : ∀ nodes ∈ S', B ≤ (choicesOf nodes).card := by
      intro nodes hnodes
      obtain ⟨hinv, hmax, hlen, hcnt, _⟩ := extendLayer_inv hlay cnt hS nodes hnodes
      have hmax_h : ∀ u (hu : u < nodes.length), (nodes[u]'hu).layer ≤ h :=
        fun u hu => (hmax u hu).trans hlay_h
      have hstep_ge := card_validStep_ge (lay := lay) hD nodes hinv hmax_h
      let pPool := (range nodes.length).filter fun u => ∃ hu : u < nodes.length, (nodes[u]'hu).layer = lay - 1
      let qPool := (range nodes.length).filter fun u => ∃ hu : u < nodes.length,
        if lay = 1 then (nodes[u]'hu).layer = 0 else (nodes[u]'hu).layer ≤ lay - 2
      let validPairs := (pPool ×ˢ qPool).filter fun pq => ValidStep D_cap lay nodes pq.1 pq.2
      have hp_card : pPool.card = cnt (lay - 1) := by
        rw [card_layer_eq_layerCount, hcnt (lay - 1) (by omega)]
      have hq_card : qPool.card = if lay = 1 then cnt 0 else ∑ l ∈ range (lay - 1), cnt l := by
        by_cases h1 : lay = 1
        · rw [ite_eq_left h1]
          have hq_eq : qPool = (range nodes.length).filter fun u => ∃ hu : u < nodes.length, (nodes[u]'hu).layer = 0 := by
            ext u; simp [qPool, h1]
          rw [hq_eq, card_layer_eq_layerCount, hcnt 0 (by omega)]
        · rw [ite_eq_right h1]
          have hq_eq : qPool = (range nodes.length).filter fun u => ∃ hu : u < nodes.length, (nodes[u]'hu).layer ≤ lay - 2 := by
            ext u; simp [qPool, h1]
          rw [hq_eq, card_layer_le_eq_sum, show lay - 2 + 1 = lay - 1 by omega]
          exact sum_congr rfl fun l hl => hcnt l (by rw [mem_range] at hl; omega)
      have hsub_ch : validPairs ×ˢ (univ : Finset Bool) ⊆ choicesOf nodes := by
        intro c hc
        obtain ⟨hpq, _⟩ := mem_product.mp hc
        obtain ⟨hpq_in, hvs⟩ := mem_filter.mp hpq
        obtain ⟨hp_in, hq_in⟩ := mem_product.mp hpq_in
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hp_in).1, (mem_filter.mp hq_in).1⟩, mem_univ _⟩, hvs⟩
      have hch_pair : 2 * validPairs.card ≤ (choicesOf nodes).card := by
        calc 2 * validPairs.card = (validPairs ×ˢ (univ : Finset Bool)).card := by
              rw [card_product, card_univ, Fintype.card_bool, mul_comm]
          _ ≤ (choicesOf nodes).card := card_le_card hsub_ch
      have hB_le := hB nodes hinv hmax_h (by omega) hcnt
      change (pPool.card - 2 * (nodes.length - n₀) / D_cap) *
          (qPool.card - 2 * (nodes.length - n₀) / D_cap - 4 * (2 ^ h) ^ 2 * D_cap ^ (2 * h)) ≤
          validPairs.card at hstep_ge
      rw [hp_card, hq_card] at hstep_ge
      calc B ≤ 2 * (cnt (lay - 1) - 2 * (nodes.length - n₀) / D_cap) *
              ((if lay = 1 then cnt 0 else ∑ l ∈ range (lay - 1), cnt l) -
                2 * (nodes.length - n₀) / D_cap - 4 * (2 ^ h) ^ 2 * D_cap ^ (2 * h)) := hB_le
        _ = 2 * ((cnt (lay - 1) - 2 * (nodes.length - n₀) / D_cap) *
              ((if lay = 1 then cnt 0 else ∑ l ∈ range (lay - 1), cnt l) -
                2 * (nodes.length - n₀) / D_cap - 4 * (2 ^ h) ^ 2 * D_cap ^ (2 * h))) := by ring
        _ ≤ 2 * validPairs.card := Nat.mul_le_mul_left 2 hstep_ge
        _ ≤ (choicesOf nodes).card := hch_pair
    have hcard_eq : (extendLayer D_cap lay (k + 1) S).card = ∑ nodes ∈ S', (choicesOf nodes).card := by
      change (S'.biUnion fun nodes => (choicesOf nodes).image fun c => addNode lay nodes c.1.1 c.1.2 c.2).card = _
      rw [card_biUnion hdisj]
      exact sum_congr rfl fun nodes hnodes => card_image_of_injOn (hinj nodes hnodes)
    rw [hcard_eq, pow_succ, ← mul_assoc]
    calc S.card * B ^ k * B ≤ S'.card * B := Nat.mul_le_mul_right B hprev_ge
      _ = ∑ _nodes ∈ S', B := by simp [sum_const, smul_eq_mul]
      _ ≤ ∑ nodes ∈ S', (choicesOf nodes).card := sum_le_sum hch_ge

/-- Invariants of `allValidStates D_cap n k hk`. -/
private theorem allValidStates_inv {h : ℕ} (D_cap : ℕ) (n : Fin (h + 1) → ℕ)
    (k : ℕ) (hk : k ≤ h) :
    ∀ nodes ∈ allValidStates D_cap n k hk,
      StateInv D_cap nodes ∧
      (∀ u (hu : u < nodes.length), (nodes[u]'hu).layer ≤ k) ∧
      nodes.length = ∑ i ∈ range (k + 1), (if hi : i < h + 1 then n ⟨i, hi⟩ else 0) ∧
      (∀ l ≤ k, layerCount nodes l = if hl : l < h + 1 then n ⟨l, hl⟩ else 0) := by
  induction k with
  | zero =>
    intro nodes hnodes
    rw [allValidStates, mem_singleton] at hnodes
    subst hnodes
    refine ⟨initNodes_inv (n 0) D_cap, ?_, ?_, ?_⟩
    · intro u hu; simp [initNodes]
    · simp [initNodes_length]
    · intro l hl
      have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
      subst hl0
      have hfilt : (initNodes (n 0)).filter (fun nd => decide (nd.layer = 0)) = initNodes (n 0) := by
        rw [List.filter_eq_self]
        intro nd hnd
        simp only [initNodes, List.mem_map] at hnd
        obtain ⟨a, _, rfl⟩ := hnd; rfl
      simp [layerCount, hfilt, initNodes_length]
  | succ k ih =>
    intro nodes hnodes
    let cnt : ℕ → ℕ := fun l => if hl : l < h + 1 then n ⟨l, hl⟩ else 0
    let m₀ := ∑ i ∈ range (k + 1), cnt i
    have hS : ∀ prev ∈ allValidStates D_cap n k (Nat.le_of_succ_le hk),
        StateInv D_cap prev ∧
        (∀ u (hu : u < prev.length), (prev[u]'hu).layer ≤ k + 1) ∧
        prev.length = m₀ ∧
        (∀ l < k + 1, layerCount prev l = cnt l) ∧
        layerCount prev (k + 1) = 0 := by
      intro prev hprev
      obtain ⟨hinv, hmax, hlen, hcnt⟩ := ih (Nat.le_of_succ_le hk) prev hprev
      refine ⟨hinv, fun u hu => (hmax u hu).trans (Nat.le_succ k), hlen,
        fun l hl => hcnt l (Nat.lt_succ_iff.mp hl), ?_⟩
      unfold layerCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro nd hnd
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hnd
      have := hmax u hu; simp; omega
    obtain ⟨hinv, hmax, hlen, hcnt, hlay⟩ :=
      extendLayer_inv (Nat.succ_pos k) cnt hS nodes hnodes
    refine ⟨hinv, hmax, ?_, ?_⟩
    · rw [sum_range_succ]; simp only [dite_eq_left (Nat.lt_succ_of_le hk)] at hlen ⊢; exact hlen
    · intro l hl
      rcases Nat.lt_or_eq_of_le hl with hlt | rfl
      · exact hcnt l hlt
      · simpa [Nat.lt_succ_of_le hk] using hlay

/-- Table set of a state `nodes` over a fixed `AtomDict`. -/
private def stateTables {d₀ n₀ m : ℕ} (dict : AtomDict d₀ n₀ m) (nodes : List (LNode n₀)) :
    Finset (Table (Fin (d₀ + 1))) :=
  dict.dictProg.toFinset ∪ ((nodes.drop n₀).map fun nd => nd.formula.table dict.atoms).toFinset

/-- Every valid state produces a monotone all-gates set of size `A + (nodes.length - n₀)`. -/
private theorem stateTables_allGates {d₀ n₀ D_cap h : ℕ}
    (dict : AtomDict d₀ n₀ (2 * 2 ^ h))
    (nodes : List (LNode n₀)) (hinv : StateInv D_cap nodes)
    (hmax : ∀ u (hu : u < nodes.length), (nodes[u]'hu).layer ≤ h) :
    AllGatesSet (stateTables dict nodes) (dict.dictProg.length + (nodes.length - n₀)) ∧
    ∀ f ∈ stateTables dict nodes, MonotoneTable f := by
  let K := 2 ^ h
  -- 1. Build a `MonoProgram` extending `dict.dictProg` by the `nodes.length - n₀` new gates.
  have hprog_ex : ∀ k ≤ nodes.length - n₀,
      ∃ l : List (Table (Fin (d₀ + 1))), MonoProgram l ∧
        l.length = dict.dictProg.length + k ∧
        l.toFinset = dict.dictProg.toFinset ∪
          (((nodes.drop n₀).take k).map fun nd => nd.formula.table dict.atoms).toFinset := by
    intro k hk
    induction k with
    | zero => exact ⟨dict.dictProg, dict.prog_mono, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨l, hl, hlen, hfin⟩ := ih (Nat.le_of_succ_le hk)
      let u := n₀ + k
      have hu : u < nodes.length := by have := hinv.init_le; omega
      have hps := hinv.parents_spec u hu
      cases hpar : (nodes[u]'hu).parents with
      | none => rw [hpar] at hps; omega
      | some triple =>
        rcases triple with ⟨p, q, isOr⟩
        rw [hpar] at hps
        obtain ⟨hp_lt, hq_lt, hform, _, _⟩ := hps
        have hmem_l : ∀ v (hv : v < u), (nodes[v]'(lt_trans hv hu)).formula.table dict.atoms ∈ l.toFinset := by
          intro v hv
          rw [hfin]
          by_cases hv0 : v < n₀
          · apply mem_union_left
            have hnd := hinv.init_atoms ⟨v, hv0⟩
            rw [hnd]
            exact dict.atoms_mem ⟨v, hv0⟩
          · apply mem_union_right
            rw [List.mem_toFinset, List.mem_map]
            refine ⟨nodes[v]'(lt_trans hv hu), ?_, rfl⟩
            have hidx : v - n₀ < ((nodes.drop n₀).take k).length := by
              rw [List.length_take, List.length_drop]; omega
            have hget : ((nodes.drop n₀).take k)[v - n₀]'hidx = nodes[v]'(lt_trans hv hu) := by
              rw [List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [← hget]
            exact List.getElem_mem hidx
        have hstep : MonoStep l.toFinset ((nodes[u]'hu).formula.table dict.atoms) := by
          rw [hform]
          cases isOr
          · exact .conj (Or.inr (hmem_l p hp_lt)) (Or.inr (hmem_l q hq_lt))
          · exact .disj (Or.inr (hmem_l p hp_lt)) (Or.inr (hmem_l q hq_lt))
        refine ⟨(nodes[u]'hu).formula.table dict.atoms :: l, .cons hl hstep,
          by rw [List.length_cons, hlen]; omega, ?_⟩
        rw [List.toFinset_cons, hfin]
        have htake_succ : (nodes.drop n₀).take (k + 1) = (nodes.drop n₀).take k ++ [nodes[u]'hu] := by
          have hk_lt : k < (nodes.drop n₀).length := by rw [List.length_drop]; omega
          rw [List.take_succ_eq_append_getElem hk_lt]
          congr 2
          rw [List.getElem_drop]
        rw [htake_succ, List.map_append, List.map_singleton, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
        ext x; simp
  obtain ⟨l, hl, hlen, hfin⟩ := hprog_ex (nodes.length - n₀) le_rfl
  have htake_all : (nodes.drop n₀).take (nodes.length - n₀) = nodes.drop n₀ :=
    List.take_of_length_le (by rw [List.length_drop])
  rw [htake_all] at hfin
  -- 2. All new gates are pairwise distinct, not in `dict.dictProg.toFinset`, and not `Free`.
  have hnew_disj_nf : ∀ u (hu : u < nodes.length), n₀ ≤ u →
      (nodes[u]'hu).formula.table dict.atoms ∉ dict.dictProg.toFinset ∧
      ¬ Free ((nodes[u]'hu).formula.table dict.atoms) := by
    intro u hu hge
    exact ReadOnce.new_gate_not_dict_not_free dict (hinv.valid_form u hu)
      (hinv.new_supp_ge2 u hu hge)
      ((hinv.supp_size u hu).trans (Nat.pow_le_pow_right (by decide) (hmax u hu)))
  have hnew_inj : ∀ u v (hu : u < nodes.length) (hv : v < nodes.length),
      (nodes[u]'hu).formula.table dict.atoms = (nodes[v]'hv).formula.table dict.atoms → u = v := by
    intro u v hu hv hteq
    have hsupp := ReadOnce.table_eq_implies_supp_eq dict
      (hinv.valid_form u hu) (hinv.valid_form v hv)
      ((hinv.supp_size u hu).trans (Nat.pow_le_pow_right (by decide) (hmax u hu)))
      ((hinv.supp_size v hv).trans (Nat.pow_le_pow_right (by decide) (hmax v hv)))
      hteq
    exact stateInv_supp_inj hinv hu hv hsupp
  have hnew_nodup : ((nodes.drop n₀).map fun nd => nd.formula.table dict.atoms).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    simp only [List.length_map, List.length_drop] at hi hj
    simp only [List.getElem_map, List.getElem_drop] at hEq
    have hinit := hinv.init_le
    have hij := hnew_inj (n₀ + i) (n₀ + j) (by omega) (by omega) hEq
    exact Fin.ext (Nat.add_left_cancel hij)
  have hdisj_union : Disjoint dict.dictProg.toFinset
      (((nodes.drop n₀).map fun nd => nd.formula.table dict.atoms).toFinset) := by
    rw [disjoint_left]
    intro f hf1 hf2
    rw [List.mem_toFinset, List.mem_map] at hf2
    obtain ⟨nd, hnd, rfl⟩ := hf2
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hnd
    rw [List.length_drop] at hk
    rw [List.getElem_drop] at hget
    rw [← hget] at hf1
    exact (hnew_disj_nf (n₀ + k) (by omega) (Nat.le_add_right _ _)).1 hf1
  have hcard : (stateTables dict nodes).card = dict.dictProg.length + (nodes.length - n₀) := by
    unfold stateTables
    rw [card_union_of_disjoint hdisj_union, List.toFinset_card_of_nodup dict.prog_nodup,
      List.toFinset_card_of_nodup hnew_nodup, List.length_map, List.length_drop]
  have hnf : ∀ f ∈ stateTables dict nodes, ¬ Free f := by
    intro f hf
    rcases mem_union.mp hf with h1 | h2
    · exact dict.prog_nonfree f (List.mem_toFinset.mp h1)
    · rw [List.mem_toFinset, List.mem_map] at h2
      obtain ⟨nd, hnd, rfl⟩ := h2
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hnd
      rw [List.length_drop] at hk; rw [List.getElem_drop] at hget
      rw [← hget]
      exact (hnew_disj_nf (n₀ + k) (by omega) (Nat.le_add_right _ _)).2
  have hfits : Fits (stateTables dict nodes) (dict.dictProg.length + (nodes.length - n₀)) :=
    ⟨l, hl.toProgram, le_of_eq hlen, fun f hf => Or.inr (hfin ▸ hf)⟩
  have hmono : ∀ f ∈ stateTables dict nodes, MonotoneTable f := fun f hf =>
    hl.monotone f (List.mem_toFinset.mp (hfin ▸ hf))
  exact ⟨⟨hcard, hnf, hfits⟩, hmono⟩

/-- Canonical unordered formal graph of a state: set of `(supp, {suppP, suppQ}, isOr)` for all new nodes. -/
private def formalGraph {n₀ : ℕ} (nodes : List (LNode n₀)) :
    Finset (Finset (Fin n₀) × Finset (Finset (Fin n₀)) × Bool) :=
  ((range nodes.length).filter fun u => n₀ ≤ u).image fun u =>
    if hu : u < nodes.length then
      match (nodes[u]'hu).parents with
      | none => (∅, ∅, false)
      | some (p, q, isOr) =>
        if hpq : p < nodes.length ∧ q < nodes.length then
          ((nodes[u]'hu).formula.supp, {(nodes[p]'hpq.1).formula.supp, (nodes[q]'hpq.2).formula.supp}, isOr)
        else (∅, ∅, false)
    else (∅, ∅, false)

/-- The unordered truth-table set `stateTables dict nodes` uniquely determines `formalGraph nodes`. -/
private theorem stateTables_eq_implies_formalGraph_eq {d₀ n₀ D_cap h : ℕ}
    (dict : AtomDict d₀ n₀ (2 * 2 ^ h))
    {nodes₁ nodes₂ : List (LNode n₀)}
    (hinv₁ : StateInv D_cap nodes₁) (hinv₂ : StateInv D_cap nodes₂)
    (hmax₁ : ∀ u (hu : u < nodes₁.length), (nodes₁[u]'hu).layer ≤ h)
    (hmax₂ : ∀ u (hu : u < nodes₂.length), (nodes₂[u]'hu).layer ≤ h)
    (heq : stateTables dict nodes₁ = stateTables dict nodes₂) :
    formalGraph nodes₁ = formalGraph nodes₂ := by
  let K := 2 ^ h
  -- Helper: new tables match
  have hnew_tables : ∀ (ns : List (LNode n₀)), StateInv D_cap ns →
      (∀ u (hu : u < ns.length), (ns[u]'hu).layer ≤ h) →
      stateTables dict ns \ dict.dictProg.toFinset =
        ((ns.drop n₀).map fun nd => nd.formula.table dict.atoms).toFinset := by
    intro ns hi hm
    unfold stateTables
    rw [union_sdiff_cancel_left]
    rw [disjoint_left]
    intro f hf1 hf2
    rw [List.mem_toFinset, List.mem_map] at hf2
    obtain ⟨nd, hnd, rfl⟩ := hf2
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hnd
    rw [List.length_drop] at hk; rw [List.getElem_drop] at hget
    rw [← hget] at hf1
    exact (ReadOnce.new_gate_not_dict_not_free dict (hi.valid_form (n₀ + k) (by omega))
      (hi.new_supp_ge2 (n₀ + k) (by omega) (Nat.le_add_right _ _))
      ((hi.supp_size (n₀ + k) (by omega)).trans (Nat.pow_le_pow_right (by decide) (hm _ _)))).1 hf1
  have hnt_eq : ((nodes₁.drop n₀).map fun nd => nd.formula.table dict.atoms).toFinset =
      ((nodes₂.drop n₀).map fun nd => nd.formula.table dict.atoms).toFinset := by
    rw [← hnew_tables nodes₁ hinv₁ hmax₁, ← hnew_tables nodes₂ hinv₂ hmax₂, heq]
  -- Every node in `nodes₁` has a matching node in `nodes₂` with the same truth table (hence same support)
  have hmatch12 : ∀ u (hu : u < nodes₁.length),
      ∃ v, ∃ hv : v < nodes₂.length,
        (nodes₁[u]'hu).formula.table dict.atoms = (nodes₂[v]'hv).formula.table dict.atoms ∧
        (nodes₁[u]'hu).formula.supp = (nodes₂[v]'hv).formula.supp := by
    intro u hu
    by_cases hu0 : u < n₀
    · refine ⟨u, lt_of_lt_of_le hu0 hinv₂.init_le, ?_, ?_⟩
      · rw [hinv₁.init_atoms ⟨u, hu0⟩, hinv₂.init_atoms ⟨u, hu0⟩]
      · rw [hinv₁.init_atoms ⟨u, hu0⟩, hinv₂.init_atoms ⟨u, hu0⟩]
    · have hmem1 : (nodes₁[u]'hu).formula.table dict.atoms ∈
          ((nodes₁.drop n₀).map fun nd => nd.formula.table dict.atoms).toFinset := by
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨nodes₁[u]'hu, ?_, rfl⟩
        have hidx : u - n₀ < (nodes₁.drop n₀).length := by rw [List.length_drop]; omega
        have hget : (nodes₁.drop n₀)[u - n₀]'hidx = nodes₁[u]'hu := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← hget]; exact List.getElem_mem hidx
      rw [hnt_eq, List.mem_toFinset, List.mem_map] at hmem1
      obtain ⟨nd, hnd, hteq⟩ := hmem1
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hnd
      rw [List.length_drop] at hk; rw [List.getElem_drop] at hget
      let v := n₀ + k
      have hv : v < nodes₂.length := by omega
      have hteq' : (nodes₁[u]'hu).formula.table dict.atoms = (nodes₂[v]'hv).formula.table dict.atoms := by
        rw [← hget] at hteq; exact hteq.symm
      have hseq := ReadOnce.table_eq_implies_supp_eq dict
        (hinv₁.valid_form u hu) (hinv₂.valid_form v hv)
        ((hinv₁.supp_size u hu).trans (Nat.pow_le_pow_right (by decide) (hmax₁ u hu)))
        ((hinv₂.supp_size v hv).trans (Nat.pow_le_pow_right (by decide) (hmax₂ v hv)))
        hteq'
      exact ⟨v, hv, hteq', hseq⟩
  -- Symmetric direction
  have hmatch21 : ∀ v (hv : v < nodes₂.length),
      ∃ u, ∃ hu : u < nodes₁.length,
        (nodes₂[v]'hv).formula.table dict.atoms = (nodes₁[u]'hu).formula.table dict.atoms ∧
        (nodes₂[v]'hv).formula.supp = (nodes₁[u]'hu).formula.supp := by
    intro v hv
    by_cases hv0 : v < n₀
    · refine ⟨v, lt_of_lt_of_le hv0 hinv₁.init_le, ?_, ?_⟩
      · rw [hinv₁.init_atoms ⟨v, hv0⟩, hinv₂.init_atoms ⟨v, hv0⟩]
      · rw [hinv₁.init_atoms ⟨v, hv0⟩, hinv₂.init_atoms ⟨v, hv0⟩]
    · have hmem2 : (nodes₂[v]'hv).formula.table dict.atoms ∈
          ((nodes₂.drop n₀).map fun nd => nd.formula.table dict.atoms).toFinset := by
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨nodes₂[v]'hv, ?_, rfl⟩
        have hidx : v - n₀ < (nodes₂.drop n₀).length := by rw [List.length_drop]; omega
        have hget : (nodes₂.drop n₀)[v - n₀]'hidx = nodes₂[v]'hv := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← hget]; exact List.getElem_mem hidx
      rw [← hnt_eq, List.mem_toFinset, List.mem_map] at hmem2
      obtain ⟨nd, hnd, hteq⟩ := hmem2
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hnd
      rw [List.length_drop] at hk; rw [List.getElem_drop] at hget
      let u := n₀ + k
      have hu : u < nodes₁.length := by omega
      have hteq' : (nodes₂[v]'hv).formula.table dict.atoms = (nodes₁[u]'hu).formula.table dict.atoms := by
        rw [← hget] at hteq; exact hteq.symm
      have hseq := ReadOnce.table_eq_implies_supp_eq dict
        (hinv₂.valid_form v hv) (hinv₁.valid_form u hu)
        ((hinv₂.supp_size v hv).trans (Nat.pow_le_pow_right (by decide) (hmax₂ v hv)))
        ((hinv₁.supp_size u hu).trans (Nat.pow_le_pow_right (by decide) (hmax₁ u hu)))
        hteq'
      exact ⟨u, hu, hteq', hseq⟩
  -- Key lemma: for any new node `u`, its parent supports `{supp p, supp q}` are the unique maximal proper subsets
  -- of `supp u` among all node supports!
  have hmax_proper : ∀ (ns : List (LNode n₀)) (hi : StateInv D_cap ns)
      (u : ℕ) (hu : u < ns.length) (p q : ℕ) (isOr : Bool)
      (hp : p < u) (hq : q < u) (hpar : (ns[u]'hu).parents = some (p, q, isOr))
      (S : Finset (Fin n₀)),
      (S ∈ ({(ns[p]'(lt_trans hp hu)).formula.supp, (ns[q]'(lt_trans hq hu)).formula.supp} : Finset (Finset (Fin n₀)))) ↔
      (∃ w, ∃ hw : w < ns.length, (ns[w]'hw).formula.supp = S ∧ S ⊂ (ns[u]'hu).formula.supp ∧
        ∀ w', ∀ hw' : w' < ns.length, S ⊆ (ns[w']'hw').formula.supp → (ns[w']'hw').formula.supp ⊂ (ns[u]'hu).formula.supp →
          (ns[w']'hw').formula.supp = S) := by
    intro ns hi u hu p q isOr hp hq hpar S
    have hps := hi.parents_spec u hu
    rw [hpar] at hps
    obtain ⟨_, _, hform, _, _⟩ := hps
    have hdisj : Disjoint (ns[p]'(lt_trans hp hu)).formula.supp (ns[q]'(lt_trans hq hu)).formula.supp := by
      have hv := hi.valid_form u hu; rw [hform] at hv; exact hv.2.2
    have hss_p : (ns[p]'(lt_trans hp hu)).formula.supp ⊂ (ns[u]'hu).formula.supp := by
      rw [hform]; simp only [ReadOnce.supp, Finset.ssubset_iff_subset_ne]
      refine ⟨subset_union_left, fun hEq => ?_⟩
      obtain ⟨b, hb⟩ := (ns[q]'(lt_trans hq hu)).formula.supp_nonempty
      exact disjoint_left.mp hdisj (hEq.symm ▸ mem_union_right _ hb) hb
    have hss_q : (ns[q]'(lt_trans hq hu)).formula.supp ⊂ (ns[u]'hu).formula.supp := by
      rw [hform]; simp only [ReadOnce.supp, Finset.ssubset_iff_subset_ne]
      refine ⟨subset_union_right, fun hEq => ?_⟩
      obtain ⟨a, ha⟩ := (ns[p]'(lt_trans hp hu)).formula.supp_nonempty
      exact disjoint_right.mp hdisj (hEq.symm ▸ mem_union_left _ ha) ha
    have hproper_le_pq : ∀ w (hw : w < ns.length),
        (ns[w]'hw).formula.supp ⊂ (ns[u]'hu).formula.supp →
        (ns[w]'hw).formula.supp ⊆ (ns[p]'(lt_trans hp hu)).formula.supp ∨
        (ns[w]'hw).formula.supp ⊆ (ns[q]'(lt_trans hq hu)).formula.supp := by
      intro w hw hss
      have hanc : Anc ns w u := (hi.supp_sub_iff_anc w u hw hu).mp hss.1
      cases hanc with
      | refl => exact absurd subset_rfl hss.2
      | @stepL _ p' q' o' hu' hp' hrec =>
        rw [hpar] at hp'; simp only [Option.some.injEq, Prod.mk.injEq] at hp'
        obtain ⟨rfl, rfl, rfl⟩ := hp'
        exact Or.inl ((hi.supp_sub_iff_anc w p hw (lt_trans hp hu)).mpr hrec)
      | @stepR _ p' q' o' hu' hp' hrec =>
        rw [hpar] at hp'; simp only [Option.some.injEq, Prod.mk.injEq] at hp'
        obtain ⟨rfl, rfl, rfl⟩ := hp'
        exact Or.inr ((hi.supp_sub_iff_anc w q hw (lt_trans hq hu)).mpr hrec)
    constructor
    · intro hS
      rcases mem_insert.mp hS with rfl | hSq
      · refine ⟨p, lt_trans hp hu, rfl, hss_p, fun w' hw' hsub hss' => ?_⟩
        rcases hproper_le_pq w' hw' hss' with hleP | hleQ
        · exact Subset.antisymm hleP hsub
        · exfalso
          obtain ⟨a, ha⟩ := (ns[p]'(lt_trans hp hu)).formula.supp_nonempty
          exact disjoint_left.mp hdisj ha (hleQ (hsub ha))
      · rw [mem_singleton.mp hSq]
        refine ⟨q, lt_trans hq hu, rfl, hss_q, fun w' hw' hsub hss' => ?_⟩
        rcases hproper_le_pq w' hw' hss' with hleP | hleQ
        · exfalso
          obtain ⟨b, hb⟩ := (ns[q]'(lt_trans hq hu)).formula.supp_nonempty
          exact disjoint_right.mp hdisj hb (hleP (hsub hb))
        · exact Subset.antisymm hleQ hsub
    · rintro ⟨w, hw, rfl, hss, hmax⟩
      rcases hproper_le_pq w hw hss with hleP | hleQ
      · have hEq := hmax p (lt_trans hp hu) hleP hss_p
        rw [← hEq]; exact mem_insert_self ..
      · have hEq := hmax q (lt_trans hq hu) hleQ hss_q
        rw [← hEq]; exact mem_insert_of_mem (mem_singleton_self _)
  -- Prove inclusion both ways using `hmatch12`, `hmatch21`, `hmax_proper`, and `table_eq_implies_op_eq`
  have hsub12 : formalGraph nodes₁ ⊆ formalGraph nodes₂ := by
    intro elem helem
    obtain ⟨u, hu_mem, rfl⟩ := mem_image.mp helem
    obtain ⟨hu_r, hu_ge⟩ := mem_filter.mp hu_mem
    have hu : u < nodes₁.length := mem_range.mp hu_r
    have hps₁ := hinv₁.parents_spec u hu
    cases hpar₁ : (nodes₁[u]'hu).parents with
    | none => rw [hpar₁] at hps₁; omega
    | some triple₁ =>
      rcases triple₁ with ⟨p₁, q₁, o₁⟩
      rw [hpar₁] at hps₁
      obtain ⟨hp₁, hq₁, hform₁, _, _⟩ := hps₁
      obtain ⟨v, hv, hteq, hseq⟩ := hmatch12 u hu
      have hv_ge : n₀ ≤ v := by
        by_contra hv0
        push Not at hv0
        have hnd := hinv₂.init_atoms ⟨v, hv0⟩
        rw [hnd] at hseq
        have hcard := congrArg Finset.card hseq
        simp only [ReadOnce.supp, card_singleton] at hcard
        have := hinv₁.new_supp_ge2 u hu hu_ge; omega
      have hps₂ := hinv₂.parents_spec v hv
      cases hpar₂ : (nodes₂[v]'hv).parents with
      | none => rw [hpar₂] at hps₂; omega
      | some triple₂ =>
        rcases triple₂ with ⟨p₂, q₂, o₂⟩
        rw [hpar₂] at hps₂
        obtain ⟨hp₂, hq₂, hform₂, _, _⟩ := hps₂
        -- Parent support sets are equal!
        have hpairs_eq : ({(nodes₁[p₁]'(lt_trans hp₁ hu)).formula.supp, (nodes₁[q₁]'(lt_trans hq₁ hu)).formula.supp} : Finset (Finset (Fin n₀))) =
            {(nodes₂[p₂]'(lt_trans hp₂ hv)).formula.supp, (nodes₂[q₂]'(lt_trans hq₂ hv)).formula.supp} := by
          ext S
          rw [hmax_proper nodes₁ hinv₁ u hu p₁ q₁ o₁ hp₁ hq₁ hpar₁ S,
              hmax_proper nodes₂ hinv₂ v hv p₂ q₂ o₂ hp₂ hq₂ hpar₂ S, ← hseq]
          constructor
          · rintro ⟨w, hw, rfl, hss, hmax⟩
            obtain ⟨w₂, hw₂, _, hwseq⟩ := hmatch12 w hw
            refine ⟨w₂, hw₂, hwseq.symm, hss, fun w₂' hw₂' hsub hss' => ?_⟩
            obtain ⟨w₁', hw₁', _, hw'seq⟩ := hmatch21 w₂' hw₂'
            rw [hw'seq] at hsub hss' ⊢
            exact hmax w₁' hw₁' hsub hss'
          · rintro ⟨w, hw, rfl, hss, hmax⟩
            obtain ⟨w₁, hw₁, _, hwseq⟩ := hmatch21 w hw
            refine ⟨w₁, hw₁, hwseq.symm, hss, fun w₁' hw₁' hsub hss' => ?_⟩
            obtain ⟨w₂', hw₂', _, hw'seq⟩ := hmatch12 w₁' hw₁'
            rw [hw'seq] at hsub hss' ⊢
            exact hmax w₂' hw₂' hsub hss'
        -- Gate types are equal!
        have ho_eq : o₁ = o₂ := by
          have hdisj₁ : Disjoint (nodes₁[p₁]'(lt_trans hp₁ hu)).formula.supp (nodes₁[q₁]'(lt_trans hq₁ hu)).formula.supp := by
            have := hinv₁.valid_form u hu; rw [hform₁] at this; exact this.2.2
          have hcard₁ : ((nodes₁[p₁]'(lt_trans hp₁ hu)).formula.supp ∪ (nodes₁[q₁]'(lt_trans hq₁ hu)).formula.supp).card ≤ 2 * 2 ^ h := by
            have := (hinv₁.supp_size u hu).trans (Nat.pow_le_pow_right (by decide) (hmax₁ u hu))
            rw [hform₁] at this; simp only [ReadOnce.supp] at this; omega
          have hp₁_mem : (nodes₁[p₁]'(lt_trans hp₁ hu)).formula.supp ∈
              ({(nodes₂[p₂]'(lt_trans hp₂ hv)).formula.supp, (nodes₂[q₂]'(lt_trans hq₂ hv)).formula.supp} : Finset (Finset (Fin n₀))) := by
            rw [← hpairs_eq]; exact mem_insert_self ..
          have hq₁_mem : (nodes₁[q₁]'(lt_trans hq₁ hu)).formula.supp ∈
              ({(nodes₂[p₂]'(lt_trans hp₂ hv)).formula.supp, (nodes₂[q₂]'(lt_trans hq₂ hv)).formula.supp} : Finset (Finset (Fin n₀))) := by
            rw [← hpairs_eq]; exact mem_insert_of_mem (mem_singleton_self _)
          have hdisj₂ : Disjoint (nodes₂[p₂]'(lt_trans hp₂ hv)).formula.supp (nodes₂[q₂]'(lt_trans hq₂ hv)).formula.supp := by
            have := hinv₂.valid_form v hv; rw [hform₂] at this; exact this.2.2
          have hteq_f : (ReadOnce.gate o₁ (nodes₁[p₁]'(lt_trans hp₁ hu)).formula (nodes₁[q₁]'(lt_trans hq₁ hu)).formula).table dict.atoms =
              (ReadOnce.gate o₂ (nodes₂[p₂]'(lt_trans hp₂ hv)).formula (nodes₂[q₂]'(lt_trans hq₂ hv)).formula).table dict.atoms := by
            rw [← hform₁, ← hform₂, hteq]
          rcases mem_insert.mp hp₁_mem with hp1p2 | hp1q2
          · have hq1q2 : (nodes₁[q₁]'(lt_trans hq₁ hu)).formula.supp = (nodes₂[q₂]'(lt_trans hq₂ hv)).formula.supp := by
              rcases mem_insert.mp hq₁_mem with hq1p2 | hq1q2
              · exfalso
                obtain ⟨a, ha⟩ := (nodes₁[p₁]'(lt_trans hp₁ hu)).formula.supp_nonempty
                exact disjoint_left.mp hdisj₁ ha (by rw [hq1p2, ← hp1p2]; exact ha)
              · exact mem_singleton.mp hq1q2
            exact ReadOnce.table_eq_implies_op_eq dict hdisj₁ hcard₁ hp1p2 hq1q2 hteq_f
          · have hp1q2' := mem_singleton.mp hp1q2
            have hq1p2 : (nodes₁[q₁]'(lt_trans hq₁ hu)).formula.supp = (nodes₂[p₂]'(lt_trans hp₂ hv)).formula.supp := by
              rcases mem_insert.mp hq₁_mem with hq1p2 | hq1q2
              · exact hq1p2
              · exfalso
                obtain ⟨a, ha⟩ := (nodes₁[p₁]'(lt_trans hp₁ hu)).formula.supp_nonempty
                exact disjoint_left.mp hdisj₁ ha (by rw [mem_singleton.mp hq1q2, ← hp1q2']; exact ha)
            have hcomm : (ReadOnce.gate o₂ (nodes₂[p₂]'(lt_trans hp₂ hv)).formula (nodes₂[q₂]'(lt_trans hq₂ hv)).formula).table dict.atoms =
                (ReadOnce.gate o₂ (nodes₂[q₂]'(lt_trans hq₂ hv)).formula (nodes₂[p₂]'(lt_trans hp₂ hv)).formula).table dict.atoms := by
              cases o₂ <;> funext b r <;> simp [ReadOnce.table, both, either, and_comm, or_comm]
            exact ReadOnce.table_eq_implies_op_eq dict hdisj₁ hcard₁ hp1q2' hq1p2 (hteq_f.trans hcomm)
        refine mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_range.mpr hv, hv_ge⟩, ?_⟩
        simp only [dite_eq_left hu, dite_eq_left hv, hpar₁, hpar₂,
          dite_eq_left (⟨lt_trans hp₁ hu, lt_trans hq₁ hu⟩ : p₁ < nodes₁.length ∧ q₁ < nodes₁.length),
          dite_eq_left (⟨lt_trans hp₂ hv, lt_trans hq₂ hv⟩ : p₂ < nodes₂.length ∧ q₂ < nodes₂.length),
          hseq, hpairs_eq, ho_eq]
  -- By symmetry, `formalGraph nodes₂ ⊆ formalGraph nodes₁`
  have hsub21 : formalGraph nodes₂ ⊆ formalGraph nodes₁ := by
    intro elem helem
    obtain ⟨v, hv_mem, rfl⟩ := mem_image.mp helem
    obtain ⟨hv_r, hv_ge⟩ := mem_filter.mp hv_mem
    have hv : v < nodes₂.length := mem_range.mp hv_r
    have hps₂ := hinv₂.parents_spec v hv
    cases hpar₂ : (nodes₂[v]'hv).parents with
    | none => rw [hpar₂] at hps₂; omega
    | some triple₂ =>
      rcases triple₂ with ⟨p₂, q₂, o₂⟩
      rw [hpar₂] at hps₂
      obtain ⟨hp₂, hq₂, hform₂, _, _⟩ := hps₂
      obtain ⟨u, hu, hteq, hseq⟩ := hmatch21 v hv
      have hu_ge : n₀ ≤ u := by
        by_contra hu0
        push Not at hu0
        have hnd := hinv₁.init_atoms ⟨u, hu0⟩
        rw [hnd] at hseq
        have hcard := congrArg Finset.card hseq
        simp only [ReadOnce.supp, card_singleton] at hcard
        have := hinv₂.new_supp_ge2 v hv hv_ge; omega
      have hps₁ := hinv₁.parents_spec u hu
      cases hpar₁ : (nodes₁[u]'hu).parents with
      | none => rw [hpar₁] at hps₁; omega
      | some triple₁ =>
        rcases triple₁ with ⟨p₁, q₁, o₁⟩
        rw [hpar₁] at hps₁
        obtain ⟨hp₁, hq₁, hform₁, _, _⟩ := hps₁
        have hpairs_eq : ({(nodes₂[p₂]'(lt_trans hp₂ hv)).formula.supp, (nodes₂[q₂]'(lt_trans hq₂ hv)).formula.supp} : Finset (Finset (Fin n₀))) =
            {(nodes₁[p₁]'(lt_trans hp₁ hu)).formula.supp, (nodes₁[q₁]'(lt_trans hq₁ hu)).formula.supp} := by
          ext S
          rw [hmax_proper nodes₂ hinv₂ v hv p₂ q₂ o₂ hp₂ hq₂ hpar₂ S,
              hmax_proper nodes₁ hinv₁ u hu p₁ q₁ o₁ hp₁ hq₁ hpar₁ S, ← hseq]
          constructor
          · rintro ⟨w, hw, rfl, hss, hmax⟩
            obtain ⟨w₁, hw₁, _, hwseq⟩ := hmatch21 w hw
            refine ⟨w₁, hw₁, hwseq.symm, hss, fun w₁' hw₁' hsub hss' => ?_⟩
            obtain ⟨w₂', hw₂', _, hw'seq⟩ := hmatch12 w₁' hw₁'
            rw [hw'seq] at hsub hss' ⊢
            exact hmax w₂' hw₂' hsub hss'
          · rintro ⟨w, hw, rfl, hss, hmax⟩
            obtain ⟨w₂, hw₂, _, hwseq⟩ := hmatch12 w hw
            refine ⟨w₂, hw₂, hwseq.symm, hss, fun w₂' hw₂' hsub hss' => ?_⟩
            obtain ⟨w₁', hw₁', _, hw'seq⟩ := hmatch21 w₂' hw₂'
            rw [hw'seq] at hsub hss' ⊢
            exact hmax w₁' hw₁' hsub hss'
        have ho_eq : o₂ = o₁ := by
          have hdisj₂ : Disjoint (nodes₂[p₂]'(lt_trans hp₂ hv)).formula.supp (nodes₂[q₂]'(lt_trans hq₂ hv)).formula.supp := by
            have := hinv₂.valid_form v hv; rw [hform₂] at this; exact this.2.2
          have hcard₂ : ((nodes₂[p₂]'(lt_trans hp₂ hv)).formula.supp ∪ (nodes₂[q₂]'(lt_trans hq₂ hv)).formula.supp).card ≤ 2 * 2 ^ h := by
            have := (hinv₂.supp_size v hv).trans (Nat.pow_le_pow_right (by decide) (hmax₂ v hv))
            rw [hform₂] at this; simp only [ReadOnce.supp] at this; omega
          have hp₂_mem : (nodes₂[p₂]'(lt_trans hp₂ hv)).formula.supp ∈
              ({(nodes₁[p₁]'(lt_trans hp₁ hu)).formula.supp, (nodes₁[q₁]'(lt_trans hq₁ hu)).formula.supp} : Finset (Finset (Fin n₀))) := by
            rw [← hpairs_eq]; exact mem_insert_self ..
          have hq₂_mem : (nodes₂[q₂]'(lt_trans hq₂ hv)).formula.supp ∈
              ({(nodes₁[p₁]'(lt_trans hp₁ hu)).formula.supp, (nodes₁[q₁]'(lt_trans hq₁ hu)).formula.supp} : Finset (Finset (Fin n₀))) := by
            rw [← hpairs_eq]; exact mem_insert_of_mem (mem_singleton_self _)
          have hteq_f : (ReadOnce.gate o₂ (nodes₂[p₂]'(lt_trans hp₂ hv)).formula (nodes₂[q₂]'(lt_trans hq₂ hv)).formula).table dict.atoms =
              (ReadOnce.gate o₁ (nodes₁[p₁]'(lt_trans hp₁ hu)).formula (nodes₁[q₁]'(lt_trans hq₁ hu)).formula).table dict.atoms := by
            rw [← hform₂, ← hform₁, hteq]
          rcases mem_insert.mp hp₂_mem with hp2p1 | hp2q1
          · have hq2q1 : (nodes₂[q₂]'(lt_trans hq₂ hv)).formula.supp = (nodes₁[q₁]'(lt_trans hq₁ hu)).formula.supp := by
              rcases mem_insert.mp hq₂_mem with hq2p1 | hq2q1
              · exfalso
                obtain ⟨a, ha⟩ := (nodes₂[p₂]'(lt_trans hp₂ hv)).formula.supp_nonempty
                exact disjoint_left.mp hdisj₂ ha (by rw [hq2p1, ← hp2p1]; exact ha)
              · exact mem_singleton.mp hq2q1
            exact ReadOnce.table_eq_implies_op_eq dict hdisj₂ hcard₂ hp2p1 hq2q1 hteq_f
          · have hp2q1' := mem_singleton.mp hp2q1
            have hq2p1 : (nodes₂[q₂]'(lt_trans hq₂ hv)).formula.supp = (nodes₁[p₁]'(lt_trans hp₁ hu)).formula.supp := by
              rcases mem_insert.mp hq₂_mem with hq2p1 | hq2q1
              · exact hq2p1
              · exfalso
                obtain ⟨a, ha⟩ := (nodes₂[p₂]'(lt_trans hp₂ hv)).formula.supp_nonempty
                exact disjoint_left.mp hdisj₂ ha (by rw [mem_singleton.mp hq2q1, ← hp2q1']; exact ha)
            have hcomm : (ReadOnce.gate o₁ (nodes₁[p₁]'(lt_trans hp₁ hu)).formula (nodes₁[q₁]'(lt_trans hq₁ hu)).formula).table dict.atoms =
                (ReadOnce.gate o₁ (nodes₁[q₁]'(lt_trans hq₁ hu)).formula (nodes₁[p₁]'(lt_trans hp₁ hu)).formula).table dict.atoms := by
              cases o₁ <;> funext b r <;> simp [ReadOnce.table, both, either, and_comm, or_comm]
            exact ReadOnce.table_eq_implies_op_eq dict hdisj₂ hcard₂ hp2q1' hq2p1 (hteq_f.trans hcomm)
        refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_range.mpr hu, hu_ge⟩, ?_⟩
        simp only [dite_eq_left hu, dite_eq_left hv, hpar₁, hpar₂,
          dite_eq_left (⟨lt_trans hp₁ hu, lt_trans hq₁ hu⟩ : p₁ < nodes₁.length ∧ q₁ < nodes₁.length),
          dite_eq_left (⟨lt_trans hp₂ hv, lt_trans hq₂ hv⟩ : p₂ < nodes₂.length ∧ q₂ < nodes₂.length),
          hseq, hpairs_eq, ho_eq]
  exact Subset.antisymm hsub12 hsub21

/-- Layer intervals of `allValidStates`: nodes added at layer `lay` sit at contiguous indices
    `offset lay .. offset lay + n lay - 1`. -/
private def layerOffset {h : ℕ} (n : Fin (h + 1) → ℕ) (lay : ℕ) : ℕ :=
  ∑ i ∈ range lay, (if hi : i < h + 1 then n ⟨i, hi⟩ else 0)

private theorem allValidStates_layer_at {h : ℕ} (D_cap : ℕ) (n : Fin (h + 1) → ℕ)
    (k : ℕ) (hk : k ≤ h) :
    ∀ nodes ∈ allValidStates D_cap n k hk,
      ∀ u (hu : u < nodes.length),
        ∀ l ≤ k, layerOffset n l ≤ u ∧ u < layerOffset n (l + 1) ↔ (nodes[u]'hu).layer = l := by
  induction k with
  | zero =>
    intro nodes hnodes u hu l hl
    rw [allValidStates, mem_singleton] at hnodes; subst hnodes
    have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
    subst hl0
    simp [initNodes, layerOffset] at hu ⊢
    omega
  | succ k ih =>
    intro nodes hnodes
    -- By induction on `steps` in `extendLayer`: newly appended nodes have layer `k + 1` and sit at indices `≥ layerOffset n (k + 1)`.
    suffices ∀ steps (S : Finset (List (LNode (n 0)))),
        (∀ prev ∈ S, prev.length = layerOffset n (k + 1) ∧
          ∀ u (hu : u < prev.length), ∀ l ≤ k,
            layerOffset n l ≤ u ∧ u < layerOffset n (l + 1) ↔ (prev[u]'hu).layer = l) →
        ∀ ns ∈ extendLayer D_cap (k + 1) steps S,
          ns.length = layerOffset n (k + 1) + steps ∧
          ∀ u (hu : u < ns.length),
            (∀ l ≤ k, layerOffset n l ≤ u ∧ u < layerOffset n (l + 1) ↔ (ns[u]'hu).layer = l) ∧
            (layerOffset n (k + 1) ≤ u ↔ (ns[u]'hu).layer = k + 1) by
      have hS : ∀ prev ∈ allValidStates D_cap n k (Nat.le_of_succ_le hk),
          prev.length = layerOffset n (k + 1) ∧
          ∀ u (hu : u < prev.length), ∀ l ≤ k,
            layerOffset n l ≤ u ∧ u < layerOffset n (l + 1) ↔ (prev[u]'hu).layer = l := by
        intro prev hprev
        exact ⟨(allValidStates_inv D_cap n k (Nat.le_of_succ_le hk) prev hprev).2.2.1,
          ih (Nat.le_of_succ_le hk) prev hprev⟩
      obtain ⟨hlen, hprop⟩ := this (n ⟨k + 1, Nat.lt_succ_of_le hk⟩) _ hS nodes hnodes
      intro u hu l hl
      rcases Nat.lt_or_eq_of_le hl with hlt | rfl
      · exact (hprop u hu).1 l (Nat.lt_succ_iff.mp hlt)
      · have hoff : layerOffset n (k + 2) = layerOffset n (k + 1) + n ⟨k + 1, Nat.lt_succ_of_le hk⟩ := by
          unfold layerOffset; rw [sum_range_succ]; simp [Nat.lt_succ_of_le hk]
        rw [hoff, ← hlen]
        exact ⟨fun h => (hprop u hu).2.mp h.1, fun h => ⟨(hprop u hu).2.mpr h, hu⟩⟩
    intro steps S hS
    induction steps with
    | zero =>
      intro ns hns
      obtain ⟨hlen, hprop⟩ := hS ns hns
      refine ⟨by simpa using hlen, fun u hu => ⟨hprop u hu, ?_⟩⟩
      constructor
      · intro hge; omega
      · intro hlay
        -- `u < ns.length` means `u` is in some layer `≤ k`
        have hlt_l : ∀ m, u < layerOffset n m → ∃ l < m, layerOffset n l ≤ u ∧ u < layerOffset n (l + 1) := by
          intro m
          induction m with
          | zero => intro h0; simp [layerOffset] at h0
          | succ m' ihm =>
            intro hlt
            by_cases hge : layerOffset n m' ≤ u
            · exact ⟨m', Nat.lt_succ_self m', hge, hlt⟩
            · obtain ⟨l, hl, h1, h2⟩ := ihm (by omega)
              exact ⟨l, Nat.lt_succ_of_lt hl, h1, h2⟩
        obtain ⟨l, hl, h1, h2⟩ := hlt_l (k + 1) (by omega)
        have := (hprop u hu l (Nat.lt_succ_iff.mp hl)).mp ⟨h1, h2⟩
        omega
    | succ st ihs =>
      intro ns hns
      obtain ⟨prev, hprev, hmem⟩ := mem_biUnion.mp hns
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hmem
      obtain ⟨_, hstep⟩ := mem_filter.mp hc
      obtain ⟨hp, hq, _, _, _, _, _⟩ := hstep
      obtain ⟨hlen_p, hprop_p⟩ := ihs prev hprev
      have hadd : addNode (k + 1) prev c.1.1 c.1.2 c.2 =
          prev ++ [⟨.gate c.2 (prev[c.1.1]'hp).formula (prev[c.1.2]'hq).formula, k + 1, some (c.1.1, c.1.2, c.2)⟩] := by
        simp only [addNode, dite_eq_left (⟨hp, hq⟩ : c.1.1 < prev.length ∧ c.1.2 < prev.length)]
      rw [hadd]
      refine ⟨by simp [hlen_p]; omega, fun u hu => ?_⟩
      simp only [List.length_append, List.length_singleton] at hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · rw [List.getElem_append_left hlt]
        exact hprop_p u hlt
      · rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        refine ⟨fun l hl => ⟨fun h => ?_, fun h => by omega⟩, ⟨fun _ => trivial, fun _ => by omega⟩⟩
        have hmono : layerOffset n (l + 1) ≤ layerOffset n (k + 1) := by
          unfold layerOffset
          exact sum_le_sum_of_subset (range_mono (by omega))
        omega

/-- At most `2^(n 1) * ∏_{i=1}^h (n i)!` valid states share the same `formalGraph`. -/
private theorem card_same_formalGraph_le {h : ℕ} (hh : 1 ≤ h) (D_cap : ℕ) (n : Fin (h + 1) → ℕ)
    (G : Finset (Finset (Fin (n 0)) × Finset (Finset (Fin (n 0))) × Bool)) :
    ((allValidStates D_cap n h le_rfl).filter fun nodes => formalGraph nodes = G).card ≤
      2 ^ (n ⟨1, Nat.lt_succ_of_le hh⟩) * ∏ i : Fin h, (n i.succ).factorial := by
  let F := (allValidStates D_cap n h le_rfl).filter fun nodes => formalGraph nodes = G
  by_cases hFempty : F = ∅
  · rw [show ((allValidStates D_cap n h le_rfl).filter fun nodes => formalGraph nodes = G) = ∅ from hFempty]
    simp
  obtain ⟨base, hbase_mem⟩ := nonempty_iff_ne_empty.mpr hFempty
  have hbase_st : base ∈ allValidStates D_cap n h le_rfl := (mem_filter.mp hbase_mem).1
  have hbase_G : formalGraph base = G := (mem_filter.mp hbase_mem).2
  have hbase_inv := (allValidStates_inv D_cap n h le_rfl base hbase_st).1
  have hbase_len := (allValidStates_inv D_cap n h le_rfl base hbase_st).2.2.1
  -- For any `nodes ∈ F`, `nodes` has the exact same layer-by-layer support sets as `base`!
  -- Proof by induction on `l ≤ h`!
  have hsame_layer_supps : ∀ nodes ∈ F, ∀ l ≤ h,
      (∀ u (hu : u < nodes.length), (nodes[u]'hu).layer = l →
        ∃ v, ∃ hv : v < base.length, (base[v]'hv).layer = l ∧
          (nodes[u]'hu).formula.supp = (base[v]'hv).formula.supp) := by
    intro nodes hnodes
    have hst := (mem_filter.mp hnodes).1
    have hG : formalGraph nodes = formalGraph base := ((mem_filter.mp hnodes).2).trans hbase_G.symm
    have hinv := (allValidStates_inv D_cap n h le_rfl nodes hst).1
    have hmax := (allValidStates_inv D_cap n h le_rfl nodes hst).2.1
    intro l
    induction l using Nat.strong_induction_on with
    | ind l ihl =>
      intro hl u hu hlay
      by_cases hl0 : l = 0
      · subst hl0
        have hu0 : u < n 0 := (hinv.layer_zero_iff u hu).mp hlay
        refine ⟨u, lt_of_lt_of_le hu0 hbase_inv.init_le, ?_, ?_⟩
        · rw [hbase_inv.init_atoms ⟨u, hu0⟩]
        · rw [hinv.init_atoms ⟨u, hu0⟩, hbase_inv.init_atoms ⟨u, hu0⟩]
      · have hu_ge : n 0 ≤ u := by
          by_contra hlt; push Not at hlt
          have := (hinv.layer_zero_iff u hu).mpr hlt; omega
        have hps := hinv.parents_spec u hu
        cases hpar : (nodes[u]'hu).parents with
        | none => rw [hpar] at hps; omega
        | some triple =>
          rcases triple with ⟨p, q, o⟩
          rw [hpar] at hps
          obtain ⟨hp, hq, _, hpl, hql⟩ := hps
          have hmemG : ((nodes[u]'hu).formula.supp,
              {(nodes[p]'(lt_trans hp hu)).formula.supp, (nodes[q]'(lt_trans hq hu)).formula.supp}, o) ∈
              formalGraph base := by
            rw [← hG]
            refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_range.mpr hu, hu_ge⟩, ?_⟩
            simp only [dite_eq_left hu, hpar,
              dite_eq_left (⟨lt_trans hp hu, lt_trans hq hu⟩ : p < nodes.length ∧ q < nodes.length)]
          obtain ⟨v, hv_mem, hv_eq⟩ := mem_image.mp hmemG
          obtain ⟨hv_r, hv_ge⟩ := mem_filter.mp hv_mem
          have hv : v < base.length := mem_range.mp hv_r
          have hps_b := hbase_inv.parents_spec v hv
          cases hpar_b : (base[v]'hv).parents with
          | none => rw [hpar_b] at hps_b; omega
          | some triple_b =>
            rcases triple_b with ⟨pb, qb, ob⟩
            rw [hpar_b] at hps_b
            obtain ⟨hpb, hqb, _, hpl_b, hql_b⟩ := hps_b
            simp only [dite_eq_left hv, hpar_b,
              dite_eq_left (⟨lt_trans hpb hv, lt_trans hqb hv⟩ : pb < base.length ∧ qb < base.length),
              Prod.mk.injEq] at hv_eq
            obtain ⟨hsupp_eq, hpairs_eq, _⟩ := hv_eq
            -- Match parents `p, q` to `pb, qb` using `ihl` to show `(base[v]'hv).layer = l`!
            obtain ⟨vp, hvp, hvpl, hvps⟩ := ihl (l - 1) (by omega) (by omega) p (lt_trans hp hu) (by omega)
            have hql_lt : (nodes[q]'(lt_trans hq hu)).layer < l := by
              by_cases h1 : l = 1
              · rw [hlay, ite_eq_left h1] at hql; omega
              · rw [hlay, ite_eq_right h1] at hql; omega
            obtain ⟨vq, hvq, hvql, hvqs⟩ := ihl (nodes[q]'(lt_trans hq hu)).layer hql_lt (by omega)
              q (lt_trans hq hu) rfl
            -- `vp` and `vq` are in `{pb, qb}` because their supports are in `{supp pb, supp qb}`!
            have hvp_in : vp = pb ∨ vp = qb := by
              have hmem : (base[vp]'hvp).formula.supp ∈
                  ({(base[pb]'(lt_trans hpb hv)).formula.supp, (base[qb]'(lt_trans hqb hv)).formula.supp} : Finset _) := by
                rw [hpairs_eq, ← hvps]; exact mem_insert_self ..
              rcases mem_insert.mp hmem with h1 | h2
              · exact Or.inl (stateInv_supp_inj hbase_inv hvp (lt_trans hpb hv) h1)
              · exact Or.inr (stateInv_supp_inj hbase_inv hvp (lt_trans hqb hv) (mem_singleton.mp h2))
            have hvq_in : vq = pb ∨ vq = qb := by
              have hmem : (base[vq]'hvq).formula.supp ∈
                  ({(base[pb]'(lt_trans hpb hv)).formula.supp, (base[qb]'(lt_trans hqb hv)).formula.supp} : Finset _) := by
                rw [hpairs_eq, ← hvqs]; exact mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp hmem with h1 | h2
              · exact Or.inl (stateInv_supp_inj hbase_inv hvq (lt_trans hpb hv) h1)
              · exact Or.inr (stateInv_supp_inj hbase_inv hvq (lt_trans hqb hv) (mem_singleton.mp h2))
            -- In `base`, `layer v = 1 + max (layer pb) (layer qb) = 1 + max (layer vp) (layer vq) = l`!
            have hvb_pos : 1 ≤ (base[v]'hv).layer := by
              have := (hbase_inv.layer_zero_iff v hv).not.mpr (by omega); omega
            have hqb_le : (base[qb]'(lt_trans hqb hv)).layer ≤ (base[v]'hv).layer - 1 := by
              by_cases h1 : (base[v]'hv).layer = 1
              · rw [ite_eq_left h1] at hql_b; omega
              · rw [ite_eq_right h1] at hql_b; omega
            have hv_lay : (base[v]'hv).layer = l := by
              rcases hvp_in with rfl | rfl
              · omega
              · -- `vp = qb` means `l - 1 = layer qb ≤ layer v - 1`, and if `vq = pb` then `layer pb = layer q ≤ l - 1`
                rcases hvq_in with rfl | hEq
                · omega
                · exfalso
                  -- `vp = qb` and `vq = qb` implies `supp p = supp q`, impossible!
                  have hpq_supp : (nodes[p]'(lt_trans hp hu)).formula.supp = (nodes[q]'(lt_trans hq hu)).formula.supp := by
                    rw [hvps, hvqs]; simp only [hEq]
                  have := stateInv_supp_inj hinv (lt_trans hp hu) (lt_trans hq hu) hpq_supp
                  have hv_f := hinv.valid_form u hu
                  have hps_f := hinv.parents_spec u hu; rw [hpar] at hps_f
                  rw [hps_f.2.2.1] at hv_f
                  obtain ⟨a, ha⟩ := (nodes[p]'(lt_trans hp hu)).formula.supp_nonempty
                  exact disjoint_left.mp hv_f.2.2 ha (hpq_supp ▸ ha)
            exact ⟨v, hv, hv_lay, hsupp_eq.symm⟩
  -- Build the injection `F → (Fin (n ⟨1, _⟩) → Bool) × ((i : Fin h) → Equiv.Perm (Fin (n i.succ)))`
  let Target := (Fin (n ⟨1, Nat.lt_succ_of_le hh⟩) → Bool) × ((i : Fin h) → Equiv.Perm (Fin (n i.succ)))
  have hlayer_bij : ∀ (x : F) (i : Fin h),
      ∃ σ : Equiv.Perm (Fin (n i.succ)),
        ∀ k : Fin (n i.succ),
          let u := layerOffset n i.succ.val + k.val
          let v := layerOffset n i.succ.val + (σ k).val
          ∃ (hu : u < x.val.length) (hv : v < base.length),
            (x.val[u]'hu).formula.supp = (base[v]'hv).formula.supp := by
    intro x i
    have hx_st := (mem_filter.mp x.property).1
    have hx_inv := (allValidStates_inv D_cap n h le_rfl x.val hx_st).1
    have hx_len := (allValidStates_inv D_cap n h le_rfl x.val hx_st).2.2.1
    have hoff_succ : layerOffset n (i.succ.val + 1) = layerOffset n i.succ.val + n i.succ := by
      unfold layerOffset; rw [sum_range_succ, dite_eq_left i.succ.isLt]
    have hoff_le : layerOffset n (i.succ.val + 1) ≤ x.val.length := by
      rw [hx_len]; unfold layerOffset
      exact sum_le_sum_of_subset (range_mono (by omega))
    have hoff_le_b : layerOffset n (i.succ.val + 1) ≤ base.length := by
      rw [hbase_len]; unfold layerOffset
      exact sum_le_sum_of_subset (range_mono (by omega))
    have hmap_ex : ∀ k : Fin (n i.succ),
        ∃ m : Fin (n i.succ),
          (x.val[layerOffset n i.succ.val + k.val]'(by omega)).formula.supp =
          (base[layerOffset n i.succ.val + m.val]'(by omega)).formula.supp := by
      intro k
      let u := layerOffset n i.succ.val + k.val
      have hu : u < x.val.length := by omega
      have hlay : (x.val[u]'hu).layer = i.succ.val :=
        (allValidStates_layer_at D_cap n h le_rfl x.val hx_st u hu i.succ.val (by omega)).mp (by omega)
      obtain ⟨v, hv, hvlay, hseq⟩ := hsame_layer_supps x.val x.property i.succ.val (by omega) u hu hlay
      have hv_rng := (allValidStates_layer_at D_cap n h le_rfl base hbase_st v hv i.succ.val (by omega)).mpr hvlay
      refine ⟨⟨v - layerOffset n i.succ.val, by omega⟩, ?_⟩
      simpa only [show layerOffset n i.succ.val + (v - layerOffset n i.succ.val) = v by omega] using hseq
    choose f hf using hmap_ex
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hEq
      have h1 := hf k₁; have h2 := hf k₂
      rw [hEq] at h1
      have hsupp := h1.trans h2.symm
      have hu_eq := stateInv_supp_inj hx_inv (by omega) (by omega) hsupp
      exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin (n i.succ)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    exact ⟨σ, fun k => ⟨by omega, by omega, hf k⟩⟩
  choose permOf hpermOf using hlayer_bij
  let dirOf (x : F) (k : Fin (n ⟨1, Nat.lt_succ_of_le hh⟩)) : Bool :=
    let u := layerOffset n 1 + k.val
    if hu : u < x.val.length then
      match (x.val[u]'hu).parents with
      | some (p, q, _) => decide (p < q)
      | none => false
    else false
  let enc (x : F) : Target := (dirOf x, permOf x)
  have henc_inj : Function.Injective enc := by
    intro x y hxy
    have hdir : dirOf x = dirOf y := congrArg Prod.fst hxy
    have hperm : permOf x = permOf y := congrArg Prod.snd hxy
    have hx_st := (mem_filter.mp x.property).1
    have hy_st := (mem_filter.mp y.property).1
    have hx_inv := (allValidStates_inv D_cap n h le_rfl x.val hx_st).1
    have hy_inv := (allValidStates_inv D_cap n h le_rfl y.val hy_st).1
    have hx_len := (allValidStates_inv D_cap n h le_rfl x.val hx_st).2.2.1
    have hy_len := (allValidStates_inv D_cap n h le_rfl y.val hy_st).2.2.1
    have hlen_eq : x.val.length = y.val.length := hx_len.trans hy_len.symm
    have hG_eq : formalGraph x.val = formalGraph y.val :=
      ((mem_filter.mp x.property).2).trans ((mem_filter.mp y.property).2).symm
    -- First show `x.val[u]` and `y.val[u]` have the SAME support for all `u`!
    have hsame_supp : ∀ u (hu : u < x.val.length),
        (x.val[u]'hu).formula.supp = (y.val[u]'(hlen_eq ▸ hu)).formula.supp := by
      intro u hu
      by_cases hu0 : u < n 0
      · rw [hx_inv.init_atoms ⟨u, hu0⟩, hy_inv.init_atoms ⟨u, hu0⟩]
      · have hlay_pos : 1 ≤ (x.val[u]'hu).layer := by
          have := (hx_inv.layer_zero_iff u hu).not.mpr hu0; omega
        have hlay_le : (x.val[u]'hu).layer ≤ h :=
          (allValidStates_inv D_cap n h le_rfl x.val hx_st).2.1 u hu
        let i : Fin h := ⟨(x.val[u]'hu).layer - 1, by omega⟩
        have hi_eq : i.succ.val = (x.val[u]'hu).layer := by simp [i]; omega
        have hu_rng := (allValidStates_layer_at D_cap n h le_rfl x.val hx_st u hu i.succ.val (by omega)).mpr hi_eq.symm
        have hoff_succ : layerOffset n (i.succ.val + 1) = layerOffset n i.succ.val + n i.succ := by
          unfold layerOffset; rw [sum_range_succ, dite_eq_left i.succ.isLt]
        let k : Fin (n i.succ) := ⟨u - layerOffset n i.succ.val, by have := hu_rng.1; have := hu_rng.2; omega⟩
        have huk : layerOffset n i.succ.val + k.val = u := by
          have := hu_rng.1; simp only [k, Fin.val_succ] at *; omega
        obtain ⟨hux, hvb, hxb⟩ := hpermOf x i k
        obtain ⟨huy, hvb', hyb⟩ := hpermOf y i k
        have hperm_eq : permOf x i k = permOf y i k := congrArg (fun σ => σ k) (congrFun hperm i)
        simp only [huk] at hxb hyb
        have hidx : layerOffset n i.succ.val + (permOf x i k).val = layerOffset n i.succ.val + (permOf y i k).val := by
          rw [hperm_eq]
        exact hxb.trans (by simp only [hidx]; exact hyb.symm)
    -- Now prove `x.val[u] = y.val[u]` by strong induction on `u`!
    apply Subtype.ext
    apply List.ext_getElem hlen_eq
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ihu =>
      intro hux huy
      by_cases hu0 : u < n 0
      · rw [hx_inv.init_atoms ⟨u, hu0⟩, hy_inv.init_atoms ⟨u, hu0⟩]
      · have hlay_x : (x.val[u]'hux).layer = (y.val[u]'huy).layer := by
          have hlay_le := (allValidStates_inv D_cap n h le_rfl x.val hx_st).2.1 u hux
          have hrng := (allValidStates_layer_at D_cap n h le_rfl x.val hx_st u hux _ hlay_le).mpr rfl
          exact ((allValidStates_layer_at D_cap n h le_rfl y.val hy_st u huy _ hlay_le).mp hrng).symm
        have hpsx := hx_inv.parents_spec u hux
        have hpsy := hy_inv.parents_spec u huy
        cases hparx : (x.val[u]'hux).parents with
        | none => rw [hparx] at hpsx; omega
        | some tx =>
          cases hpary : (y.val[u]'huy).parents with
          | none => rw [hpary] at hpsy; omega
          | some ty =>
            rcases tx with ⟨px, qx, ox⟩
            rcases ty with ⟨py, qy, oy⟩
            rw [hparx] at hpsx; rw [hpary] at hpsy
            obtain ⟨hpx, hqx, hfx, hplx, hqlx⟩ := hpsx
            obtain ⟨hpy, hqy, hfy, hply, hqly⟩ := hpsy
            -- Since `formalGraph x.val = formalGraph y.val` and `supp x[u] = supp y[u]`,
            -- the triple `(supp, {supp p, supp q}, o)` for `u` matches!
            have hmemG : ((x.val[u]'hux).formula.supp,
                {(x.val[px]'(lt_trans hpx hux)).formula.supp, (x.val[qx]'(lt_trans hqx hux)).formula.supp}, ox) ∈
                formalGraph y.val := by
              rw [← hG_eq]
              refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_range.mpr hux, by omega⟩, ?_⟩
              simp only [dite_eq_left hux, hparx,
                dite_eq_left (⟨lt_trans hpx hux, lt_trans hqx hux⟩ : px < x.val.length ∧ qx < x.val.length)]
            obtain ⟨v, hv_mem, hv_eq⟩ := mem_image.mp hmemG
            obtain ⟨hv_r, hv_ge⟩ := mem_filter.mp hv_mem
            have hv : v < y.val.length := mem_range.mp hv_r
            have hpsv := hy_inv.parents_spec v hv
            cases hparv : (y.val[v]'hv).parents with
            | none => rw [hparv] at hpsv; omega
            | some tv =>
              rcases tv with ⟨pv, qv, ov⟩
              rw [hparv] at hpsv
              obtain ⟨hpv, hqv, _, _, _⟩ := hpsv
              simp only [dite_eq_left hv, hparv,
                dite_eq_left (⟨lt_trans hpv hv, lt_trans hqv hv⟩ : pv < y.val.length ∧ qv < y.val.length),
                Prod.mk.injEq] at hv_eq
              have hvu : v = u := stateInv_supp_inj hy_inv hv huy (hv_eq.1.trans (hsame_supp u hux))
              subst v
              rw [hpary] at hparv
              simp only [Option.some.injEq, Prod.mk.injEq] at hparv
              obtain ⟨rfl, rfl, rfl⟩ := hparv
              obtain ⟨_, hpairs_eq, ho_eq⟩ := hv_eq
              -- So `{px, qx} = {py, qy}` as indices!
              have hpx_in : px = py ∨ px = qy := by
                have hmem : (y.val[px]'(lt_trans hpx huy)).formula.supp ∈
                    ({(y.val[py]'(lt_trans hpy huy)).formula.supp, (y.val[qy]'(lt_trans hqy huy)).formula.supp} : Finset _) := by
                  rw [hpairs_eq, ← hsame_supp px (lt_trans hpx hux)]; exact mem_insert_self ..
                rcases mem_insert.mp hmem with h1 | h2
                · exact Or.inl (stateInv_supp_inj hy_inv (lt_trans hpx huy) (lt_trans hpy huy) h1)
                · exact Or.inr (stateInv_supp_inj hy_inv (lt_trans hpx huy) (lt_trans hqy huy) (mem_singleton.mp h2))
              have hqx_in : qx = py ∨ qx = qy := by
                have hmem : (y.val[qx]'(lt_trans hqx huy)).formula.supp ∈
                    ({(y.val[py]'(lt_trans hpy huy)).formula.supp, (y.val[qy]'(lt_trans hqy huy)).formula.supp} : Finset _) := by
                  rw [hpairs_eq, ← hsame_supp qx (lt_trans hqx hux)]; exact mem_insert_of_mem (mem_singleton_self _)
                rcases mem_insert.mp hmem with h1 | h2
                · exact Or.inl (stateInv_supp_inj hy_inv (lt_trans hqx huy) (lt_trans hpy huy) h1)
                · exact Or.inr (stateInv_supp_inj hy_inv (lt_trans hqx huy) (lt_trans hqy huy) (mem_singleton.mp h2))
              have hpq_ne_x : px ≠ qx := by
                intro hEq; subst hEq
                have hv_f := hx_inv.valid_form u hux; rw [hfx] at hv_f
                obtain ⟨a, ha⟩ := (x.val[px]'(lt_trans hpx hux)).formula.supp_nonempty
                exact disjoint_left.mp hv_f.2.2 ha ha
              have hpq_eq : px = py ∧ qx = qy := by
                by_cases hlay1 : (x.val[u]'hux).layer = 1
                · -- Layer 1: use `dirOf x = dirOf y`!
                  have hu_rng := (allValidStates_layer_at D_cap n h le_rfl x.val hx_st u hux 1 hh).mpr hlay1
                  have hoff2 : layerOffset n (1 + 1) = layerOffset n 1 + n ⟨1, Nat.lt_succ_of_le hh⟩ := by
                    unfold layerOffset; rw [sum_range_succ, dite_eq_left (Nat.lt_succ_of_le hh)]
                  let k : Fin (n ⟨1, Nat.lt_succ_of_le hh⟩) := ⟨u - layerOffset n 1, by have := hu_rng.1; have := hu_rng.2; omega⟩
                  have hdir_k := congrFun hdir k
                  have huk : layerOffset n 1 + k.val = u := by have := hu_rng.1; simp [k]; omega
                  simp only [dirOf, huk, dite_eq_left hux, dite_eq_left huy, hparx, hpary] at hdir_k
                  rcases hpx_in with rfl | rfl <;> rcases hqx_in with hq1 | hq2
                  · exact absurd hq1.symm hpq_ne_x
                  · exact ⟨rfl, hq2⟩
                  · subst hq1
                    have : (px < qx) ↔ (qx < px) := by
                      simpa [decide_eq_decide] using hdir_k
                    omega
                  · exact absurd hq2.symm hpq_ne_x
                · -- Layer ≥ 2: `layer px = layer u - 1 ≠ layer qy ≤ layer u - 2`, so `px ≠ qy`!
                  have hlay_ge2 : 2 ≤ (x.val[u]'hux).layer := by
                    have := (hx_inv.layer_zero_iff u hux).not.mpr hu0; omega
                  rw [ite_eq_right (by omega)] at hqly
                  have hpx_ne_qy : px ≠ qy := by
                    intro hEq; subst hEq
                    have hpx_eq := ihu px hpx (lt_trans hpx hux) (lt_trans hpx huy)
                    have hpl : (y.val[px]'(lt_trans hpx huy)).layer = (x.val[u]'hux).layer - 1 := by
                      rw [← hpx_eq]; exact hplx
                    omega
                  rcases hpx_in with rfl | hbad
                  · rcases hqx_in with hq1 | hq2
                    · exact absurd hq1.symm hpq_ne_x
                    · exact ⟨rfl, hq2⟩
                  · exact absurd hbad hpx_ne_qy
              obtain ⟨rfl, rfl⟩ := hpq_eq
              have hpx_eq := ihu px hpx (lt_trans hpx hux) (lt_trans hpx huy)
              have hqx_eq := ihu qx hqx (lt_trans hqx hux) (lt_trans hqx huy)
              cases hx_nd : x.val[u]'hux with
              | mk fx lx parx =>
                cases hy_nd : y.val[u]'huy with
                | mk fy ly pary =>
                  rw [hx_nd] at hfx hlay_x hparx
                  rw [hy_nd] at hfy hlay_x hpary
                  dsimp only at hfx hlay_x hparx hfy hpary
                  have hfeq : fx = fy := by rw [hfx, hfy, ho_eq, hpx_eq, hqx_eq]
                  have hpeq : parx = pary := by rw [hparx, hpary, ho_eq]
                  rw [hfeq, hlay_x, hpeq]
  have hcard_le := Fintype.card_le_of_injective enc henc_inj
  simp only [Target, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_pi, Fintype.card_perm] at hcard_le
  exact hcard_le

/-- Finite lower bound on the monotone all-gates family `F` constructed from a fixed `AtomDict`
    and layer schedule `n : Fin (h + 1) → ℕ`. -/
private theorem exists_layered_family_finite {d₀ h D_cap : ℕ} (hh : 1 ≤ h) (hD : 2 ≤ D_cap)
    (n : Fin (h + 1) → ℕ)
    (dict : AtomDict d₀ (n 0) (2 * 2 ^ h)) :
    let s := dict.dictProg.length + ∑ i : Fin h, n i.succ
    let QPool (i : Fin h) : ℕ :=
      if i.val = 0 then n 0 else ∑ l ∈ range i.val, (if hl : l < h + 1 then n ⟨l, hl⟩ else 0)
    let B (i : Fin h) : ℕ :=
      2 * (n i.castSucc - 2 * s / D_cap) *
        (QPool i - 2 * s / D_cap - 4 * (2 ^ h) ^ 2 * D_cap ^ (2 * h))
    ∃ F : Finset (Finset (Table (Fin (d₀ + 1)))),
      (∀ T ∈ F, AllGatesSet T s ∧ ∀ f ∈ T, MonotoneTable f) ∧
      (∏ i : Fin h, (B i) ^ (n i.succ)) ≤
        F.card * (2 ^ (n ⟨1, Nat.lt_succ_of_le hh⟩) * ∏ i : Fin h, (n i.succ).factorial) := by
  intro s QPool B
  let States := allValidStates D_cap n h le_rfl
  let F := States.image (stateTables dict)
  have hsum_new : ∀ nodes ∈ States, nodes.length - n 0 = ∑ i : Fin h, n i.succ := by
    intro nodes hnodes
    have hlen := (allValidStates_inv D_cap n h le_rfl nodes hnodes).2.2.1
    have hsplit : ∑ i ∈ range (h + 1), (if hi : i < h + 1 then n ⟨i, hi⟩ else 0) =
        n 0 + ∑ i : Fin h, n i.succ := by
      rw [sum_range_succ', dite_eq_left (Nat.succ_pos h), add_comm]
      congr 1
      symm
      calc ∑ i : Fin h, n i.succ
          = ∑ i : Fin h, (if hi : i.val + 1 < h + 1 then n ⟨i.val + 1, hi⟩ else 0) :=
            sum_congr rfl fun i _ => by rw [dite_eq_left (Nat.succ_lt_succ i.isLt)]; rfl
        _ = ∑ k ∈ range h, (if hi : k + 1 < h + 1 then n ⟨k + 1, hi⟩ else 0) :=
            Fin.sum_univ_eq_sum_range (fun k => if hi : k + 1 < h + 1 then n ⟨k + 1, hi⟩ else 0) h
    omega
  refine ⟨F, ?_, ?_⟩
  · intro T hT
    obtain ⟨nodes, hnodes, rfl⟩ := mem_image.mp hT
    obtain ⟨hinv, hmax, _, _⟩ := allValidStates_inv D_cap n h le_rfl nodes hnodes
    have h := stateTables_allGates dict nodes hinv hmax
    rwa [hsum_new nodes hnodes] at h
  · -- 1. Lower bound `States.card` by induction on `k ≤ h`
    have hStates_ge : ∀ k (hk : k ≤ h),
        (∏ i ∈ range k, (if hi : i < h then (B ⟨i, hi⟩) ^ (n ⟨i + 1, Nat.succ_lt_succ hi⟩) else 1)) ≤
        (allValidStates D_cap n k hk).card := by
      intro k hk
      induction k with
      | zero => simp [allValidStates]
      | succ k ih =>
        rw [prod_range_succ, dite_eq_left (by omega : k < h)]
        let cnt : ℕ → ℕ := fun l => if hl : l < h + 1 then n ⟨l, hl⟩ else 0
        let m₀ := ∑ l ∈ range (k + 1), cnt l
        have hS : ∀ prev ∈ allValidStates D_cap n k (Nat.le_of_succ_le hk),
            StateInv D_cap prev ∧
            (∀ u (hu : u < prev.length), (prev[u]'hu).layer ≤ k + 1) ∧
            prev.length = m₀ ∧
            (∀ l < k + 1, layerCount prev l = cnt l) ∧
            layerCount prev (k + 1) = 0 := by
          intro prev hprev
          obtain ⟨hinv, hmax, hlen, hcnt⟩ := allValidStates_inv D_cap n k (Nat.le_of_succ_le hk) prev hprev
          refine ⟨hinv, fun u hu => (hmax u hu).trans (Nat.le_succ k), hlen,
            fun l hl => hcnt l (Nat.lt_succ_iff.mp hl), ?_⟩
          unfold layerCount
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro nd hnd
          obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hnd
          have := hmax u hu; simp; omega
        have hlen_le_s : m₀ + n ⟨k + 1, Nat.lt_succ_of_le hk⟩ - n 0 ≤ s := by
          have h1 : m₀ + n ⟨k + 1, Nat.lt_succ_of_le hk⟩ = ∑ l ∈ range (k + 2), cnt l := by
            rw [sum_range_succ]; simp only [cnt, m₀, dite_eq_left (Nat.lt_succ_of_le hk)]
          have h2 : ∑ l ∈ range (k + 2), cnt l ≤ ∑ l ∈ range (h + 1), cnt l :=
            sum_le_sum_of_subset (range_mono (by omega))
          have h3 : ∑ l ∈ range (h + 1), cnt l = n 0 + ∑ i : Fin h, n i.succ := by
            rw [sum_range_succ']
            simp only [cnt, dite_eq_left (Nat.succ_pos h)]
            rw [add_comm]; congr 1; symm
            calc ∑ i : Fin h, n i.succ
                = ∑ i : Fin h, (if hi : i.val + 1 < h + 1 then n ⟨i.val + 1, hi⟩ else 0) :=
                  sum_congr rfl fun i _ => by rw [dite_eq_left (Nat.succ_lt_succ i.isLt)]; rfl
              _ = ∑ j ∈ range h, (if hj : j + 1 < h + 1 then n ⟨j + 1, hj⟩ else 0) :=
                  Fin.sum_univ_eq_sum_range (fun j => if hj : j + 1 < h + 1 then n ⟨j + 1, hj⟩ else 0) h
          omega
        have hB_ok : ∀ nodes : List (LNode (n 0)),
            StateInv D_cap nodes →
            (∀ u (hu : u < nodes.length), (nodes[u]'hu).layer ≤ h) →
            nodes.length ≤ m₀ + n ⟨k + 1, Nat.lt_succ_of_le hk⟩ →
            (∀ l < k + 1, layerCount nodes l = cnt l) →
            B ⟨k, by omega⟩ ≤
              2 * (cnt k - 2 * (nodes.length - n 0) / D_cap) *
                ((if k + 1 = 1 then cnt 0 else ∑ l ∈ range k, cnt l) -
                  2 * (nodes.length - n 0) / D_cap - 4 * (2 ^ h) ^ 2 * D_cap ^ (2 * h)) := by
          intro nodes _ _ hlen _
          have hdiv : 2 * (nodes.length - n 0) / D_cap ≤ 2 * s / D_cap :=
            Nat.div_le_div_right (Nat.mul_le_mul_left 2 (by omega))
          have hcnt_k : cnt k = n (⟨k, by omega⟩ : Fin h).castSucc := by
            simp only [cnt, dite_eq_left (by omega : k < h + 1), Fin.castSucc_mk]
          have hq_eq : (if k + 1 = 1 then cnt 0 else ∑ l ∈ range k, cnt l) = QPool ⟨k, by omega⟩ := by
            by_cases hk0 : k = 0
            · subst hk0; simp [QPool, cnt]
            · simp [QPool, hk0, cnt]
          rw [hcnt_k, hq_eq]
          dsimp only [B]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left hdiv _))
            (Nat.sub_le_sub_right (Nat.sub_le_sub_left hdiv _) _)
        have hext := card_extendLayer_ge (Nat.succ_pos k) hD h hk cnt hB_ok hS
        exact (Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hk))).trans hext
    have hprod_eq : (∏ i ∈ range h, (if hi : i < h then (B ⟨i, hi⟩) ^ (n ⟨i + 1, Nat.succ_lt_succ hi⟩) else 1)) =
        ∏ i : Fin h, (B i) ^ (n i.succ) := by
      symm
      calc ∏ i : Fin h, (B i) ^ (n i.succ)
          = ∏ i : Fin h, (if hi : i.val < h then (B ⟨i.val, hi⟩) ^ (n ⟨i.val + 1, Nat.succ_lt_succ hi⟩) else 1) :=
            prod_congr rfl fun i _ => by rw [dite_eq_left i.isLt]; rfl
        _ = ∏ i ∈ range h, (if hi : i < h then (B ⟨i, hi⟩) ^ (n ⟨i + 1, Nat.succ_lt_succ hi⟩) else 1) :=
            Fin.prod_univ_eq_prod_range (fun i => if hi : i < h then (B ⟨i, hi⟩) ^ (n ⟨i + 1, Nat.succ_lt_succ hi⟩) else 1) h
    have hStates_card : ∏ i : Fin h, (B i) ^ (n i.succ) ≤ States.card :=
      hprod_eq ▸ hStates_ge h le_rfl
    -- 2. Fibre bound: each `T ∈ F` has at most `2^(n 1) * ∏ (n i)!` preimages in `States`.
    have hfibre : ∀ T ∈ F, (States.filter fun nodes => stateTables dict nodes = T).card ≤
        2 ^ (n ⟨1, Nat.lt_succ_of_le hh⟩) * ∏ i : Fin h, (n i.succ).factorial := by
      intro T hT
      obtain ⟨nodes₀, hnodes₀, rfl⟩ := mem_image.mp hT
      have hsub : (States.filter fun nodes => stateTables dict nodes = stateTables dict nodes₀) ⊆
          (States.filter fun nodes => formalGraph nodes = formalGraph nodes₀) := by
        intro nodes hnodes
        obtain ⟨hst, hteq⟩ := mem_filter.mp hnodes
        refine mem_filter.mpr ⟨hst, ?_⟩
        exact stateTables_eq_implies_formalGraph_eq dict
          (allValidStates_inv D_cap n h le_rfl nodes hst).1
          (allValidStates_inv D_cap n h le_rfl nodes₀ hnodes₀).1
          (allValidStates_inv D_cap n h le_rfl nodes hst).2.1
          (allValidStates_inv D_cap n h le_rfl nodes₀ hnodes₀).2.1
          hteq
      exact (card_le_card hsub).trans (card_same_formalGraph_le hh D_cap n (formalGraph nodes₀))
    have hStates_le : States.card ≤ F.card * (2 ^ (n ⟨1, Nat.lt_succ_of_le hh⟩) * ∏ i : Fin h, (n i.succ).factorial) := by
      have hcov : States ⊆ F.biUnion fun T => States.filter fun nodes => stateTables dict nodes = T := by
        intro nodes hnodes
        exact mem_biUnion.mpr ⟨stateTables dict nodes, mem_image_of_mem _ hnodes, mem_filter.mpr ⟨hnodes, rfl⟩⟩
      calc States.card ≤ ∑ T ∈ F, (States.filter fun nodes => stateTables dict nodes = T).card :=
            (card_le_card hcov).trans card_biUnion_le
        _ ≤ ∑ _T ∈ F, (2 ^ (n ⟨1, Nat.lt_succ_of_le hh⟩) * ∏ i : Fin h, (n i.succ).factorial) :=
            sum_le_sum hfibre
        _ = F.card * (2 ^ (n ⟨1, Nat.lt_succ_of_le hh⟩) * ∏ i : Fin h, (n i.succ).factorial) := by
            simp [sum_const, smul_eq_mul]
    exact hStates_card.trans hStates_le

/-! ### Section 4d: Parameter Schedule and Asymptotic Entropy Lower Bound -/

private theorem pow_two_ge_sq (t : ℕ) (ht : 4 ≤ t) : t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

private theorem pow_two_ge_pow_four (t : ℕ) (ht : 16 ≤ t) : t ^ 4 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have h1 : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      have hk1 : 1 ≤ k := by omega
      have h2 : 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 ≤ k ^ 4 := by
        have : 6 * k ^ 2 ≤ k ^ 3 := by nlinarith
        have : 4 * k + 1 ≤ k ^ 3 := by nlinarith
        nlinarith
      nlinarith
    omega

private theorem middle_choose_ge (d : ℕ) : 2 ^ d ≤ (d + 1) * Nat.choose d (d / 2) := by
  calc 2 ^ d = ∑ k ∈ range (d + 1), Nat.choose d k := (Nat.sum_range_choose d).symm
    _ ≤ ∑ _k ∈ range (d + 1), Nat.choose d (d / 2) := sum_le_sum fun k _ => Nat.choose_le_middle k d
    _ = (d + 1) * Nat.choose d (d / 2) := by simp [sum_const, smul_eq_mul]

private theorem log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private theorem log_two_lt_one : Real.log 2 < 1 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by positivity) hexp
    _ = 1 := Real.log_exp 1

private theorem pow_le_pow_iff_le_nat {a b k : ℕ} (hk : 1 ≤ k) : a ^ k ≤ b ^ k ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := Nat.pow_lt_pow_left hlt (by omega : k ≠ 0)
    omega
  · exact fun h => Nat.pow_le_pow_left h k

/-- Geometric tail bound: `∑_{j=0}^{r-1} (64^j * a + 1) / 2^(64^j * a) ≤ 3 / a` for `a ≥ 4`. -/
private theorem geom_tail_sum_bound {a : ℕ} (ha : 4 ≤ a) (r : ℕ) :
    ∑ j ∈ range r, (((64 ^ j * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (64 ^ j * a)) ≤ 3 / (a : ℝ) := by
  have hterm : ∀ j ∈ range r,
      (((64 ^ j * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (64 ^ j * a)) ≤
        (2 / (a : ℝ)) * ((1 / 64 : ℝ) ^ j) := by
    intro j _
    let t := 64 ^ j * a
    have ht4 : 4 ≤ t := by
      have : 1 ≤ 64 ^ j := Nat.one_le_pow j 64 (by decide)
      dsimp only [t]; nlinarith
    have ht_sq : (t : ℝ) ^ 2 ≤ (2 : ℝ) ^ t := by exact_mod_cast pow_two_ge_sq t ht4
    have ht_pos : (0 : ℝ) < t := by positivity
    have ht4r : (4 : ℝ) ≤ t := by exact_mod_cast ht4
    have h1 : ((t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t ≤ ((t + 1 : ℕ) : ℝ) / (t : ℝ) ^ 2 := by
      gcongr
    have h2 : ((t + 1 : ℕ) : ℝ) / (t : ℝ) ^ 2 ≤ 2 / (t : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) ht_pos]
      push_cast; nlinarith
    have h3 : 2 / (t : ℝ) = (2 / (a : ℝ)) * ((1 / 64 : ℝ) ^ j) := by
      have ha_pos : (0 : ℝ) < a := by positivity
      simp only [t, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
      field_simp
    linarith
  have hgeom : ∑ j ∈ range r, ((1 / 64 : ℝ) ^ j) ≤ 3 / 2 := by
    have h1 : (1 - (1 / 64 : ℝ)) * ∑ j ∈ range r, ((1 / 64 : ℝ) ^ j) = 1 - (1 / 64 : ℝ) ^ r := by
      have := geom_sum_mul (1 / 64 : ℝ) r
      linarith
    have hnn : (0 : ℝ) ≤ (1 / 64 : ℝ) ^ r := by positivity
    linarith
  calc ∑ j ∈ range r, (((64 ^ j * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (64 ^ j * a))
      ≤ ∑ j ∈ range r, (2 / (a : ℝ)) * ((1 / 64 : ℝ) ^ j) := sum_le_sum hterm
    _ = (2 / (a : ℝ)) * ∑ j ∈ range r, ((1 / 64 : ℝ) ^ j) := (mul_sum ..).symm
    _ ≤ (2 / (a : ℝ)) * (3 / 2) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 3 / (a : ℝ) := by ring

/-- `Real.log (1 - x) ≥ -2 * x` for `0 ≤ x ≤ 1/2`. -/
private theorem log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (1 / (1 - x)) = -Real.log (1 - x) := by rw [one_div, Real.log_inv]
  have h3 : 1 / (1 - x) - 1 ≤ 2 * x := by
    rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  linarith

/-- For `m ≥ 10`, `25 * (m + 1) ≤ 2 ^ m`. -/
private theorem twentyfive_mul_le_pow_two (m : ℕ) (hm : 10 ≤ m) : 25 * (m + 1) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

private theorem le_clog_of_pow_le {a b : ℕ} (h : 2 ^ a ≤ b) : a ≤ Nat.clog 2 b := by
  by_contra hlt; push Not at hlt
  have h1 : b ≤ 2 ^ Nat.clog 2 b := Nat.le_pow_clog (by decide) b
  have h2 : 2 ^ Nat.clog 2 b < 2 ^ a := Nat.pow_lt_pow_right (by decide) hlt
  omega

private theorem pow_pred_clog_lt {b : ℕ} (hb : 2 ≤ b) : 2 ^ (Nat.clog 2 b - 1) < b := by
  have hpos : 1 ≤ Nat.clog 2 b := le_clog_of_pow_le (by simpa using hb)
  by_contra hge; push Not at hge
  have hle : Nat.clog 2 b ≤ Nat.clog 2 b - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hge
  omega

/-- For `B ≥ 2^256`, `(Nat.clog 2 B)^24 ≤ B`. -/
private theorem clog_pow_24_le {B : ℕ} (hB : 2 ^ 256 ≤ B) : (Nat.clog 2 B) ^ 24 ≤ B := by
  let k := Nat.clog 2 B
  have hk256 : 256 ≤ k := le_clog_of_pow_le hB
  have h2_le_B : 2 ≤ B := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 256)) hB
  have hk_pow : 2 ^ (k - 1) < B := pow_pred_clog_lt h2_le_B
  have hm10 : 10 ≤ k / 25 := by omega
  have hk_le : k ≤ 2 ^ (k / 25) := by
    calc k ≤ 25 * (k / 25 + 1) := by omega
      _ ≤ 2 ^ (k / 25) := twentyfive_mul_le_pow_two (k / 25) hm10
  calc k ^ 24 ≤ (2 ^ (k / 25)) ^ 24 := Nat.pow_le_pow_left hk_le 24
    _ = 2 ^ (k / 25 * 24) := (pow_mul 2 (k / 25) 24).symm
    _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ B := le_of_lt hk_pow

private theorem clog_le_self (B : ℕ) : Nat.clog 2 B ≤ B := by
  have h1 : B ≤ 2 ^ B := (Nat.lt_two_pow_self (n := B)).le
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr h1

private lemma atomDict_cast_len {d₀ a b K : ℕ} (h : a = b) (d : AtomDict d₀ a K) :
    (h ▸ d).dictProg.length = d.dictProg.length := by
  subst h; rfl

set_option maxHeartbeats 800000 in
/-- Asymptotic lower bound of Theorem 10 (equation `<entropy>`):
    For any `ε > 0`, for all sufficiently large `s`, there exists a family `F` of
    monotone all-gates sets of size `s` on `d = d₀ + 2 ≤ (1 + ε) log₂(log₂ s)` inputs
    with `log |F| ≥ s log s + s log 2 - ε s`. -/
theorem theorem10_lower_entropy {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℕ, ∀ s : ℕ, S₀ ≤ s →
      ∃ (d₀ : ℕ) (F : Finset (Finset (Table (Fin (d₀ + 1))))),
        (∀ T ∈ F, AllGatesSet T s ∧ ∀ f ∈ T, MonotoneTable f) ∧
        ((d₀ + 2 : ℕ) : ℝ) ≤ (1 + ε) * (Real.log (Real.log (s : ℝ) / Real.log 2) / Real.log 2) ∧
        (s : ℝ) * Real.log (s : ℝ) + (s : ℝ) * Real.log 2 - ε * (s : ℝ) ≤ Real.log (F.card : ℝ) := by
  -- Choose `H₀` large enough so that all `o(1)` error terms are `< ε / 20`,
  -- then set `B₀ = max (2^256) (2^(8 * (H₀ + 2)))` and `S₀ = 2^(2^B₀)`.
  obtain ⟨N_eps, hN_eps⟩ := exists_nat_gt (1000000 / ε)
  let H₀ := max 100 N_eps
  -- Also ensure `H₀` is large enough that `log H₀ / H₀` and `1 / clog 2 H₀` are tiny:
  -- since `Real.log H ≤ H / (H₀)` is not true, use `Nat.clog 2 H ≥ 2^(...)` -> just pick `H_min = max H₀ (2^(max 20 N_eps))`!
  let H_min := max H₀ (2 ^ (max 20 N_eps))
  have hHm100 : 100 ≤ H_min := le_trans (le_max_left 100 N_eps) (le_max_left _ _)
  let B₀ := max (2 ^ 256) (2 ^ (8 * (H_min + 2)))
  refine ⟨2 ^ (2 ^ B₀), fun s hs => ?_⟩
  let L := Nat.clog 2 s
  let B := Nat.clog 2 L
  have hL_ge : 2 ^ B₀ ≤ L := le_clog_of_pow_le hs
  have hB_ge : B₀ ≤ B := le_clog_of_pow_le hL_ge
  have hB256 : 2 ^ 256 ≤ B := le_trans (le_max_left _ _) hB_ge
  have hB_8192 : 8192 ≤ B := le_trans (show 8192 ≤ 2 ^ 256 from Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 13 ≤ 256)) hB256
  have hB_Hmin : 2 ^ (8 * (H_min + 2)) ≤ B := le_trans (le_max_right _ _) hB_ge
  have hB_pos : 1 ≤ B := by omega
  have hclogB_pow24 : (Nat.clog 2 B) ^ 24 ≤ B := clog_pow_24_le hB256
  clear hB256
  have hs_pos : 1 ≤ s := by
    have : 1 ≤ 2 ^ (2 ^ B₀) := Nat.one_le_pow _ _ (by decide)
    omega
  -- Basic bounds on `L` and `s`
  have hL_le_2B : L ≤ 2 ^ B := Nat.le_pow_clog (by decide) L
  have hL_gt_2Bm1 : 2 ^ (B - 1) < L := pow_pred_clog_lt (by
    have h1 : 1 ≤ B₀ := by
      have : 1 ≤ 2 ^ 256 := Nat.one_le_pow 256 2 (by decide)
      exact le_trans this (le_max_left _ _)
    have : 2 ≤ 2 ^ B₀ := Nat.pow_le_pow_right (by decide : 0 < 2) h1
    omega)
  have hs_le_2L : s ≤ 2 ^ L := Nat.le_pow_clog (by decide) s
  have hs_gt_2Lm1 : 2 ^ (L - 1) < s := pow_pred_clog_lt (by
    have h1 : 1 ≤ 2 ^ B₀ := Nat.one_le_pow _ _ (by decide)
    have : 2 ≤ 2 ^ (2 ^ B₀) := Nat.pow_le_pow_right (by decide : 0 < 2) h1
    omega)
  clear hB_ge hL_ge hs B₀
  have hlog2s_ge : 2 ^ (B - 2) ≤ Nat.log 2 s := by
    have h1 : L - 1 ≤ Nat.log 2 s := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (le_of_lt hs_gt_2Lm1)
    have h2 : 2 ^ (B - 2) ≤ 2 ^ (B - 1) - 1 := by
      have : B - 1 = (B - 2) + 1 := by omega
      rw [this, pow_succ]
      have : 1 ≤ 2 ^ (B - 2) := Nat.one_le_pow _ _ (by decide)
      omega
    omega
  -- Define `H, r, h, K, D_cap`
  let H := Nat.log 2 B / 8
  have hH_ge : H_min + 2 ≤ H := by
    have h1 : 8 * (H_min + 2) ≤ Nat.log 2 B :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hB_Hmin
    omega
  have hH100 : 100 ≤ H := by omega
  have hH_clog_ge : max 20 N_eps ≤ Nat.clog 2 H := by
    have : 2 ^ (max 20 N_eps) ≤ H := by omega
    exact le_clog_of_pow_le this
  have hH_clog_pos : 20 ≤ Nat.clog 2 H := le_trans (le_max_left _ _) hH_clog_ge
  have h2H8_le_B : (2 ^ H) ^ 8 ≤ B := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : H * 8 ≤ Nat.log 2 B)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hH_le_B : H ≤ B := by
    have : H ≤ 2 ^ H := (Nat.lt_two_pow_self).le
    have : 2 ^ H ≤ (2 ^ H) ^ 8 := Nat.le_self_pow (by decide) _
    omega
  have hclogH_le_H : Nat.clog 2 H ≤ H := clog_le_self H
  let r := Nat.log 64 (B ^ 2 / (2 * Nat.clog 2 H))
  have hB2_div_pos : 64 ^ 2 ≤ B ^ 2 / (2 * Nat.clog 2 H) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : 2 * Nat.clog 2 H ≤ 2 * B := by omega
    have h2 : 64 ^ 2 * (2 * B) ≤ B * B := by nlinarith only [hB_8192]
    nlinarith only [h1, h2]
  have hr_ge2 : 2 ≤ r :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 64) (by omega)).mpr hB2_div_pos
  have h64r_le : 64 ^ r ≤ B ^ 2 / (2 * Nat.clog 2 H) :=
    Nat.pow_log_le_self 64 (by omega)
  have h64r_gt : B ^ 2 / (2 * Nat.clog 2 H) < 64 ^ (r + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  have h2r3_le_B : (2 ^ r) ^ 3 ≤ B := by
    have h1 : ((2 ^ r) ^ 3) ^ 2 ≤ B ^ 2 := by
      calc ((2 ^ r) ^ 3) ^ 2 = (2 ^ 6) ^ r := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
        _ = 64 ^ r := by norm_num
        _ ≤ B ^ 2 / (2 * Nat.clog 2 H) := h64r_le
        _ ≤ B ^ 2 := Nat.div_le_self _ _
    exact (pow_le_pow_iff_le_nat (by decide : 1 ≤ 2)).mp h1
  let h := r + H
  have hh_ge : 1 ≤ h := by omega
  let K := 2 ^ h
  have hK24_le : K ^ 24 ≤ B ^ 11 := by
    have hK_eq : K = 2 ^ r * 2 ^ H := pow_add 2 r H
    calc K ^ 24 = ((2 ^ r) ^ 3) ^ 8 * ((2 ^ H) ^ 8) ^ 3 := by
          rw [hK_eq, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      _ ≤ B ^ 8 * B ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left h2r3_le_B 8) (Nat.pow_le_pow_left h2H8_le_B 3)
      _ = B ^ 11 := by rw [← pow_add]
  have hK_le_B : K ≤ B := by
    have : K ^ 24 ≤ B ^ 24 := hK24_le.trans (Nat.pow_le_pow_right hB_pos (by decide))
    exact (pow_le_pow_iff_le_nat (by decide : 1 ≤ 24)).mp this
  have hK_clogB_sq : (K * Nat.clog 2 B) ^ 2 ≤ B := by
    have h1 : ((K * Nat.clog 2 B) ^ 2) ^ 12 ≤ B ^ 12 := by
      calc ((K * Nat.clog 2 B) ^ 2) ^ 12 = K ^ 24 * (Nat.clog 2 B) ^ 24 := by
            rw [← pow_mul, mul_pow]
        _ ≤ B ^ 11 * B := Nat.mul_le_mul hK24_le hclogB_pow24
        _ = B ^ 12 := by ring
    exact (pow_le_pow_iff_le_nat (by decide : 1 ≤ 12)).mp h1
  have hh_le_B : h ≤ B := by
    have : h ≤ 2 ^ h := (Nat.lt_two_pow_self).le
    omega
  -- Schedule exponents `c_val i = ceil(B^2 / 64^i)` for `0 ≤ i ≤ r`
  let c_val (i : ℕ) : ℕ := (B ^ 2 + 64 ^ i - 1) / 64 ^ i
  have hc_val0 : c_val 0 = B ^ 2 := by simp [c_val]
  have hc_val_le_B2 : ∀ i, c_val i ≤ B ^ 2 := by
    intro i
    have h64 : 1 ≤ 64 ^ i := Nat.one_le_pow i 64 (by decide)
    rw [Nat.div_le_iff_le_mul_add_pred h64]
    have hmul : B ^ 2 ≤ 64 ^ i * B ^ 2 := Nat.le_mul_of_pos_left _ h64
    omega
  have hc_val_r_ge : 2 * Nat.clog 2 H ≤ c_val r := by
    have h64 : 1 ≤ 64 ^ r := Nat.one_le_pow r 64 (by decide)
    have hmul : 2 * Nat.clog 2 H * 64 ^ r ≤ B ^ 2 := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * Nat.clog 2 H)).mp h64r_le
      linarith only [this]
    rw [Nat.le_div_iff_mul_le h64]
    omega
  have hc_val_r_le : c_val r ≤ 128 * Nat.clog 2 H := by
    have h64 : 1 ≤ 64 ^ r := Nat.one_le_pow r 64 (by decide)
    have hlt : B ^ 2 < 2 * Nat.clog 2 H * 64 ^ (r + 1) := by
      have h1 : B ^ 2 / (2 * Nat.clog 2 H) + 1 ≤ 64 ^ (r + 1) := h64r_gt
      have h2 := Nat.div_add_mod (B ^ 2) (2 * Nat.clog 2 H)
      have h3 := Nat.mod_lt (B ^ 2) (by omega : 0 < 2 * Nat.clog 2 H)
      nlinarith only [h1, h2, h3]
    rw [pow_succ 64 r] at hlt
    have hlt' : B ^ 2 < 128 * Nat.clog 2 H * 64 ^ r := by linarith only [hlt]
    have hle : B ^ 2 + 64 ^ r - 1 < 64 ^ r * (128 * Nat.clog 2 H + 1) := by
      rw [mul_comm, add_mul, one_mul]; omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hle)
  have hc_val_step : ∀ i, c_val (i + 1) ≤ c_val i ∧ c_val i ≤ 64 * c_val (i + 1) := by
    intro i
    have h64i : 1 ≤ 64 ^ i := Nat.one_le_pow i 64 (by decide)
    have h64s : 64 ^ (i + 1) = 64 ^ i * 64 := pow_succ 64 i
    have h64s_pos : 1 ≤ 64 ^ (i + 1) := Nat.one_le_pow (i + 1) 64 (by decide)
    constructor
    · -- `c_val (i + 1) ≤ c_val i`
      have h1 : B ^ 2 ≤ 64 ^ i * c_val i := by
        have hdm := Nat.div_add_mod (B ^ 2 + 64 ^ i - 1) (64 ^ i)
        have hml := Nat.mod_lt (B ^ 2 + 64 ^ i - 1) h64i
        dsimp only [c_val]; omega
      have h2 : B ^ 2 + 64 ^ (i + 1) - 1 < 64 ^ (i + 1) * (c_val i + 1) := by
        rw [mul_add, mul_one, h64s]
        have h1' : 64 ^ i * c_val i ≤ 64 ^ i * 64 * c_val i :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by decide))
        omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h2)
    · -- `c_val i ≤ 64 * c_val (i + 1)`
      have h1 : B ^ 2 ≤ 64 ^ (i + 1) * c_val (i + 1) := by
        have hdm := Nat.div_add_mod (B ^ 2 + 64 ^ (i + 1) - 1) (64 ^ (i + 1))
        have hml := Nat.mod_lt (B ^ 2 + 64 ^ (i + 1) - 1) h64s_pos
        dsimp only [c_val]; omega
      have h2 : B ^ 2 + 64 ^ i - 1 < 64 ^ i * (64 * c_val (i + 1) + 1) := by
        rw [h64s] at h1
        have h1' : 64 ^ i * 64 * c_val (i + 1) = 64 ^ i * (64 * c_val (i + 1)) := by ring
        rw [mul_add, mul_one]; omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h2)
  have hc_val_geom : ∀ j ≤ r, 64 ^ j * (2 * Nat.clog 2 H) ≤ c_val (r - j) := by
    intro j hj
    have h64 : 1 ≤ 64 ^ (r - j) := Nat.one_le_pow _ 64 (by decide)
    have hmul : 64 ^ j * (2 * Nat.clog 2 H) * 64 ^ (r - j) ≤ B ^ 2 := by
      have h1 : 64 ^ j * 64 ^ (r - j) = 64 ^ r := by rw [← pow_add, Nat.add_sub_of_le hj]
      have h2 : 2 * Nat.clog 2 H * 64 ^ r ≤ B ^ 2 := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * Nat.clog 2 H)).mp h64r_le
        linarith only [this]
      calc 64 ^ j * (2 * Nat.clog 2 H) * 64 ^ (r - j)
          = 2 * Nat.clog 2 H * (64 ^ j * 64 ^ (r - j)) := by ring
        _ = 2 * Nat.clog 2 H * 64 ^ r := by rw [h1]
        _ ≤ B ^ 2 := h2
    rw [Nat.le_div_iff_mul_le h64]
    omega
  -- Fanout cap `D_cap = 2 ^ (Nat.log 2 s / (10 * h))`
  let dExp := Nat.log 2 s / (10 * h)
  let D_cap := 2 ^ dExp
  have hdExp_ge : 2 * B ^ 2 ≤ dExp := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 10 * h)]
    have h1 : 2 * B ^ 2 * (10 * h) ≤ 20 * B ^ 3 := by nlinarith only [hh_le_B]
    have h2 : 20 * B ^ 3 ≤ (B - 2) ^ 4 := by
      have hB_le : B ≤ 2 * (B - 2) := by omega
      have hcube : B ^ 3 ≤ (2 * (B - 2)) ^ 3 := Nat.pow_le_pow_left hB_le 3
      have h20 : 20 * B ^ 3 ≤ 160 * (B - 2) ^ 3 := by
        calc 20 * B ^ 3 ≤ 20 * (2 * (B - 2)) ^ 3 := Nat.mul_le_mul_left 20 hcube
          _ = 160 * (B - 2) ^ 3 := by ring
      have h160 : 160 ≤ B - 2 := by omega
      calc 20 * B ^ 3 ≤ 160 * (B - 2) ^ 3 := h20
        _ ≤ (B - 2) * (B - 2) ^ 3 := Nat.mul_le_mul_right _ h160
        _ = (B - 2) ^ 4 := by ring
    have h3 : (B - 2) ^ 4 ≤ 2 ^ (B - 2) := pow_two_ge_pow_four (B - 2) (by omega)
    omega
  have hD_ge2 : 2 ≤ D_cap := by
    have h1 : 1 ≤ dExp := by
      have : 1 ≤ B ^ 2 := by nlinarith only [hB_pos]
      omega
    have : 2 ^ 1 ≤ 2 ^ dExp := Nat.pow_le_pow_right (by decide) h1
    simpa [D_cap] using this
  have hD_ge_2B2 : 2 ^ (2 * B ^ 2) ≤ D_cap := Nat.pow_le_pow_right (by decide) hdExp_ge
  -- Atom count `n₀ = s / 2^(B^2)`
  let n₀ := s / 2 ^ (B ^ 2)
  have h2B2_le_s : 2 ^ (2 * B ^ 2) ≤ s := by
    have h1 : 2 ^ (2 * B ^ 2) ≤ 2 ^ (Nat.log 2 s) := Nat.pow_le_pow_right (by decide) (by
      have : 2 * B ^ 2 ≤ dExp := hdExp_ge
      have : dExp ≤ Nat.log 2 s := Nat.div_le_self _ _
      omega)
    exact h1.trans (Nat.pow_log_le_self 2 (by omega))
  have hn₀_ge : 2 ^ (Nat.log 2 s - B ^ 2) ≤ n₀ := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    rw [← pow_add, Nat.sub_add_cancel (by
      have : 2 * B ^ 2 ≤ dExp := hdExp_ge
      have : dExp ≤ Nat.log 2 s := Nat.div_le_self _ _
      omega)]
    exact Nat.pow_log_le_self 2 (by omega)
  have hn₀_ge2 : 2 ≤ n₀ := by
    have h1 : 1 ≤ Nat.log 2 s - B ^ 2 := by
      have : 2 * B ^ 2 ≤ dExp := hdExp_ge
      have : dExp ≤ Nat.log 2 s := Nat.div_le_self _ _
      have : 1 ≤ B ^ 2 := by nlinarith only [hB_pos]
      omega
    exact (Nat.pow_le_pow_right (by decide) h1).trans hn₀_ge
  -- Construct the `2K`-universal test family and `AtomDict`
  obtain ⟨q, q', R, test, hq_le, hq'_le, hq2, hq'2, hR_pos, hR_le, huniv⟩ :=
    exists_universal_tests (v := n₀) (m := 2 * K)
  let logR := Nat.clog 2 R
  let d₀ := logR + Nat.clog 2 (logR + 2) + 2
  have hd₀_ge2 : 2 ≤ d₀ := by omega
  have hR_le_choose : R ≤ Nat.choose d₀ (d₀ / 2) := by
    have h1 : R ≤ 2 ^ logR := Nat.le_pow_clog (by decide) R
    have h2 : d₀ + 1 ≤ 2 ^ (Nat.clog 2 (logR + 2) + 2) := by
      have hc : logR + 2 ≤ 2 ^ Nat.clog 2 (logR + 2) := Nat.le_pow_clog (by decide) (logR + 2)
      have hc2 : Nat.clog 2 (logR + 2) ≤ logR + 2 := clog_le_self (logR + 2)
      rw [pow_add]
      dsimp only [d₀]
      omega
    have h3 : (d₀ + 1) * R ≤ 2 ^ d₀ := by
      have : d₀ = logR + (Nat.clog 2 (logR + 2) + 2) := by omega
      rw [this, pow_add, mul_comm]
      exact Nat.mul_le_mul h1 h2
    exact Nat.le_of_mul_le_mul_left (h3.trans (middle_choose_ge d₀)) (by omega)
  obtain ⟨dict, hdict_len⟩ := exists_atom_dict hd₀_ge2 (by
    have : 1 ≤ K := Nat.one_le_pow h 2 (by decide); omega) hR_le_choose test huniv
  -- Upper bound on `logR`, `d₀`, and `A = dict.dictProg.length`
  have hclog_n₀ : Nat.clog 2 n₀ ≤ 2 ^ B := by
    have : n₀ ≤ s := Nat.div_le_self _ _
    exact (Nat.clog_mono_right 2 this).trans hL_le_2B
  have hch_2K : Nat.choose (2 * K) 2 ≤ 2 * K ^ 2 := by
    have h1 : 2 * Nat.choose (2 * K) 2 = 2 * K * (2 * K - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have h2 : 2 * K * (2 * K - 1) ≤ 2 * K * (2 * K) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith only [h1, h2]
  have hK1 : 1 ≤ K := Nat.one_le_pow h 2 (by decide)
  have hq_le_22B : q ≤ 2 ^ (2 * B) := by
    have hK2 : 4 * K ^ 2 ≤ 2 ^ B := by
      have hB4 := pow_two_ge_pow_four B (by omega)
      have hK_sq : K ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hK_le_B 2
      have h4B2 : 4 * B ^ 2 ≤ B ^ 4 := by
        calc 4 * B ^ 2 ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul_right _ (by nlinarith only [hB_8192])
          _ = B ^ 4 := by ring
      omega
    have hM : max 1 (Nat.choose (2 * K) 2 * Nat.clog 2 n₀) ≤ 2 * K ^ 2 * 2 ^ B := by
      apply max_le
      · have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
        nlinarith only [hK1, h2B1]
      · exact Nat.mul_le_mul hch_2K hclog_n₀
    calc q ≤ 2 * max 1 (Nat.choose (2 * K) 2 * Nat.clog 2 n₀) := hq_le
      _ ≤ 2 * (2 * K ^ 2 * 2 ^ B) := Nat.mul_le_mul_left 2 hM
      _ = (4 * K ^ 2) * 2 ^ B := by ring
      _ ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul_right _ hK2
      _ = 2 ^ (2 * B) := by rw [← pow_add, two_mul]
  have hq'_le_pow : q' ≤ 2 ^ (4 * Nat.clog 2 B) := by
    have hclog_q : Nat.clog 2 q ≤ 2 * B := (Nat.clog_le_iff_le_pow (by decide)).mpr hq_le_22B
    have hM : max 1 (Nat.choose (2 * K) 2 * Nat.clog 2 q) ≤ 2 * K ^ 2 * (2 * B) := by
      apply max_le
      · nlinarith only [hK1, hB_pos]
      · exact Nat.mul_le_mul hch_2K hclog_q
    have hB_le : B ≤ 2 ^ Nat.clog 2 B := Nat.le_pow_clog (by decide) B
    have h8_le : 8 ≤ 2 ^ Nat.clog 2 B := le_trans (by omega : 8 ≤ B) hB_le
    calc q' ≤ 2 * max 1 (Nat.choose (2 * K) 2 * Nat.clog 2 q) := hq'_le
      _ ≤ 2 * (2 * K ^ 2 * (2 * B)) := Nat.mul_le_mul_left 2 hM
      _ = 8 * K ^ 2 * B := by ring
      _ ≤ 8 * B ^ 2 * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hK_le_B 2))
      _ ≤ (2 ^ Nat.clog 2 B) * (2 ^ Nat.clog 2 B) ^ 2 * (2 ^ Nat.clog 2 B) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul h8_le (Nat.pow_le_pow_left hB_le 2)) hB_le
      _ = 2 ^ (4 * Nat.clog 2 B) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hlogR_le : logR ≤ B + (10 * K + 10) * Nat.clog 2 B := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hq_tight : 2 * q ≤ 2 ^ (B + 3 * Nat.clog 2 B) := by
      have hM : max 1 (Nat.choose (2 * K) 2 * Nat.clog 2 n₀) ≤ 2 * K ^ 2 * 2 ^ B := by
        apply max_le
        · have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
          nlinarith only [hK1, h2B1]
        · exact Nat.mul_le_mul hch_2K hclog_n₀
      have hB_le : B ≤ 2 ^ Nat.clog 2 B := Nat.le_pow_clog (by decide) B
      have h8_le : 8 ≤ 2 ^ Nat.clog 2 B := le_trans (by omega : 8 ≤ B) hB_le
      calc 2 * q ≤ 2 * (2 * max 1 (Nat.choose (2 * K) 2 * Nat.clog 2 n₀)) := Nat.mul_le_mul_left 2 hq_le
        _ ≤ 2 * (2 * (2 * K ^ 2 * 2 ^ B)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hM)
        _ = 8 * K ^ 2 * 2 ^ B := by ring
        _ ≤ 8 * B ^ 2 * 2 ^ B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hK_le_B 2))
        _ ≤ (2 ^ Nat.clog 2 B) * (2 ^ Nat.clog 2 B) ^ 2 * 2 ^ B := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h8_le (Nat.pow_le_pow_left hB_le 2))
        _ = 2 ^ (B + 3 * Nat.clog 2 B) := by
            rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    have hq'_pow : q' ^ (2 * K + 1) ≤ 2 ^ (4 * Nat.clog 2 B * (2 * K + 1)) := by
      calc q' ^ (2 * K + 1) ≤ (2 ^ (4 * Nat.clog 2 B)) ^ (2 * K + 1) := Nat.pow_le_pow_left hq'_le_pow _
        _ = 2 ^ (4 * Nat.clog 2 B * (2 * K + 1)) := (pow_mul ..).symm
    have hexp_le : B + 3 * Nat.clog 2 B + 4 * Nat.clog 2 B * (2 * K + 1) ≤ B + (10 * K + 10) * Nat.clog 2 B := by
      have h1 : 3 * Nat.clog 2 B + 4 * Nat.clog 2 B * (2 * K + 1) = (8 * K + 7) * Nat.clog 2 B := by ring
      have h2 : (8 * K + 7) * Nat.clog 2 B ≤ (10 * K + 10) * Nat.clog 2 B :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    calc R ≤ 2 * q * q' ^ (2 * K + 1) := hR_le
      _ ≤ 2 ^ (B + 3 * Nat.clog 2 B) * 2 ^ (4 * Nat.clog 2 B * (2 * K + 1)) :=
          Nat.mul_le_mul hq_tight hq'_pow
      _ = 2 ^ (B + 3 * Nat.clog 2 B + 4 * Nat.clog 2 B * (2 * K + 1)) := (pow_add ..).symm
      _ ≤ 2 ^ (B + (10 * K + 10) * Nat.clog 2 B) := Nat.pow_le_pow_right (by decide) hexp_le
  -- Since `(K * clog B)^2 ≤ B` and `B ≥ 2^(8 * H_min)`, `(10 * K + 10) * clog B` is tiny compared to `B`!
  have hKclog_tiny : (10 * K + 10) * Nat.clog 2 B * (2 * H_min) ≤ B := by
    have h1 : (10 * K + 10) * Nat.clog 2 B ≤ 20 * (K * Nat.clog 2 B) := by
      nlinarith only [hK1]
    have h2 : (40 * H_min) ^ 2 ≤ B := by
      have h3 : (40 * H_min) ^ 2 ≤ 2 ^ (8 * (H_min + 2)) := by
        have h4 : 40 * H_min ≤ 2 ^ (4 * (H_min + 2)) := by
          have hge16 : 4 * (H_min + 2) ≥ 16 := by omega
          have h5 := pow_two_ge_pow_four (4 * (H_min + 2)) hge16
          have h40 : 40 * H_min ≤ (4 * (H_min + 2)) ^ 2 := by nlinarith only [hHm100]
          have hsq4 : (4 * (H_min + 2)) ^ 2 ≤ (4 * (H_min + 2)) ^ 4 :=
            Nat.pow_le_pow_right (by omega) (by decide)
          exact (h40.trans hsq4).trans h5
        calc (40 * H_min) ^ 2 ≤ (2 ^ (4 * (H_min + 2))) ^ 2 := Nat.pow_le_pow_left h4 2
          _ = 2 ^ (8 * (H_min + 2)) := by rw [← pow_mul]; congr 1; ring
      exact h3.trans hB_Hmin
    have h3 : (20 * (K * Nat.clog 2 B) * (2 * H_min)) ^ 2 ≤ B ^ 2 := by
      calc (20 * (K * Nat.clog 2 B) * (2 * H_min)) ^ 2
          = (K * Nat.clog 2 B) ^ 2 * (40 * H_min) ^ 2 := by ring
        _ ≤ B * B := Nat.mul_le_mul hK_clogB_sq h2
        _ = B ^ 2 := by ring
    have h4 : 20 * (K * Nat.clog 2 B) * (2 * H_min) ≤ B :=
      (pow_le_pow_iff_le_nat (by decide : 1 ≤ 2)).mp h3
    exact (Nat.mul_le_mul_right (2 * H_min) h1).trans h4
  have hd₀_le_2B : d₀ + 2 ≤ 2 * B := by
    have h1 : logR ≤ B + B / 2 := by
      have : (10 * K + 10) * Nat.clog 2 B * 2 ≤ B :=
        (Nat.mul_le_mul_left _ (by omega : 2 ≤ 2 * H_min)).trans hKclog_tiny
      omega
    have h2 : Nat.clog 2 (logR + 2) ≤ Nat.clog 2 (2 * B) :=
      Nat.clog_mono_right 2 (by omega)
    have h3 : Nat.clog 2 (2 * B) ≤ Nat.clog 2 B + 1 := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_succ, mul_comm (2 ^ _)]
      exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1 < 2) B)
    have h4 : Nat.clog 2 B ≤ B / 8 := by
      have : 8 * Nat.clog 2 B ≤ (10 * K + 10) * Nat.clog 2 B * (2 * H_min) := by
        have ha : 8 ≤ (10 * K + 10) * (2 * H_min) := by nlinarith only [hK1, hHm100]
        calc 8 * Nat.clog 2 B ≤ (10 * K + 10) * (2 * H_min) * Nat.clog 2 B := Nat.mul_le_mul_right _ ha
          _ = (10 * K + 10) * Nat.clog 2 B * (2 * H_min) := by ring
      omega
    omega
  -- Input count bound: `d₀ + 2 ≤ (1 + ε) * log₂(log₂ s)`!
  have hd_bound : ((d₀ + 2 : ℕ) : ℝ) ≤ (1 + ε) * (Real.log (Real.log (s : ℝ) / Real.log 2) / Real.log 2) := by
    have hB_le_loglog : (B : ℝ) - 2 ≤ Real.log (Real.log (s : ℝ) / Real.log 2) / Real.log 2 := by
      -- Since `2^(L - 1) < s` and `2^(B - 1) < L`, we have `L - 1 < log₂ s`, so `2^(B - 2) ≤ L - 1 < log₂ s`,
      -- hence `B - 2 ≤ log₂(log₂ s)`!
      have hlog2_pos := log_two_pos
      have hs_real : ((2 : ℝ) ^ (L - 1)) < (s : ℝ) := by exact_mod_cast hs_gt_2Lm1
      have hlogs_gt : ((L - 1 : ℕ) : ℝ) < Real.log (s : ℝ) / Real.log 2 := by
        rw [lt_div_iff₀ hlog2_pos]
        have h1 := Real.log_lt_log (by positivity) hs_real
        rwa [Real.log_pow] at h1
      have h2Bm2 : (2 : ℝ) ^ (B - 2) ≤ ((L - 1 : ℕ) : ℝ) := by
        have h1 : 2 ^ (B - 2) ≤ L - 1 := by
          have : B - 1 = (B - 2) + 1 := by omega
          rw [this, pow_succ] at hL_gt_2Bm1
          have : 1 ≤ 2 ^ (B - 2) := Nat.one_le_pow _ _ (by decide)
          omega
        exact_mod_cast h1
      have hlt : (2 : ℝ) ^ (B - 2) < Real.log (s : ℝ) / Real.log 2 := lt_of_le_of_lt h2Bm2 hlogs_gt
      have hlog := Real.log_lt_log (by positivity) hlt
      rw [Real.log_pow] at hlog
      have hdiv : ((B - 2 : ℕ) : ℝ) < Real.log (Real.log (s : ℝ) / Real.log 2) / Real.log 2 :=
        (lt_div_iff₀ hlog2_pos).mpr hlog
      have hB2_cast : ((B - 2 : ℕ) : ℝ) = (B : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ B)]; simp
      linarith
    have hlogB_le_tiny : (Nat.clog 2 (logR + 2) + 4 : ℕ) * (2 * H_min) ≤ B := by
      have h1 : logR + 2 ≤ 2 * B := by omega
      have h2 : Nat.clog 2 (logR + 2) ≤ Nat.clog 2 B + 1 := by
        have := Nat.clog_mono_right 2 h1
        have h3 : Nat.clog 2 (2 * B) ≤ Nat.clog 2 B + 1 := by
          rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_succ, mul_comm (2 ^ _)]
          exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1 < 2) B)
        omega
      have hclB1 : 1 ≤ Nat.clog 2 B := le_clog_of_pow_le (by simpa using (by omega : 2 ≤ B))
      have hle : Nat.clog 2 (logR + 2) + 4 ≤ (10 * K + 10) * Nat.clog 2 B := by
        nlinarith only [h2, hK1, hclB1]
      exact (Nat.mul_le_mul_right (2 * H_min) hle).trans hKclog_tiny
    have hd_le_nat : (d₀ + 2) * H_min ≤ B * (H_min + 1) := by
      have h1 : d₀ + 2 = logR + Nat.clog 2 (logR + 2) + 4 := by omega
      nlinarith only [h1, hlogR_le, hKclog_tiny, hlogB_le_tiny]
    have hd_real : ((d₀ + 2 : ℕ) : ℝ) ≤ (B : ℝ) * (1 + 1 / (H_min : ℝ)) := by
      have hHm_pos : (0 : ℝ) < H_min := by exact_mod_cast (by omega : 0 < H_min)
      have h1 : ((d₀ + 2 : ℕ) : ℝ) * (H_min : ℝ) ≤ (B : ℝ) * ((H_min : ℝ) + 1) := by
        exact_mod_cast hd_le_nat
      have hEq : (B : ℝ) * (1 + 1 / (H_min : ℝ)) = (B : ℝ) * ((H_min : ℝ) + 1) / (H_min : ℝ) := by
        field_simp
      rw [hEq, le_div_iff₀ hHm_pos]
      exact h1
    have hHm_gt : 1000000 / ε < (H_min : ℝ) := by
      have h1 : (N_eps : ℝ) ≤ (H_min : ℝ) := by exact_mod_cast le_trans (le_max_right 100 N_eps) (le_max_left _ _)
      linarith only [hN_eps, h1]
    have hinv_Hm : 1 / (H_min : ℝ) < ε / 1000000 := by
      have hHm_pos : (0 : ℝ) < H_min := by exact_mod_cast (by omega : 0 < H_min)
      rw [div_lt_div_iff₀ hHm_pos (by norm_num)]
      have h1 := (div_lt_iff₀ hε).mp hHm_gt
      linarith only [h1]
    have hB_ge_real : (1000000 : ℝ) / ε < (B : ℝ) := by
      have h1 : (H_min : ℝ) ≤ (B : ℝ) := by
        have : H_min ≤ B := by omega
        exact_mod_cast this
      linarith only [hHm_gt, h1]
    have h2_le : (2 : ℝ) * (1 + ε) ≤ (ε / 2) * (B : ℝ) := by
      have h1' : 1000000 < (B : ℝ) * ε := (div_lt_iff₀ hε).mp hB_ge_real
      have hB_ge_100 : (100 : ℝ) ≤ B := by
        have : 100 ≤ B := by omega
        exact_mod_cast this
      have hε_cases : (2 : ℝ) ≤ (ε / 4) * (B : ℝ) := by linarith only [h1']
      have hεB : 2 * ε ≤ (ε / 4) * (B : ℝ) := by nlinarith only [hB_ge_100, hε]
      linarith only [hε_cases, hεB]
    calc ((d₀ + 2 : ℕ) : ℝ) ≤ (B : ℝ) * (1 + 1 / (H_min : ℝ)) := hd_real
      _ ≤ (B : ℝ) * (1 + ε / 2) := mul_le_mul_of_nonneg_left (by linarith only [hinv_Hm, hε]) (by positivity)
      _ ≤ (1 + ε) * ((B : ℝ) - 2) := by linarith only [h2_le]
      _ ≤ (1 + ε) * (Real.log (Real.log (s : ℝ) / Real.log 2) / Real.log 2) := by
          exact mul_le_mul_of_nonneg_left hB_le_loglog (by positivity)
  -- Dictionary size bound: `A ≤ s / 2^(2 * B)`
  let A := dict.dictProg.length
  have hA_le : A ≤ s / 2 ^ (2 * B) := by
    have hR_le2 : R ≤ 2 ^ (2 * B) := by
      have h1 : logR ≤ 2 * B := by omega
      exact (Nat.le_pow_clog (by decide) R).trans (Nat.pow_le_pow_right (by decide) h1)
    have hd_le2 : d₀ + 2 ≤ 2 ^ B := by
      have : 2 * B ≤ 2 ^ B := by
        have hB4 := pow_two_ge_pow_four B (by omega)
        have hB2 : 2 * B ≤ B ^ 2 := by nlinarith only [hB_8192]
        have h24 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      omega
    have hcoeff : 2 * R * (d₀ + 2) ≤ 2 ^ (3 * B + 1) := by
      calc 2 * R * (d₀ + 2) ≤ 2 * 2 ^ (2 * B) * 2 ^ B :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hR_le2) hd_le2
        _ = 2 ^ (2 * B + 1) * 2 ^ B := by rw [mul_comm 2, ← pow_succ]
        _ = 2 ^ (3 * B + 1) := by rw [← pow_add]; congr 1; omega
    have hB_exp : 5 * B + 1 ≤ B ^ 2 := by nlinarith only [hB_8192]
    have hmul : A * 2 ^ (2 * B) ≤ s := by
      calc A * 2 ^ (2 * B) ≤ (2 * n₀ * R * (d₀ + 2)) * 2 ^ (2 * B) := Nat.mul_le_mul_right _ hdict_len
        _ = n₀ * (2 * R * (d₀ + 2) * 2 ^ (2 * B)) := by ring
        _ ≤ n₀ * (2 ^ (3 * B + 1) * 2 ^ (2 * B)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcoeff)
        _ = n₀ * 2 ^ (5 * B + 1) := by rw [← pow_add]; congr 2; omega
        _ ≤ n₀ * 2 ^ (B ^ 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hB_exp)
        _ ≤ s := Nat.div_mul_le_self s _
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr hmul
  -- Define the layer schedule `n : Fin (h + 1) → ℕ`
  let nPrefix (i : ℕ) : ℕ := s / 2 ^ (c_val i)
  let S_r : ℕ := ∑ i ∈ range r, nPrefix (i + 1)
  have hr_le_3H : r ≤ 3 * H := by
    -- `2^(6*r) = 64^r ≤ B^2 < (2^(8*(H+1)))^2 = 2^(16*(H+1))`, so `6*r < 16*(H+1)`, and `H ≥ 100` gives `r ≤ 3*H`!
    have hB_lt : B < 2 ^ (8 * (H + 1)) := by
      have h1 : Nat.log 2 B < 8 * (H + 1) := by omega
      exact (Nat.lt_pow_succ_log_self (by decide) B).trans_le (Nat.pow_le_pow_right (by decide) h1)
    have h6r : 2 ^ (6 * r) < 2 ^ (16 * (H + 1)) := by
      calc 2 ^ (6 * r) = (2 ^ 6) ^ r := pow_mul 2 6 r
        _ = 64 ^ r := by norm_num
        _ ≤ B ^ 2 / (2 * Nat.clog 2 H) := h64r_le
        _ ≤ B ^ 2 := Nat.div_le_self _ _
        _ < (2 ^ (8 * (H + 1))) ^ 2 := Nat.pow_lt_pow_left hB_lt (by decide)
        _ = 2 ^ (16 * (H + 1)) := by rw [← pow_mul]; congr 1; ring
    have hlt : 6 * r < 16 * (H + 1) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h6r
    omega
  have hc_val_ge_r : ∀ i ≤ r, c_val r ≤ c_val i := by
    intro i hi
    suffices ∀ d, c_val (i + d) ≤ c_val i by
      simpa only [Nat.add_sub_of_le hi] using this (r - i)
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d' ihd => exact (hc_val_step _).1.trans ihd
  have hS_r_le : S_r ≤ 3 * s / H := by
    have hH2 : H ^ 2 ≤ 2 ^ (c_val r) := by
      have h1 : H ^ 2 ≤ 2 ^ (2 * Nat.clog 2 H) := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) H) 2
      exact h1.trans (Nat.pow_le_pow_right (by decide) hc_val_r_ge)
    have h1 : S_r ≤ r * (s / H ^ 2) := by
      calc S_r ≤ ∑ _i ∈ range r, (s / H ^ 2) := by
            refine sum_le_sum fun i hi => Nat.div_le_div_left ?_ (by positivity)
            exact hH2.trans (Nat.pow_le_pow_right (by decide) (hc_val_ge_r (i + 1) (by rw [mem_range] at hi; omega)))
        _ = r * (s / H ^ 2) := by simp [sum_const, smul_eq_mul]
    have h2 : r * (s / H ^ 2) * H ≤ 3 * s := by
      calc r * (s / H ^ 2) * H ≤ (3 * H) * (s / H ^ 2) * H := Nat.mul_le_mul_right H (Nat.mul_le_mul_right _ hr_le_3H)
        _ = 3 * ((s / H ^ 2) * H ^ 2) := by ring
        _ ≤ 3 * s := Nat.mul_le_mul_left 3 (Nat.div_mul_le_self s _)
    exact h1.trans ((Nat.le_div_iff_mul_le (by omega)).mpr h2)
  have hA_le_sH : A ≤ s / H := by
    refine hA_le.trans (Nat.div_le_div_left ?_ (by omega))
    have : H ≤ 2 ^ B := hH_le_B.trans (Nat.lt_two_pow_self).le
    exact this.trans (Nat.pow_le_pow_right (by decide) (by omega))
  let S_rem := s - A - S_r
  have hASr_le : A + S_r ≤ s / 20 := by
    have h4 : (A + S_r) * 20 ≤ s := by
      have hA1 : A * H ≤ s := (Nat.le_div_iff_mul_le (by omega)).mp hA_le_sH
      have hSr1 : S_r * H ≤ 3 * s := (Nat.le_div_iff_mul_le (by omega)).mp hS_r_le
      have hH80 : 80 ≤ H := by omega
      nlinarith only [hA1, hSr1, hH80]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr h4
  let M := S_rem / H
  let rem := S_rem % H
  let n : Fin (h + 1) → ℕ := fun i =>
    if i.val ≤ r then nPrefix i.val
    else M + if i.val - (r + 1) < rem then 1 else 0
  have hn0_eq : n 0 = n₀ := by simp [n, nPrefix, hc_val0, n₀]
  have hn_sum_eq : A + ∑ i : Fin h, n i.succ = s := by
    have hsplit : ∑ i : Fin h, n i.succ =
        (∑ j ∈ range r, nPrefix (j + 1)) + ∑ j ∈ range H, (M + if j < rem then 1 else 0) := by
      let g (j : ℕ) : ℕ := if hj : j < h then n ⟨j + 1, Nat.succ_lt_succ hj⟩ else 0
      have h1 : ∑ i : Fin h, n i.succ = ∑ j ∈ range h, g j := by
        calc ∑ i : Fin h, n i.succ
            = ∑ i : Fin h, g i.val := sum_congr rfl fun i _ => by simp only [g, dite_eq_left i.isLt]; rfl
          _ = ∑ j ∈ range h, g j := Fin.sum_univ_eq_sum_range g h
      rw [h1, show h = r + H from rfl, sum_range_add]
      congr 1
      · refine sum_congr rfl fun j hj => ?_
        have hj' : j < r := mem_range.mp hj
        simp only [g, dite_eq_left (by omega : j < h), n, ite_eq_left (by omega : j + 1 ≤ r)]
      · refine sum_congr rfl fun j hj => ?_
        have hj' : j < H := mem_range.mp hj
        simp only [g, dite_eq_left (by omega : r + j < h), n, ite_eq_right (by omega : ¬ (r + j + 1 ≤ r))]
        congr 1; simp [show r + j + 1 - (r + 1) = j by omega]
    have hrem_sum : ∑ j ∈ range H, (M + if j < rem then 1 else 0) = S_rem := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
      have hif : ∑ j ∈ range H, (if j < rem then 1 else 0) = rem := by
        rw [sum_boole]
        have hfilt : (range H).filter (fun j => j < rem) = range rem := by
          ext j; simp only [mem_filter, mem_range]
          have hrem_lt : rem < H := Nat.mod_lt S_rem (by omega)
          omega
        rw [hfilt, card_range, Nat.cast_id]
      rw [hif]
      exact Nat.div_add_mod S_rem H
    rw [hsplit, hrem_sum]
    change A + (S_r + (s - A - S_r)) = s
    omega
  -- Show `n₀ ≤ n i` for every `i : Fin (h + 1)`
  have hn_ge_n₀ : ∀ i : Fin (h + 1), n₀ ≤ n i := by
    intro i
    dsimp only [n]
    by_cases hir : i.val ≤ r
    · rw [ite_eq_left hir]
      exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (hc_val_le_B2 i.val)) (by positivity)
    · rw [ite_eq_right hir]
      have hM_ge : n₀ ≤ M := by
        have h1 : n₀ * H ≤ S_rem := by
          have h2 : 2 * H ≤ 2 ^ (B ^ 2) := by
            have h2H : 2 * H ≤ 2 * B := by omega
            have hB4 := pow_two_ge_pow_four B (by omega)
            have hB2 : 2 * B ≤ B ^ 2 := by nlinarith only [hB_8192]
            have h24 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
            have h2B : 2 ^ B ≤ 2 ^ (B ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith only [hB_8192])
            omega
          have h3 : n₀ * (2 * H) ≤ s := (Nat.mul_le_mul_left n₀ h2).trans (Nat.div_mul_le_self s _)
          have h3' : 2 * (n₀ * H) ≤ s := by linarith only [h3]
          have h4 : s / 2 ≤ S_rem := by omega
          omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
      omega
  -- Instantiate `exists_layered_family_finite`!
  let dict' : AtomDict d₀ (n 0) (2 * 2 ^ h) := hn0_eq.symm ▸ dict
  have hdict'_len : dict'.dictProg.length = A := atomDict_cast_len hn0_eq.symm dict
  obtain ⟨F, hF_all, hF_card⟩ := exists_layered_family_finite hh_ge hD_ge2 n dict'
  have hs_eq : dict'.dictProg.length + ∑ i : Fin h, n i.succ = s := by
    rw [hdict'_len, hn_sum_eq]
  rw [hs_eq] at hF_all
  refine ⟨d₀, F, hF_all, hd_bound, ?_⟩
  -- Now prove the logarithmic lower bound on `F.card`!
  let QPool (i : Fin h) : ℕ :=
    if i.val = 0 then n 0 else ∑ l ∈ range i.val, (if hl : l < h + 1 then n ⟨l, hl⟩ else 0)
  let B_step (i : Fin h) : ℕ :=
    2 * (n i.castSucc - 2 * s / D_cap) *
      (QPool i - 2 * s / D_cap - 4 * (2 ^ h) ^ 2 * D_cap ^ (2 * h))
  have hF_card' : (∏ i : Fin h, (B_step i) ^ (n i.succ)) ≤
      F.card * (2 ^ (n ⟨1, Nat.lt_succ_of_le hh_ge⟩) * ∏ i : Fin h, (n i.succ).factorial) := by
    simpa only [hs_eq, QPool, B_step] using hF_card
  -- Uniform error bounds: `2 * s / D_cap ≤ n₀ / (2 * H_min)` and `4 * K^2 * D_cap^(2 * h) ≤ n₀ / (2 * H_min)`
  have herr1 : 2 * s / D_cap ≤ n₀ / (2 * H_min) := by
    have hHm_le : 8 * H_min ≤ 2 ^ (B ^ 2) := by
      have h1 : 8 * H_min ≤ B :=
        (by omega : 8 * H_min ≤ 8 * (H_min + 2)).trans ((Nat.lt_two_pow_self).le.trans hB_Hmin)
      exact h1.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hB_8192])))
    have hmul : (2 * s / D_cap) * (2 * H_min) ≤ n₀ := by
      have h1 : (2 * s / D_cap) * D_cap ≤ 2 * s := Nat.div_mul_le_self _ _
      have h2 : (2 * s / D_cap) * (2 ^ (B ^ 2) * 2 ^ (B ^ 2)) ≤ 2 * s := by
        have : 2 ^ (B ^ 2) * 2 ^ (B ^ 2) = 2 ^ (2 * B ^ 2) := by rw [← pow_add, two_mul]
        rw [this]; exact (Nat.mul_le_mul_left _ hD_ge_2B2).trans h1
      have h3 : (2 * s / D_cap) * (2 * H_min) * 2 ^ (B ^ 2) ≤ s := by
        calc (2 * s / D_cap) * (2 * H_min) * 2 ^ (B ^ 2)
            ≤ (2 * s / D_cap) * (4 * H_min) * 2 ^ (B ^ 2) := by
              have : 2 * H_min ≤ 4 * H_min := by omega
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
          _ = ((2 * s / D_cap) * (8 * H_min) * 2 ^ (B ^ 2)) / 2 := by
              have hEq : (2 * s / D_cap) * (8 * H_min) * 2 ^ (B ^ 2) =
                  2 * ((2 * s / D_cap) * (4 * H_min) * 2 ^ (B ^ 2)) := by ring
              rw [hEq, Nat.mul_div_cancel_left _ (by decide)]
          _ ≤ ((2 * s / D_cap) * (2 ^ (B ^ 2) * 2 ^ (B ^ 2))) / 2 := by
              apply Nat.div_le_div_right
              calc (2 * s / D_cap) * (8 * H_min) * 2 ^ (B ^ 2)
                  ≤ (2 * s / D_cap) * 2 ^ (B ^ 2) * 2 ^ (B ^ 2) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hHm_le)
                _ = _ := by ring
          _ ≤ (2 * s) / 2 := Nat.div_le_div_right h2
          _ = s := by omega
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr h3
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have herr2 : 4 * K ^ 2 * D_cap ^ (2 * h) ≤ n₀ / (2 * H_min) := by
    have hD2h : D_cap ^ (2 * h) ≤ 2 ^ (Nat.log 2 s / 5) := by
      have hexp : dExp * (2 * h) ≤ Nat.log 2 s / 5 := by
        have h1 : dExp * (10 * h) ≤ Nat.log 2 s := Nat.div_mul_le_self _ _
        have h2 : dExp * (2 * h) * 5 = dExp * (10 * h) := by ring
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      calc D_cap ^ (2 * h) = 2 ^ (dExp * (2 * h)) := (pow_mul 2 dExp (2 * h)).symm
        _ ≤ 2 ^ (Nat.log 2 s / 5) := Nat.pow_le_pow_right (by decide) hexp
    have hK2Hm : 4 * K ^ 2 * (2 * H_min) ≤ 2 ^ (Nat.log 2 s / 5) := by
      have h1 : 4 * K ^ 2 * (2 * H_min) ≤ 8 * B ^ 3 := by
        have hK_sq : K ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hK_le_B 2
        calc 4 * K ^ 2 * (2 * H_min) = 8 * K ^ 2 * H_min := by ring
          _ ≤ 8 * B ^ 2 * B := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hK_sq) (by omega)
          _ = 8 * B ^ 3 := by ring
      have h2 : 8 * B ^ 3 ≤ (B - 2) ^ 4 := by
        have hB_le : B ≤ 2 * (B - 2) := by omega
        have h64 : 64 ≤ B - 2 := by omega
        calc 8 * B ^ 3 ≤ 8 * (2 * (B - 2)) ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hB_le 3)
          _ = 64 * (B - 2) ^ 3 := by ring
          _ ≤ (B - 2) * (B - 2) ^ 3 := Nat.mul_le_mul_right _ h64
          _ = (B - 2) ^ 4 := by ring
      have h3 : (B - 2) ^ 4 ≤ 2 ^ (B - 2) := pow_two_ge_pow_four (B - 2) (by omega)
      have h4 : B - 2 ≤ Nat.log 2 s / 5 := by
        have hB4 : 5 * (B - 2) ≤ 2 ^ (B - 2) := by
          have hBm2 : 16 ≤ B - 2 := by omega
          have h5le : 5 * (B - 2) ≤ (B - 2) ^ 2 := by nlinarith only [hBm2]
          have h24 : (B - 2) ^ 2 ≤ (B - 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
          omega
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      exact (h1.trans (h2.trans h3)).trans (Nat.pow_le_pow_right (by decide) h4)
    have hmul : 4 * K ^ 2 * D_cap ^ (2 * h) * (2 * H_min) ≤ n₀ := by
      have hexp_le : Nat.log 2 s / 5 + Nat.log 2 s / 5 ≤ Nat.log 2 s - B ^ 2 := by
        have h1 : 2 * B ^ 2 ≤ dExp := hdExp_ge
        have h2 : dExp * (10 * h) ≤ Nat.log 2 s := Nat.div_mul_le_self _ _
        have h10 : 10 ≤ 10 * h := by omega
        have h3 : 20 * B ^ 2 ≤ Nat.log 2 s := by nlinarith only [h1, h2, h10]
        omega
      calc 4 * K ^ 2 * D_cap ^ (2 * h) * (2 * H_min)
          = (4 * K ^ 2 * (2 * H_min)) * D_cap ^ (2 * h) := by ring
        _ ≤ 2 ^ (Nat.log 2 s / 5) * 2 ^ (Nat.log 2 s / 5) := Nat.mul_le_mul hK2Hm hD2h
        _ = 2 ^ (Nat.log 2 s / 5 + Nat.log 2 s / 5) := (pow_add ..).symm
        _ ≤ 2 ^ (Nat.log 2 s - B ^ 2) := Nat.pow_le_pow_right (by decide) hexp_le
        _ ≤ n₀ := hn₀_ge
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have hQPool_ge_n₀ : ∀ i : Fin h, n₀ ≤ QPool i := by
    intro i
    dsimp only [QPool]
    by_cases hi0 : i.val = 0
    · rw [ite_eq_left hi0, hn0_eq]
    · rw [ite_eq_right hi0]
      have h0mem : 0 ∈ range i.val := mem_range.mpr (Nat.pos_of_ne_zero hi0)
      have hle := single_le_sum (f := fun l => if hl : l < h + 1 then n ⟨l, hl⟩ else 0) (fun _ _ => Nat.zero_le _) h0mem
      simpa [dite_eq_left (Nat.succ_pos h), hn0_eq] using hle
  -- Lower bound on each `B_step i` as a real number
  have hBstep_ge : ∀ i : Fin h,
      2 * (1 - 1 / (H_min : ℝ)) ^ 2 * (n i.castSucc : ℝ) * (QPool i : ℝ) ≤ (B_step i : ℝ) := by
    intro i
    have hHm_pos : (0 : ℝ) < H_min := by exact_mod_cast (by omega : 0 < H_min)
    have h1 : (1 - 1 / (H_min : ℝ)) * (n i.castSucc : ℝ) ≤ ((n i.castSucc - 2 * s / D_cap : ℕ) : ℝ) := by
      have hle_n : 2 * s / D_cap ≤ n i.castSucc :=
        herr1.trans ((Nat.div_le_self n₀ _).trans (hn_ge_n₀ i.castSucc))
      rw [Nat.cast_sub hle_n]
      have hdiv : ((2 * s / D_cap : ℕ) : ℝ) ≤ (n i.castSucc : ℝ) / (H_min : ℝ) := by
        rw [le_div_iff₀ hHm_pos]
        have : (2 * s / D_cap) * H_min ≤ n i.castSucc := by
          have h1' := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * H_min)).mp herr1
          have hn_i := hn_ge_n₀ i.castSucc
          nlinarith only [h1', hn_i]
        exact_mod_cast this
      linarith only [hdiv, show (1 - 1 / (H_min : ℝ)) * (n i.castSucc : ℝ) = (n i.castSucc : ℝ) - (n i.castSucc : ℝ) / (H_min : ℝ) by ring]
    have h2 : (1 - 1 / (H_min : ℝ)) * (QPool i : ℝ) ≤
        ((QPool i - 2 * s / D_cap - 4 * (2 ^ h) ^ 2 * D_cap ^ (2 * h) : ℕ) : ℝ) := by
      have hsum_le : 2 * s / D_cap + 4 * K ^ 2 * D_cap ^ (2 * h) ≤ QPool i := by
        have h1' := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * H_min)).mp herr1
        have h2' := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * H_min)).mp herr2
        have hq := hQPool_ge_n₀ i
        have hHm1 : 1 ≤ H_min := by omega
        nlinarith only [h1', h2', hq, hHm1]
      have hsub_eq : QPool i - 2 * s / D_cap - 4 * (2 ^ h) ^ 2 * D_cap ^ (2 * h) =
          QPool i - (2 * s / D_cap + 4 * K ^ 2 * D_cap ^ (2 * h)) := by
        dsimp only [K]; omega
      rw [hsub_eq, Nat.cast_sub hsum_le]
      have hdiv : ((2 * s / D_cap + 4 * K ^ 2 * D_cap ^ (2 * h) : ℕ) : ℝ) ≤ (QPool i : ℝ) / (H_min : ℝ) := by
        rw [le_div_iff₀ hHm_pos]
        have h1' := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * H_min)).mp herr1
        have h2' := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * H_min)).mp herr2
        have hq := hQPool_ge_n₀ i
        have : (2 * s / D_cap + 4 * K ^ 2 * D_cap ^ (2 * h)) * H_min ≤ QPool i := by nlinarith only [h1', h2', hq]
        exact_mod_cast this
      linarith only [hdiv, show (1 - 1 / (H_min : ℝ)) * (QPool i : ℝ) = (QPool i : ℝ) - (QPool i : ℝ) / (H_min : ℝ) by ring]
    have hnn1 : 0 ≤ (1 - 1 / (H_min : ℝ)) * (n i.castSucc : ℝ) := by
      have : (1 : ℝ) ≤ H_min := by exact_mod_cast (by omega : 1 ≤ H_min)
      have : 1 / (H_min : ℝ) ≤ 1 := (div_le_one hHm_pos).mpr this
      exact mul_nonneg (by linarith only [this]) (by positivity)
    have hnn2 : 0 ≤ (1 - 1 / (H_min : ℝ)) * (QPool i : ℝ) := by
      have : (1 : ℝ) ≤ H_min := by exact_mod_cast (by omega : 1 ≤ H_min)
      have : 1 / (H_min : ℝ) ≤ 1 := (div_le_one hHm_pos).mpr this
      exact mul_nonneg (by linarith only [this]) (by positivity)
    have hmul := mul_le_mul h1 h2 hnn2 (by positivity)
    have hB_cast : (B_step i : ℝ) = 2 * ((n i.castSucc - 2 * s / D_cap : ℕ) : ℝ) *
        ((QPool i - 2 * s / D_cap - 4 * (2 ^ h) ^ 2 * D_cap ^ (2 * h) : ℕ) : ℝ) := by
      simp only [B_step, Nat.cast_mul, Nat.cast_ofNat]
    rw [hB_cast]
    linarith only [hmul]
  have hBstep_pos : ∀ i : Fin h, 0 < B_step i := by
    intro i
    have h1 := hBstep_ge i
    have hHm_pos : (2 : ℝ) ≤ H_min := by exact_mod_cast (by omega : 2 ≤ H_min)
    have hfac : (0 : ℝ) < 1 - 1 / (H_min : ℝ) := by
      have : 1 / (H_min : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hn_pos : (0 : ℝ) < n i.castSucc := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < n₀) (hn_ge_n₀ i.castSucc)
    have hq_pos : (0 : ℝ) < QPool i := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < n₀) (hQPool_ge_n₀ i)
    have hpos : (0 : ℝ) < B_step i := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast hpos
  have hF_pos : 0 < F.card := by
    have hprod_pos : 0 < ∏ i : Fin h, (B_step i) ^ (n i.succ) :=
      Finset.prod_pos fun i _ => pow_pos (hBstep_pos i) _
    by_contra h0; push Not at h0
    have hF0 : F.card = 0 := Nat.eq_zero_of_le_zero h0
    rw [hF0, zero_mul] at hF_card'
    omega
  -- Take `Real.log` of `hF_card'`!
  have hlog_main :
      ∑ i : Fin h, ((n i.succ : ℝ) *
        (Real.log 2 + 2 * Real.log (1 - 1 / (H_min : ℝ)) +
          Real.log (n i.castSucc : ℝ) + Real.log (QPool i : ℝ) - Real.log (n i.succ : ℝ) + 1) -
        Real.log (n i.succ : ℝ) - 1) -
      (n ⟨1, Nat.lt_succ_of_le hh_ge⟩ : ℝ) * Real.log 2 ≤ Real.log (F.card : ℝ) := by
    have hcard_real : (∏ i : Fin h, ((B_step i : ℝ) ^ (n i.succ))) ≤
        (F.card : ℝ) * ((2 : ℝ) ^ (n ⟨1, Nat.lt_succ_of_le hh_ge⟩) * ∏ i : Fin h, ((n i.succ).factorial : ℝ)) := by
      exact_mod_cast hF_card'
    have hprod_pos_r : (0 : ℝ) < ∏ i : Fin h, ((B_step i : ℝ) ^ (n i.succ)) :=
      Finset.prod_pos fun i _ => pow_pos (by exact_mod_cast hBstep_pos i) _
    have hfact_pos : (0 : ℝ) < ∏ i : Fin h, ((n i.succ).factorial : ℝ) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hlog_ineq := Real.log_le_log hprod_pos_r hcard_real
    rw [Real.log_prod (fun i _ => (pow_pos (by exact_mod_cast hBstep_pos i) _).ne'),
      Real.log_mul (Nat.cast_pos.mpr hF_pos).ne' (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) hfact_pos).ne',
      Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne' hfact_pos.ne',
      Real.log_pow,
      Real.log_prod (fun i _ => (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne')] at hlog_ineq
    have hterm_ge : ∀ i : Fin h,
        ((n i.succ : ℝ) *
          (Real.log 2 + 2 * Real.log (1 - 1 / (H_min : ℝ)) +
            Real.log (n i.castSucc : ℝ) + Real.log (QPool i : ℝ) - Real.log (n i.succ : ℝ) + 1) -
          Real.log (n i.succ : ℝ) - 1) ≤
        Real.log ((B_step i : ℝ) ^ (n i.succ)) - Real.log ((n i.succ).factorial : ℝ) := by
      intro i
      have hHm_pos : (2 : ℝ) ≤ H_min := by exact_mod_cast (by omega : 2 ≤ H_min)
      have hfac_pos : (0 : ℝ) < 1 - 1 / (H_min : ℝ) := by
        have : 1 / (H_min : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith
      have hnc_pos : (0 : ℝ) < n i.castSucc := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < n₀) (hn_ge_n₀ i.castSucc)
      have hns_pos : 1 ≤ n i.succ := le_trans (by omega : 1 ≤ n₀) (hn_ge_n₀ i.succ)
      have hq_pos : (0 : ℝ) < QPool i := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < n₀) (hQPool_ge_n₀ i)
      have hlogB : Real.log 2 + 2 * Real.log (1 - 1 / (H_min : ℝ)) +
          Real.log (n i.castSucc : ℝ) + Real.log (QPool i : ℝ) ≤ Real.log (B_step i : ℝ) := by
        have h1 := Real.log_le_log (by positivity) (hBstep_ge i)
        rw [Real.log_mul (by positivity) hq_pos.ne',
          Real.log_mul (by positivity) hnc_pos.ne',
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow] at h1
        push_cast at h1; linarith only [h1]
      rw [Real.log_pow]
      have hmulB : (n i.succ : ℝ) * (Real.log 2 + 2 * Real.log (1 - 1 / (H_min : ℝ)) +
          Real.log (n i.castSucc : ℝ) + Real.log (QPool i : ℝ)) ≤ (n i.succ : ℝ) * Real.log (B_step i : ℝ) :=
        mul_le_mul_of_nonneg_left hlogB (by positivity)
      have hstirl := log_factorial_le (n i.succ) hns_pos
      linarith only [hmulB, hstirl]
    have hsum_le : (∑ i : Fin h, ((n i.succ : ℝ) *
        (Real.log 2 + 2 * Real.log (1 - 1 / (H_min : ℝ)) +
          Real.log (n i.castSucc : ℝ) + Real.log (QPool i : ℝ) - Real.log (n i.succ : ℝ) + 1) -
        Real.log (n i.succ : ℝ) - 1)) ≤
        (∑ i : Fin h, Real.log ((B_step i : ℝ) ^ (n i.succ))) -
        (∑ i : Fin h, Real.log ((n i.succ).factorial : ℝ)) := by
      rw [← sum_sub_distrib]
      exact sum_le_sum fun i _ => hterm_ge i
    linarith only [hlog_ineq, hsum_le]
  clear hF_card hF_card' huniv hR_le hR_le_choose hd_bound hq_le hq'_le hq_le_22B hq'_le_pow
    hlogR_le hKclog_tiny hd₀_le_2B hdict_len hclog_n₀ hch_2K hBstep_ge hBstep_pos hF_pos
  -- Now compare `∑ i : Fin h, n i.succ * (log (n i.castSucc) + log (QPool i) - log (n i.succ) + 1)` with `(s - A) * log s`!
  -- Define the per-layer deficit `def_i = log s - (log (n i.castSucc) + log (QPool i) - log (n i.succ))`.
  -- We bound `∑ i : Fin h, n i.succ * (def_i - 1)` from above!
  have hsum_n_succ : (∑ i : Fin h, (n i.succ : ℝ)) = (s : ℝ) - (A : ℝ) := by
    have : A ≤ s := by omega
    have h1 : (A : ℝ) + ∑ i : Fin h, (n i.succ : ℝ) = (s : ℝ) := by exact_mod_cast hn_sum_eq
    linarith only [h1]
  -- Helper: `nPrefix k ≥ s / (2 * 2^(c_val k))` for all `k`
  have hnPrefix_ge : ∀ k, (s : ℝ) / (2 * (2 : ℝ) ^ (c_val k)) ≤ (nPrefix k : ℝ) := by
    intro k
    have h1 : 2 ^ (c_val k) ≤ s / 2 := by
      have h2 : 2 ^ (c_val k) ≤ 2 ^ (B ^ 2) := Nat.pow_le_pow_right (by decide) (hc_val_le_B2 k)
      have h3 : 2 ^ (B ^ 2) * 2 ≤ 2 ^ (2 * B ^ 2) := by
        have : B ^ 2 + 1 ≤ 2 * B ^ 2 := by nlinarith only [hB_8192]
        calc 2 ^ (B ^ 2) * 2 = 2 ^ (B ^ 2 + 1) := (pow_succ 2 _).symm
          _ ≤ 2 ^ (2 * B ^ 2) := Nat.pow_le_pow_right (by decide) this
      exact (Nat.le_div_iff_mul_le (by decide)).mpr ((Nat.mul_le_mul_right 2 h2).trans (h3.trans h2B2_le_s))
    have hdm : s < (nPrefix k + 1) * 2 ^ (c_val k) := by
      have hdm1 := Nat.div_add_mod s (2 ^ (c_val k))
      have hml1 := Nat.mod_lt s (by positivity : 0 < 2 ^ (c_val k))
      dsimp only [nPrefix]
      rw [add_mul, one_mul, mul_comm (s / _) _]
      omega
    have hnP_ge1 : 1 ≤ nPrefix k := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have : 2 ^ (c_val k) ≤ s := h1.trans (Nat.div_le_self s 2)
      omega
    have h2 : s ≤ 2 * nPrefix k * 2 ^ (c_val k) :=
      (le_of_lt hdm).trans (Nat.mul_le_mul_right _ (by omega : nPrefix k + 1 ≤ 2 * nPrefix k))
    rw [div_le_iff₀ (by positivity)]
    have h2r : (s : ℝ) ≤ (2 * nPrefix k * 2 ^ (c_val k) : ℕ) := by exact_mod_cast h2
    push_cast at h2r; linarith
  have hnPrefix_le : ∀ k, (nPrefix k : ℝ) ≤ (s : ℝ) / (2 : ℝ) ^ (c_val k) := by
    intro k
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self s (2 ^ (c_val k))
  -- Regime 1 (`i < r`): total weighted deficit `≤ 10000 * s / Nat.clog 2 H`
  have hreg1 : ∑ i : Fin h with i.val < r,
      (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ)) ≤
      10000 * (s : ℝ) / (Nat.clog 2 H : ℝ) := by
    have hterm : ∀ i : Fin h, i.val < r →
        (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ)) ≤
        4200 * (s : ℝ) * (((c_val (i.val + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (c_val (i.val + 1))) := by
      intro i hir
      have hni : n i.castSucc = nPrefix i.val := by simp [n, show i.val ≤ r by omega]
      have hnis : n i.succ = nPrefix (i.val + 1) := by simp [n, show i.val + 1 ≤ r by omega]
      have hQi_ge : (nPrefix (i.val - 1) : ℝ) ≤ (QPool i : ℝ) := by
        dsimp only [QPool]
        by_cases hi0 : i.val = 0
        · rw [ite_eq_left hi0, hi0]; simp [n]
        · rw [ite_eq_right hi0]
          have hmem : i.val - 1 ∈ range i.val := mem_range.mpr (by omega)
          have hle := single_le_sum (f := fun l => if hl : l < h + 1 then n ⟨l, hl⟩ else 0) (fun _ _ => Nat.zero_le _) hmem
          have hlt : i.val - 1 < h + 1 := by omega
          rw [dite_eq_left hlt] at hle
          have heq : n ⟨i.val - 1, hlt⟩ = nPrefix (i.val - 1) := by simp [n, show i.val - 1 ≤ r by omega]
          rw [heq] at hle; exact_mod_cast hle
      have hlog_ni : Real.log (s : ℝ) - ((c_val i.val + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n i.castSucc : ℝ) := by
        rw [hni]
        have h1 := Real.log_le_log (by positivity) (hnPrefix_ge i.val)
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        push_cast; linarith only [h1]
      have hlog_Qi : Real.log (s : ℝ) - ((c_val (i.val - 1) + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (QPool i : ℝ) := by
        have h1 := Real.log_le_log (by positivity) ((hnPrefix_ge (i.val - 1)).trans hQi_ge)
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        push_cast; linarith only [h1]
      have hlog_nis : Real.log (n i.succ : ℝ) ≤ Real.log (s : ℝ) := by
        rw [hnis]
        have h1 : (nPrefix (i.val + 1) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.div_le_self s _
        have hpos : (0 : ℝ) < nPrefix (i.val + 1) := by
          have : 0 < n i.succ := lt_of_lt_of_le (by omega) (hn_ge_n₀ i.succ)
          rw [hnis] at this; exact_mod_cast this
        exact Real.log_le_log hpos h1
      have hc1 : c_val i.val ≤ 64 * c_val (i.val + 1) := (hc_val_step i.val).2
      have hc2 : c_val (i.val - 1) ≤ 4096 * c_val (i.val + 1) := by
        by_cases hi0 : i.val = 0
        · rw [hi0] at hc1 ⊢; simp only [Nat.zero_sub]; omega
        · have hstep := (hc_val_step (i.val - 1)).2
          rw [Nat.sub_add_cancel (by omega)] at hstep
          omega
      have hdef_le : Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ) ≤
          4200 * ((c_val (i.val + 1) + 1 : ℕ) : ℝ) := by
        have hlog2 := log_two_lt_one
        have hc1r : (c_val i.val : ℝ) ≤ 64 * (c_val (i.val + 1) : ℝ) := by exact_mod_cast hc1
        have hc2r : (c_val (i.val - 1) : ℝ) ≤ 4096 * (c_val (i.val + 1) : ℝ) := by exact_mod_cast hc2
        push_cast at hlog_ni hlog_Qi ⊢
        nlinarith only [hlog_ni, hlog_Qi, hlog_nis, hc1r, hc2r, hlog2, log_two_pos]
      have hnis_le : (n i.succ : ℝ) ≤ (s : ℝ) / (2 : ℝ) ^ (c_val (i.val + 1)) := by rw [hnis]; exact hnPrefix_le _
      calc (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ))
          ≤ (n i.succ : ℝ) * (4200 * ((c_val (i.val + 1) + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hdef_le (by positivity)
        _ ≤ ((s : ℝ) / (2 : ℝ) ^ (c_val (i.val + 1))) * (4200 * ((c_val (i.val + 1) + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hnis_le (by positivity)
        _ = 4200 * (s : ℝ) * (((c_val (i.val + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (c_val (i.val + 1))) := by ring
    have hanti : ∀ {a b : ℕ}, a ≤ b → (((b + 1 : ℕ) : ℝ) / (2 : ℝ) ^ b) ≤ (((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ a) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
        refine le_trans ?_ ih
        rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith only [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
    have hsum1 : ∑ i : Fin h with i.val < r,
        (((c_val (i.val + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (c_val (i.val + 1))) ≤
        3 / (2 * (Nat.clog 2 H : ℝ)) := by
      -- Map `{i : Fin h | i.val < r}` to `range r` via `i ↦ r - 1 - i.val`
      have hbi : ∑ i : Fin h with i.val < r, (((c_val (i.val + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (c_val (i.val + 1))) =
          ∑ k ∈ range r, (((c_val (k + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (c_val (k + 1))) := by
        refine Finset.sum_nbij (fun i : Fin h => i.val)
          (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
          (fun i₁ _ i₂ _ hEq => Fin.ext hEq)
          (fun k hk => ⟨⟨k, by simp only [mem_coe, mem_range] at hk; omega⟩,
            mem_filter.mpr ⟨mem_univ _, by simp only [mem_coe, mem_range] at hk; exact hk⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hbi]
      have hrefl := (sum_range_reflect (fun j => (((64 ^ j * (2 * Nat.clog 2 H) + 1 : ℕ) : ℝ) /
        (2 : ℝ) ^ (64 ^ j * (2 * Nat.clog 2 H)))) r).symm
      calc ∑ k ∈ range r, (((c_val (k + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (c_val (k + 1)))
          ≤ ∑ k ∈ range r, (((64 ^ (r - 1 - k) * (2 * Nat.clog 2 H) + 1 : ℕ) : ℝ) /
              (2 : ℝ) ^ (64 ^ (r - 1 - k) * (2 * Nat.clog 2 H))) := by
            refine sum_le_sum fun k hk => ?_
            have hk' : k < r := mem_range.mp hk
            have hgeom_k := hc_val_geom (r - 1 - k) (by omega)
            rw [show r - (r - 1 - k) = k + 1 by omega] at hgeom_k
            exact hanti hgeom_k
        _ = ∑ j ∈ range r, (((64 ^ j * (2 * Nat.clog 2 H) + 1 : ℕ) : ℝ) /
              (2 : ℝ) ^ (64 ^ j * (2 * Nat.clog 2 H))) := hrefl.symm
        _ ≤ 3 / ((2 * Nat.clog 2 H : ℕ) : ℝ) := geom_tail_sum_bound (by omega) r
        _ = 3 / (2 * (Nat.clog 2 H : ℝ)) := by push_cast; ring
    calc ∑ i : Fin h with i.val < r,
            (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ))
        ≤ ∑ i : Fin h with i.val < r,
            4200 * (s : ℝ) * (((c_val (i.val + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (c_val (i.val + 1))) :=
          sum_le_sum fun i hi => hterm i (mem_filter.mp hi).2
      _ = 4200 * (s : ℝ) * ∑ i : Fin h with i.val < r,
            (((c_val (i.val + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (c_val (i.val + 1))) := (mul_sum ..).symm
      _ ≤ 4200 * (s : ℝ) * (3 / (2 * (Nat.clog 2 H : ℝ))) := mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ ≤ 10000 * (s : ℝ) / (Nat.clog 2 H : ℝ) := by
          have : (0 : ℝ) < Nat.clog 2 H := by positivity
          have : 4200 * (s : ℝ) * (3 / (2 * (Nat.clog 2 H : ℝ))) = 6300 * (s : ℝ) / (Nat.clog 2 H : ℝ) := by ring
          rw [this]; gcongr; norm_num
  -- Regime 2 (`i = r` or `i = r + 1`): total weighted deficit `≤ 40000 * (Nat.clog 2 H / H) * s`
  have hM_ge_half : (s : ℝ) / (2 * (H : ℝ)) ≤ (M : ℝ) := by
    have h1 : 19 * s ≤ 20 * S_rem := by
      have : A + S_r ≤ s / 20 := hASr_le
      omega
    have h2 : s ≤ 2 * M * H := by
      have hdm : H * M + S_rem % H = S_rem := Nat.div_add_mod S_rem H
      have hml := Nat.mod_lt S_rem (by omega : 0 < H)
      have hs_big : 100 * H ≤ s := by
        have h100H : 100 * H ≤ 2 ^ (B ^ 2) := by
          have : 100 * H ≤ 100 * B := by omega
          have hB4 := pow_two_ge_pow_four B (by omega)
          have : 2 ^ B ≤ 2 ^ (B ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith only [hB_8192])
          have h100B : 100 * B ≤ B ^ 2 := by nlinarith only [hB_8192]
          have h24 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
          omega
        have : 2 ^ (B ^ 2) ≤ s := (Nat.pow_le_pow_right (by decide) (by nlinarith only [hB_8192])).trans h2B2_le_s
        omega
      nlinarith only [h1, hdm, hml, hs_big]
    rw [div_le_iff₀ (by positivity)]
    have h2r : (s : ℝ) ≤ (2 * M * H : ℕ) := by exact_mod_cast h2
    push_cast at h2r
    linarith only [h2r, show (M : ℝ) * (2 * (H : ℝ)) = 2 * (M : ℝ) * (H : ℝ) by ring]
  have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) / (H : ℝ) := by
    have h1 : M * H ≤ s := (Nat.div_mul_le_self S_rem H).trans (by omega)
    have h2 : H ≤ s := by
      have : H ≤ B := hH_le_B
      have : B ≤ 2 ^ (2 * B ^ 2) := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hB_8192]))
      omega
    rw [le_div_iff₀ (by positivity)]
    have h3 : (M + 1) * H ≤ 2 * s := by nlinarith only [h1, h2]
    have h3r : ((M + 1) * H : ℕ) ≤ 2 * s := h3
    have h3r' : (((M + 1) * H : ℕ) : ℝ) ≤ (2 * s : ℝ) := by exact_mod_cast h3r
    push_cast at h3r' ⊢; linarith only [h3r']
  have hreg2 : ∑ i : Fin h with i.val = r ∨ i.val = r + 1,
      (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ)) ≤
      40000 * (s : ℝ) * ((Nat.clog 2 H : ℝ) / (H : ℝ)) := by
    have hterm2 : ∀ i : Fin h, (i.val = r ∨ i.val = r + 1) →
        (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ)) ≤
        20000 * (s : ℝ) * ((Nat.clog 2 H : ℝ) / (H : ℝ)) := by
      intro i hi
      have hnis_le : (n i.succ : ℝ) ≤ 2 * (s : ℝ) / (H : ℝ) := by
        have h1 : n i.succ ≤ M + 1 := by
          simp only [n, Fin.val_succ, ite_eq_right (by omega : ¬ (i.val + 1 ≤ r))]
          split <;> omega
        exact (by exact_mod_cast h1 : (n i.succ : ℝ) ≤ ((M + 1 : ℕ) : ℝ)).trans hM1_le
      have hlog_nis : Real.log (n i.succ : ℝ) ≤ Real.log (s : ℝ) := by
        have hle : (n i.succ : ℝ) ≤ (s : ℝ) := by
          have hn_le_M1 : n i.succ ≤ M + 1 := by
            simp only [n, Fin.val_succ, ite_eq_right (by omega : ¬ (i.val + 1 ≤ r))]; split <;> omega
          have h2 : ((M + 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) / (H : ℝ) := hM1_le
          have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast (by omega : 2 ≤ H)
          have h2sH : 2 * (s : ℝ) / (H : ℝ) ≤ (s : ℝ) := by
            rw [div_le_iff₀ (by positivity)]; nlinarith only [hH2, show (0 : ℝ) ≤ (s : ℝ) by positivity]
          have hnr : (n i.succ : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hn_le_M1
          linarith only [hnr, h2, h2sH]
        have hpos : (0 : ℝ) < n i.succ := by exact_mod_cast lt_of_lt_of_le (by omega) (hn_ge_n₀ i.succ)
        exact Real.log_le_log hpos hle
      have hlog_cr : Real.log (s : ℝ) - (128 * (Nat.clog 2 H : ℝ) + 1) ≤ Real.log (nPrefix r : ℝ) := by
        have h1 := Real.log_le_log (by positivity) (hnPrefix_ge r)
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        have hcr : (c_val r : ℝ) ≤ 128 * (Nat.clog 2 H : ℝ) := by exact_mod_cast hc_val_r_le
        have hlog2 := log_two_lt_one
        nlinarith only [h1, hcr, hlog2, log_two_pos]
      have hlog_crm1 : Real.log (s : ℝ) - (8192 * (Nat.clog 2 H : ℝ) + 1) ≤ Real.log (nPrefix (r - 1) : ℝ) := by
        have h1 := Real.log_le_log (by positivity) (hnPrefix_ge (r - 1))
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        have hstep := (hc_val_step (r - 1)).2
        rw [Nat.sub_add_cancel (by omega)] at hstep
        have hcrm1 : (c_val (r - 1) : ℝ) ≤ 8192 * (Nat.clog 2 H : ℝ) := by
          have : c_val (r - 1) ≤ 8192 * Nat.clog 2 H := by omega
          exact_mod_cast this
        have hlog2 := log_two_lt_one
        nlinarith only [h1, hcrm1, hlog2, log_two_pos]
      have hlog_M : Real.log (s : ℝ) - ((Nat.clog 2 H : ℝ) + 1) ≤ Real.log (M : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hM_ge_half
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)] at h1
        have hH_le : (H : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 H) := by exact_mod_cast Nat.le_pow_clog (by decide) H
        have hlogH : Real.log (H : ℝ) ≤ (Nat.clog 2 H : ℝ) * Real.log 2 := by
          have := Real.log_le_log (by positivity) hH_le
          rwa [Real.log_pow] at this
        have hlog2 := log_two_lt_one
        nlinarith only [h1, hlogH, hlog2, log_two_pos]
      have hdef_le : Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ) ≤
          10000 * (Nat.clog 2 H : ℝ) := by
        rcases hi with hir | hir1
        · -- `i.val = r`
          have hni : n i.castSucc = nPrefix r := by simp [n, hir]
          have hQi : (nPrefix (r - 1) : ℝ) ≤ (QPool i : ℝ) := by
            dsimp only [QPool]
            rw [ite_eq_right (by omega)]
            have hmem : r - 1 ∈ range i.val := mem_range.mpr (by omega)
            have hle := single_le_sum (f := fun l => if hl : l < h + 1 then n ⟨l, hl⟩ else 0) (fun _ _ => Nat.zero_le _) hmem
            rw [dite_eq_left (by omega : r - 1 < h + 1)] at hle
            have heq : n ⟨r - 1, by omega⟩ = nPrefix (r - 1) := by simp [n]
            rw [heq] at hle; exact_mod_cast hle
          have hnPr_pos : (0 : ℝ) < nPrefix (r - 1) := lt_of_lt_of_le (by positivity) (hnPrefix_ge (r - 1))
          have hlogQ := (Real.log_le_log hnPr_pos hQi).trans' hlog_crm1
          rw [hni]
          have hcl20 : (20 : ℝ) ≤ Nat.clog 2 H := by exact_mod_cast hH_clog_pos
          linarith only [hlog_cr, hlogQ, hlog_nis, hcl20]
        · -- `i.val = r + 1`
          have hni : (M : ℝ) ≤ (n i.castSucc : ℝ) := by
            have : M ≤ n i.castSucc := by simp only [n, Fin.val_castSucc, ite_eq_right (by omega : ¬ (i.val ≤ r))]; omega
            exact_mod_cast this
          have hQi : (nPrefix r : ℝ) ≤ (QPool i : ℝ) := by
            dsimp only [QPool]
            rw [ite_eq_right (by omega)]
            have hmem : r ∈ range i.val := mem_range.mpr (by omega)
            have hle := single_le_sum (f := fun l => if hl : l < h + 1 then n ⟨l, hl⟩ else 0) (fun _ _ => Nat.zero_le _) hmem
            rw [dite_eq_left (by omega : r < h + 1)] at hle
            have heq : n ⟨r, by omega⟩ = nPrefix r := by simp [n]
            rw [heq] at hle; exact_mod_cast hle
          have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM_ge_half
          have hnPr_pos : (0 : ℝ) < nPrefix r := lt_of_lt_of_le (by positivity) (hnPrefix_ge r)
          have hlogN := (Real.log_le_log hM_pos hni).trans' hlog_M
          have hlogQ := (Real.log_le_log hnPr_pos hQi).trans' hlog_cr
          have hcl20 : (20 : ℝ) ≤ Nat.clog 2 H := by exact_mod_cast hH_clog_pos
          linarith only [hlogN, hlogQ, hlog_nis, hcl20]
      calc (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ))
          ≤ (n i.succ : ℝ) * (10000 * (Nat.clog 2 H : ℝ)) := mul_le_mul_of_nonneg_left hdef_le (by positivity)
        _ ≤ (2 * (s : ℝ) / (H : ℝ)) * (10000 * (Nat.clog 2 H : ℝ)) := mul_le_mul_of_nonneg_right hnis_le (by positivity)
        _ = 20000 * (s : ℝ) * ((Nat.clog 2 H : ℝ) / (H : ℝ)) := by ring
    have hcard2 : (univ.filter fun i : Fin h => i.val = r ∨ i.val = r + 1).card ≤ 2 := by
      have hsub : (univ.filter fun i : Fin h => i.val = r ∨ i.val = r + 1) ⊆
          {⟨r, by omega⟩, ⟨r + 1, by omega⟩} := by
        intro i hi
        rcases (mem_filter.mp hi).2 with h1 | h2
        · exact mem_insert.mpr (Or.inl (Fin.ext h1))
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Fin.ext h2)))
      exact (card_le_card hsub).trans card_le_two
    calc ∑ i : Fin h with i.val = r ∨ i.val = r + 1,
            (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ))
        ≤ ∑ _i : Fin h with _i.val = r ∨ _i.val = r + 1,
            (20000 * (s : ℝ) * ((Nat.clog 2 H : ℝ) / (H : ℝ))) :=
          sum_le_sum fun i hi => hterm2 i (mem_filter.mp hi).2
      _ = ((univ.filter fun i : Fin h => i.val = r ∨ i.val = r + 1).card : ℝ) *
            (20000 * (s : ℝ) * ((Nat.clog 2 H : ℝ) / (H : ℝ))) := by simp [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (20000 * (s : ℝ) * ((Nat.clog 2 H : ℝ) / (H : ℝ))) := by
          gcongr; exact_mod_cast hcard2
      _ = 40000 * (s : ℝ) * ((Nat.clog 2 H : ℝ) / (H : ℝ)) := by ring
  -- Regime 3 (`r + 2 ≤ i < h`): total weighted deficit `≤ s + 12 * s / H`!
  have hreg3 : ∑ i : Fin h with r + 2 ≤ i.val,
      (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ)) ≤
      (s : ℝ) + 12 * (s : ℝ) / (H : ℝ) := by
    have hM_ge_tight : (1 - 5 / (H : ℝ)) * ((s : ℝ) / (H : ℝ)) ≤ (M : ℝ) := by
      have hAS : (A + S_r : ℝ) ≤ 4 * (s : ℝ) / (H : ℝ) := by
        have hA1 : (A : ℝ) * (H : ℝ) ≤ (s : ℝ) := by
          exact_mod_cast (Nat.le_div_iff_mul_le (by omega)).mp hA_le_sH
        have hSr1 : (S_r : ℝ) * (H : ℝ) ≤ 3 * (s : ℝ) := by
          exact_mod_cast (Nat.le_div_iff_mul_le (by omega)).mp hS_r_le
        rw [le_div_iff₀ (by positivity)]; linarith only [hA1, hSr1]
      have hSrem : (s : ℝ) - 4 * (s : ℝ) / (H : ℝ) ≤ (S_rem : ℝ) := by
        have hle : A + S_r ≤ s := by omega
        have hcast : (S_rem : ℝ) = (s : ℝ) - (A + S_r : ℝ) := by
          have : S_rem = s - (A + S_r) := by omega
          rw [this, Nat.cast_sub hle, Nat.cast_add]
        linarith only [hcast, hAS]
      have hMH : (S_rem : ℝ) - (H : ℝ) ≤ (M : ℝ) * (H : ℝ) := by
        have hdm : H * M + S_rem % H = S_rem := Nat.div_add_mod S_rem H
        have hml := Nat.mod_lt S_rem (by omega : 0 < H)
        have : S_rem ≤ M * H + H := by nlinarith only [hdm, hml]
        have h3r : (S_rem : ℝ) ≤ (M : ℝ) * (H : ℝ) + (H : ℝ) := by exact_mod_cast this
        linarith only [h3r]
      have hH2_le_s : (H : ℝ) ^ 2 ≤ (s : ℝ) := by
        have : H ^ 2 ≤ 2 ^ (2 * B ^ 2) := by
          have hB2_le : B ^ 2 ≤ 2 ^ (2 * B ^ 2) := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hB_8192]))
          nlinarith only [hH_le_B, hB2_le]
        exact_mod_cast this.trans h2B2_le_s
      have h1 : (1 - 5 / (H : ℝ)) * (s : ℝ) ≤ (M : ℝ) * (H : ℝ) := by
        have hH_le : (H : ℝ) ≤ (s : ℝ) / (H : ℝ) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hH2_le_s])
        have hring : (1 - 5 / (H : ℝ)) * (s : ℝ) = (s : ℝ) - 5 * ((s : ℝ) / (H : ℝ)) := by ring
        have h4s : 4 * (s : ℝ) / (H : ℝ) = 4 * ((s : ℝ) / (H : ℝ)) := by ring
        linarith only [hSrem, hMH, hH_le, hring, h4s]
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < H)
      calc (1 - 5 / (H : ℝ)) * ((s : ℝ) / (H : ℝ)) * (H : ℝ)
          = (1 - 5 / (H : ℝ)) * (s : ℝ) := by field_simp
        _ ≤ (M : ℝ) * (H : ℝ) := h1
    have hlogM_tight : Real.log (s : ℝ) - Real.log (H : ℝ) - 10 / (H : ℝ) ≤ Real.log (M : ℝ) := by
      have h1m : 1 - 5 / (H : ℝ) > 0 := by
        have hH100_r : (100 : ℝ) ≤ H := by exact_mod_cast hH100
        have h5 : 5 / (H : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hH100_r]
        linarith only [h5]
      have h1 := Real.log_le_log (by positivity) hM_ge_tight
      rw [Real.log_mul h1m.ne' (by positivity), Real.log_div (by positivity) (by positivity)] at h1
      have h2 := log_one_sub_ge (x := 5 / (H : ℝ)) (by positivity) (by
        have hH100_r : (100 : ℝ) ≤ H := by exact_mod_cast hH100
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hH100_r])
      linarith only [h1, h2, show -2 * (5 / (H : ℝ)) = -(10 / (H : ℝ)) by ring]
    have hterm3 : ∀ i : Fin h, r + 2 ≤ i.val →
        (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ)) ≤
        ((M + 1 : ℕ) : ℝ) * (Real.log (H : ℝ) - Real.log ((i.val - r - 1 : ℕ) : ℝ)) +
        (n i.succ : ℝ) * (10 / (H : ℝ) + 1 / (M : ℝ)) := by
      intro i hi
      have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM_ge_half
      have hnc_ge : (M : ℝ) ≤ (n i.castSucc : ℝ) := by
        have : M ≤ n i.castSucc := by simp only [n, Fin.val_castSucc, ite_eq_right (by omega : ¬ (i.val ≤ r))]; omega
        exact_mod_cast this
      have hns_le : (n i.succ : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
        have : n i.succ ≤ M + 1 := by simp only [n, Fin.val_succ, ite_eq_right (by omega : ¬ (i.val + 1 ≤ r))]; split <;> omega
        exact_mod_cast this
      have hratio : Real.log (n i.succ : ℝ) - Real.log (n i.castSucc : ℝ) ≤ 1 / (M : ℝ) := by
        have h1 : Real.log (n i.succ : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast lt_of_lt_of_le (by omega) (hn_ge_n₀ i.succ)) hns_le
        have h2 : Real.log (M : ℝ) ≤ Real.log (n i.castSucc : ℝ) := Real.log_le_log hM_pos hnc_ge
        have h3 : Real.log (((M + 1 : ℕ) : ℝ) / (M : ℝ)) ≤ ((M + 1 : ℕ) : ℝ) / (M : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) hM_pos.ne'] at h3
        have h4 : ((M + 1 : ℕ) : ℝ) / (M : ℝ) - 1 = 1 / (M : ℝ) := by push_cast; field_simp; ring
        linarith only [h1, h2, h3, h4]
      have hQ_ge : ((i.val - r - 1 : ℕ) : ℝ) * (M : ℝ) ≤ (QPool i : ℝ) := by
        dsimp only [QPool]
        rw [ite_eq_right (by omega)]
        -- Layers `r + 1 .. i.val - 1` (there are `i.val - r - 1` of them) each have size `≥ M`!
        let I := (range i.val).filter fun l => r + 1 ≤ l
        have hI_card : I.card = i.val - r - 1 := by
          have hI_eq : I = Finset.Ico (r + 1) i.val := by
            ext l; simp only [I, mem_filter, mem_range, mem_Ico]; omega
          rw [hI_eq, Nat.card_Ico]; omega
        have hsum_ge : (i.val - r - 1) * M ≤ ∑ l ∈ range i.val, (if hl : l < h + 1 then n ⟨l, hl⟩ else 0) := by
          calc (i.val - r - 1) * M = ∑ _l ∈ I, M := by simp [sum_const, hI_card, smul_eq_mul]
            _ ≤ ∑ l ∈ I, (if hl : l < h + 1 then n ⟨l, hl⟩ else 0) := by
                refine sum_le_sum fun l hl => ?_
                have hl_r : l < i.val := mem_range.mp (mem_filter.mp hl).1
                have hl_ge : r + 1 ≤ l := (mem_filter.mp hl).2
                rw [dite_eq_left (by omega : l < h + 1)]
                simp only [n, ite_eq_right (by omega : ¬ (l ≤ r))]; omega
            _ ≤ ∑ l ∈ range i.val, (if hl : l < h + 1 then n ⟨l, hl⟩ else 0) :=
                sum_le_sum_of_subset (filter_subset _ _)
        exact_mod_cast hsum_ge
      have hlogQ : Real.log ((i.val - r - 1 : ℕ) : ℝ) + Real.log (M : ℝ) ≤ Real.log (QPool i : ℝ) := by
        have hpos_j : (0 : ℝ) < ((i.val - r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < i.val - r - 1)
        have h1 := Real.log_le_log (by positivity) hQ_ge
        rwa [Real.log_mul hpos_j.ne' hM_pos.ne'] at h1
      have hlogH_ge : 0 ≤ Real.log (H : ℝ) - Real.log ((i.val - r - 1 : ℕ) : ℝ) := by
        have hle : ((i.val - r - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : i.val - r - 1 ≤ H)
        have hpos_j : (0 : ℝ) < ((i.val - r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < i.val - r - 1)
        linarith [Real.log_le_log hpos_j hle]
      have hdef_le : Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ) ≤
          (Real.log (H : ℝ) - Real.log ((i.val - r - 1 : ℕ) : ℝ)) + (10 / (H : ℝ) + 1 / (M : ℝ)) := by
        linarith only [hratio, hlogQ, hlogM_tight]
      calc (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ))
          ≤ (n i.succ : ℝ) * ((Real.log (H : ℝ) - Real.log ((i.val - r - 1 : ℕ) : ℝ)) + (10 / (H : ℝ) + 1 / (M : ℝ))) :=
            mul_le_mul_of_nonneg_left hdef_le (by positivity)
        _ = (n i.succ : ℝ) * (Real.log (H : ℝ) - Real.log ((i.val - r - 1 : ℕ) : ℝ)) +
            (n i.succ : ℝ) * (10 / (H : ℝ) + 1 / (M : ℝ)) := by ring
        _ ≤ ((M + 1 : ℕ) : ℝ) * (Real.log (H : ℝ) - Real.log ((i.val - r - 1 : ℕ) : ℝ)) +
            (n i.succ : ℝ) * (10 / (H : ℝ) + 1 / (M : ℝ)) := by
            gcongr
    -- Bound the main Stirling sum `∑_{k=1}^{H-2} (log H - log k) ≤ H`
    have hstirl_H : ∑ i : Fin h with r + 2 ≤ i.val,
        (Real.log (H : ℝ) - Real.log ((i.val - r - 1 : ℕ) : ℝ)) ≤ (H : ℝ) := by
      have hbi : ∑ i : Fin h with r + 2 ≤ i.val, (Real.log (H : ℝ) - Real.log ((i.val - r - 1 : ℕ) : ℝ)) =
          ∑ k ∈ range (H - 2), (Real.log (H : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
        have hh_eq : h = r + H := rfl
        refine Finset.sum_nbij (fun i : Fin h => i.val - r - 2)
          (fun i hi => by have := (mem_filter.mp hi).2; have := i.isLt; exact mem_range.mpr (by omega))
          (fun i₁ hi₁ i₂ hi₂ hEq => by
            have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hi₂).2; dsimp only at hEq; exact Fin.ext (by omega))
          (fun k hk => ⟨⟨r + 2 + k, by simp only [mem_coe, mem_range] at hk; omega⟩,
            mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩)
          (fun i hi => by
            have := (mem_filter.mp hi).2
            congr 1; congr 1; exact_mod_cast (by omega : i.val - r - 1 = (i.val - r - 2) + 1))
      rw [hbi, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have hlog_fact : ∑ k ∈ range (H - 2), Real.log ((k + 1 : ℕ) : ℝ) = Real.log ((H - 2).factorial : ℝ) := by
        have hprod : ∏ k ∈ range (H - 2), ((k + 1 : ℕ) : ℝ) = ((H - 2).factorial : ℝ) := by
          exact_mod_cast Finset.prod_range_add_one_eq_factorial (H - 2)
        rw [← hprod, Real.log_prod (fun k _ => by positivity)]
      rw [hlog_fact]
      have hge := log_factorial_ge (H - 2) (by omega)
      have hHm2_pos : (0 : ℝ) < ((H - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H - 2)
      have hdiv_le : ((H - 2 : ℕ) : ℝ) * (Real.log (H : ℝ) - Real.log ((H - 2 : ℕ) : ℝ)) ≤ 2 := by
        rw [← Real.log_div (by positivity) hHm2_pos.ne']
        have h1 : Real.log ((H : ℝ) / ((H - 2 : ℕ) : ℝ)) ≤ (H : ℝ) / ((H - 2 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : ((H - 2 : ℕ) : ℝ) * ((H : ℝ) / ((H - 2 : ℕ) : ℝ) - 1) = 2 := by
          have hcast : ((H - 2 : ℕ) : ℝ) = (H : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ H)]; simp
          have hne : (H : ℝ) - 2 ≠ 0 := by linarith only [hHm2_pos, hcast]
          rw [hcast]; field_simp [hne]; ring
        calc ((H - 2 : ℕ) : ℝ) * Real.log ((H : ℝ) / ((H - 2 : ℕ) : ℝ))
            ≤ ((H - 2 : ℕ) : ℝ) * ((H : ℝ) / ((H - 2 : ℕ) : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left h1 hHm2_pos.le
          _ = 2 := h2
      have hcast : ((H - 2 : ℕ) : ℝ) = (H : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ H)]; simp
      linarith only [hge, hdiv_le, hcast]
    have hMH_le_s : ((M + 1 : ℕ) : ℝ) * (H : ℝ) ≤ (s : ℝ) + (H : ℝ) := by
      have hMH : M * H ≤ s := (Nat.div_mul_le_self S_rem H).trans (by omega)
      have h1 : (M + 1) * H ≤ s + H := by nlinarith only [hMH]
      have h1r : (((M + 1) * H : ℕ) : ℝ) ≤ ((s + H : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h1r ⊢; linarith only [h1r]
    have hsum_ns_le : (∑ i : Fin h with r + 2 ≤ i.val, (n i.succ : ℝ)) ≤ (s : ℝ) := by
      calc (∑ i : Fin h with r + 2 ≤ i.val, (n i.succ : ℝ))
          ≤ ∑ i : Fin h, (n i.succ : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (s : ℝ) - (A : ℝ) := hsum_n_succ
        _ ≤ (s : ℝ) := by linarith only [show (0 : ℝ) ≤ (A : ℝ) by positivity]
    have h1M_le : (s : ℝ) * (1 / (M : ℝ)) ≤ 2 * (H : ℝ) := by
      have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM_ge_half
      rw [mul_one_div, div_le_iff₀ hM_pos]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (H : ℝ))).mp hM_ge_half
      linarith only [h1]
    have hH_le_sH : (H : ℝ) ≤ (s : ℝ) / (H : ℝ) := by
      rw [le_div_iff₀ (by positivity), ← sq]
      have : H ^ 2 ≤ 2 ^ (2 * B ^ 2) := by
        have hB2_le : B ^ 2 ≤ 2 ^ (2 * B ^ 2) := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hB_8192]))
        nlinarith only [hH_le_B, hB2_le]
      exact_mod_cast this.trans h2B2_le_s
    calc ∑ i : Fin h with r + 2 ≤ i.val,
            (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ))
        ≤ ∑ i : Fin h with r + 2 ≤ i.val,
            (((M + 1 : ℕ) : ℝ) * (Real.log (H : ℝ) - Real.log ((i.val - r - 1 : ℕ) : ℝ)) +
             (n i.succ : ℝ) * (10 / (H : ℝ) + 1 / (M : ℝ))) :=
          sum_le_sum fun i hi => hterm3 i (mem_filter.mp hi).2
      _ = ((M + 1 : ℕ) : ℝ) * ∑ i : Fin h with r + 2 ≤ i.val, (Real.log (H : ℝ) - Real.log ((i.val - r - 1 : ℕ) : ℝ)) +
          (∑ i : Fin h with r + 2 ≤ i.val, (n i.succ : ℝ)) * (10 / (H : ℝ) + 1 / (M : ℝ)) := by
          rw [sum_add_distrib, ← mul_sum, ← sum_mul]
      _ ≤ ((M + 1 : ℕ) : ℝ) * (H : ℝ) + (s : ℝ) * (10 / (H : ℝ) + 1 / (M : ℝ)) := by
          have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM_ge_half
          exact add_le_add (mul_le_mul_of_nonneg_left hstirl_H (by positivity))
            (mul_le_mul_of_nonneg_right hsum_ns_le (by positivity))
      _ ≤ ((s : ℝ) + (H : ℝ)) + (10 * (s : ℝ) / (H : ℝ) + 2 * (H : ℝ)) := by
          have hring : (s : ℝ) * (10 / (H : ℝ) + 1 / (M : ℝ)) = 10 * (s : ℝ) / (H : ℝ) + (s : ℝ) * (1 / (M : ℝ)) := by ring
          linarith only [hMH_le_s, h1M_le, hring]
      _ ≤ (s : ℝ) + 12 * (s : ℝ) / (H : ℝ) := by
          -- Wait: `3 * H ≤ 2 * (s / H)`? Yes, since `H^2 ≤ s / 2`!
          have h3H : 3 * (H : ℝ) ≤ 2 * (s : ℝ) / (H : ℝ) := by
            rw [le_div_iff₀ (by positivity), mul_assoc, ← sq]
            have : 3 * H ^ 2 ≤ 2 ^ (2 * B ^ 2) := by
              have h3B2 : 3 * B ^ 2 ≤ 2 ^ (2 * B ^ 2) := by
                have hB4 := pow_two_ge_pow_four B (by omega)
                have h2B : 2 ^ B ≤ 2 ^ (2 * B ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith only [hB_8192])
                have h3le : 3 * B ^ 2 ≤ B ^ 4 := by
                  calc 3 * B ^ 2 ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul_right _ (by nlinarith only [hB_8192])
                    _ = B ^ 4 := by ring
                omega
              nlinarith only [hH_le_B, h3B2]
            have : 3 * H ^ 2 ≤ 2 * s := by omega
            exact_mod_cast this
          linarith only [h3H, show 10 * (s : ℝ) / (H : ℝ) + 2 * (s : ℝ) / (H : ℝ) = 12 * (s : ℝ) / (H : ℝ) by ring]
  -- Combine all 3 regimes into the full sum over `Fin h`!
  have hpart_sum : ∀ f : Fin h → ℝ,
      ∑ i : Fin h, f i =
        (∑ i : Fin h with i.val < r, f i) +
        (∑ i : Fin h with i.val = r ∨ i.val = r + 1, f i) +
        (∑ i : Fin h with r + 2 ≤ i.val, f i) := by
    intro f
    let S1 := univ.filter fun i : Fin h => i.val < r
    let S2 := univ.filter fun i : Fin h => i.val = r ∨ i.val = r + 1
    let S3 := univ.filter fun i : Fin h => r + 2 ≤ i.val
    have hd12 : Disjoint S1 S2 := disjoint_left.mpr fun i h1 h2 => by
      simp only [S1, S2, mem_filter] at h1 h2; omega
    have hd123 : Disjoint (S1 ∪ S2) S3 := disjoint_left.mpr fun i h12 h3 => by
      simp only [S1, S2, S3, mem_union, mem_filter] at h12 h3; omega
    have huniv : (S1 ∪ S2) ∪ S3 = univ := by
      ext i; simp only [S1, S2, S3, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
    conv_lhs => rw [← huniv, sum_union hd123, sum_union hd12]
  have htotal_def : ∑ i : Fin h,
      (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ)) ≤
      (s : ℝ) + 10000 * (s : ℝ) / (Nat.clog 2 H : ℝ) + 40000 * (s : ℝ) * ((Nat.clog 2 H : ℝ) / (H : ℝ)) +
        12 * (s : ℝ) / (H : ℝ) := by
    rw [hpart_sum]
    linarith only [hreg1, hreg2, hreg3]
  -- Bound the small leftover terms in `hlog_main`
  have hlog_1m : -2 / (H_min : ℝ) ≤ Real.log (1 - 1 / (H_min : ℝ)) := by
    have hHm100_r : (100 : ℝ) ≤ H_min := by exact_mod_cast hHm100
    have hle : 1 / (H_min : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hHm100_r]
    have h1 := log_one_sub_ge (x := 1 / (H_min : ℝ)) (by positivity) hle
    linarith only [h1, show -2 * (1 / (H_min : ℝ)) = -2 / (H_min : ℝ) by ring]
  have hlogs_le_2B : Real.log (s : ℝ) ≤ (2 : ℝ) ^ B := by
    have h1 : (s : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hs_le_2L
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : (L : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast hL_le_2B
    have hlog2 := log_two_lt_one
    nlinarith only [h2, h3, hlog2, log_two_pos]
  have hA_logs : (A : ℝ) * (Real.log (s : ℝ) + Real.log 2) ≤ 2 * (s : ℝ) / (H : ℝ) := by
    have hA_r : (A : ℝ) ≤ (s : ℝ) / (2 : ℝ) ^ (2 * B) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hA_le
    have hH2B : (H : ℝ) * (2 : ℝ) ^ B ≤ (2 : ℝ) ^ (2 * B) := by
      have : H ≤ 2 ^ B := hH_le_B.trans (Nat.lt_two_pow_self).le
      have : H * 2 ^ B ≤ 2 ^ (2 * B) := by
        calc H * 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul_right _ this
          _ = 2 ^ (2 * B) := by rw [← pow_add, two_mul]
      exact_mod_cast this
    have hsum_le : Real.log (s : ℝ) + Real.log 2 ≤ 2 * (2 : ℝ) ^ B := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
      linarith only [hlogs_le_2B, h1, log_two_lt_one]
    calc (A : ℝ) * (Real.log (s : ℝ) + Real.log 2)
        ≤ ((s : ℝ) / (2 : ℝ) ^ (2 * B)) * (2 * (2 : ℝ) ^ B) :=
          mul_le_mul hA_r hsum_le (by positivity) (by positivity)
      _ = 2 * (s : ℝ) * ((2 : ℝ) ^ B / (2 : ℝ) ^ (2 * B)) := by ring
      _ ≤ 2 * (s : ℝ) * (1 / (H : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          linarith only [hH2B]
      _ = 2 * (s : ℝ) / (H : ℝ) := by ring
  have hstirl_err : ∑ i : Fin h, (Real.log (n i.succ : ℝ) + 1) ≤ (s : ℝ) / (H : ℝ) := by
    have h1 : ∀ i : Fin h, Real.log (n i.succ : ℝ) + 1 ≤ (2 : ℝ) ^ B + 1 := by
      intro i
      have hle : (n i.succ : ℝ) ≤ (s : ℝ) := by
        have h2 : n i.succ ≤ ∑ j : Fin h, n j.succ :=
          single_le_sum (f := fun j : Fin h => n j.succ) (fun _ _ => Nat.zero_le _) (mem_univ i)
        have : n i.succ ≤ s := by omega
        exact_mod_cast this
      have hpos : (0 : ℝ) < n i.succ := by exact_mod_cast lt_of_lt_of_le (by omega) (hn_ge_n₀ i.succ)
      linarith only [Real.log_le_log hpos hle, hlogs_le_2B]
    have hBh : (h : ℝ) * ((2 : ℝ) ^ B + 1) ≤ (s : ℝ) / (H : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hnat : h * (2 ^ B + 1) * H ≤ s := by
        have h1' : h * H ≤ B ^ 2 := by nlinarith only [hh_le_B, hH_le_B]
        have h2' : B ^ 2 * (2 ^ B + 1) ≤ 2 ^ (2 * B ^ 2) := by
          have : B ^ 2 ≤ 2 ^ B := by
            have hB4 := pow_two_ge_pow_four B (by omega)
            have h24 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
            omega
          have : 2 ^ B + 1 ≤ 2 ^ (B + 1) := by rw [pow_succ]; have : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by decide); omega
          calc B ^ 2 * (2 ^ B + 1) ≤ 2 ^ B * 2 ^ (B + 1) := Nat.mul_le_mul ‹_› this
            _ = 2 ^ (2 * B + 1) := by rw [← pow_add]; congr 1; omega
            _ ≤ 2 ^ (2 * B ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith only [hB_8192])
        calc h * (2 ^ B + 1) * H = (h * H) * (2 ^ B + 1) := by ring
          _ ≤ B ^ 2 * (2 ^ B + 1) := Nat.mul_le_mul_right _ h1'
          _ ≤ 2 ^ (2 * B ^ 2) := h2'
          _ ≤ s := h2B2_le_s
      exact_mod_cast hnat
    calc ∑ i : Fin h, (Real.log (n i.succ : ℝ) + 1)
        ≤ ∑ _i : Fin h, ((2 : ℝ) ^ B + 1) := sum_le_sum fun i _ => h1 i
      _ = (h : ℝ) * ((2 : ℝ) ^ B + 1) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (s : ℝ) / (H : ℝ) := hBh
  have hn1_err : (n ⟨1, Nat.lt_succ_of_le hh_ge⟩ : ℝ) * Real.log 2 ≤ 3 * (s : ℝ) / (H : ℝ) := by
    have h1 : n ⟨1, Nat.lt_succ_of_le hh_ge⟩ ≤ S_r := by
      have h0mem : 0 ∈ range r := mem_range.mpr (by omega)
      have hle := single_le_sum (f := fun i => nPrefix (i + 1)) (fun _ _ => Nat.zero_le _) h0mem
      have heq : n ⟨1, Nat.lt_succ_of_le hh_ge⟩ = nPrefix 1 := by
        dsimp only [n]; rw [ite_eq_left (by omega : 1 ≤ r)]
      rw [heq]; exact hle
    have h2 : (n ⟨1, Nat.lt_succ_of_le hh_ge⟩ : ℝ) ≤ 3 * (s : ℝ) / (H : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (Nat.mul_le_mul_right H (h1.trans hS_r_le)).trans (Nat.div_mul_le_self (3 * s) H)
    have hlog2 := log_two_lt_one
    nlinarith only [h2, hlog2, log_two_pos, show (0 : ℝ) ≤ 3 * (s : ℝ) / (H : ℝ) by positivity]
  -- Algebraic rearrangement of `hlog_main`
  have hlog_expand :
      ∑ i : Fin h, ((n i.succ : ℝ) *
        (Real.log 2 + 2 * Real.log (1 - 1 / (H_min : ℝ)) +
          Real.log (n i.castSucc : ℝ) + Real.log (QPool i : ℝ) - Real.log (n i.succ : ℝ) + 1) -
        Real.log (n i.succ : ℝ) - 1) =
      ((s : ℝ) - (A : ℝ)) * (Real.log (s : ℝ) + Real.log 2 + 1 + 2 * Real.log (1 - 1 / (H_min : ℝ))) -
      (∑ i : Fin h, (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ))) -
      (∑ i : Fin h, (Real.log (n i.succ : ℝ) + 1)) := by
    have hpt : ∀ i : Fin h,
        ((n i.succ : ℝ) *
          (Real.log 2 + 2 * Real.log (1 - 1 / (H_min : ℝ)) +
            Real.log (n i.castSucc : ℝ) + Real.log (QPool i : ℝ) - Real.log (n i.succ : ℝ) + 1) -
          Real.log (n i.succ : ℝ) - 1) =
        (n i.succ : ℝ) * (Real.log (s : ℝ) + Real.log 2 + 1 + 2 * Real.log (1 - 1 / (H_min : ℝ))) -
        (n i.succ : ℝ) * (Real.log (s : ℝ) - Real.log (n i.castSucc : ℝ) - Real.log (QPool i : ℝ) + Real.log (n i.succ : ℝ)) -
        (Real.log (n i.succ : ℝ) + 1) := fun i => by ring
    rw [sum_congr rfl fun i _ => hpt i, sum_sub_distrib, sum_sub_distrib, ← sum_mul, hsum_n_succ]
  -- Finally, bound all `o(s)` error terms by `ε * s`!
  have hclH_div_H : (Nat.clog 2 H : ℝ) / (H : ℝ) ≤ 1 / (Nat.clog 2 H : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (Nat.clog 2 H) ^ 2 ≤ H := by
      have h1 : 2 ^ (Nat.clog 2 H - 1) < H := pow_pred_clog_lt (by omega)
      have h2 : (Nat.clog 2 H) ^ 2 ≤ 2 ^ (Nat.clog 2 H - 1) := by
        have hk : 19 ≤ Nat.clog 2 H - 1 := by omega
        have h3 := pow_two_ge_pow_four (Nat.clog 2 H - 1) (by omega)
        have hle2 : Nat.clog 2 H ≤ 2 * (Nat.clog 2 H - 1) := by omega
        have hpow : (Nat.clog 2 H) ^ 2 ≤ (Nat.clog 2 H - 1) ^ 4 := by
          calc (Nat.clog 2 H) ^ 2 ≤ (2 * (Nat.clog 2 H - 1)) ^ 2 := Nat.pow_le_pow_left hle2 2
            _ = 4 * (Nat.clog 2 H - 1) ^ 2 := by ring
            _ ≤ (Nat.clog 2 H - 1) ^ 2 * (Nat.clog 2 H - 1) ^ 2 := Nat.mul_le_mul_right _ (by nlinarith only [hk])
            _ = (Nat.clog 2 H - 1) ^ 4 := by ring
        omega
      omega
    have hsq_r : ((Nat.clog 2 H : ℝ) ^ 2) ≤ (H : ℝ) := by exact_mod_cast hsq
    nlinarith only [hsq_r]
  have hNeps_inv : 1 / (N_eps : ℝ) < ε / 1000000 := by
    have hNp : (0 : ℝ) < N_eps := lt_trans (by positivity) hN_eps
    rw [div_lt_div_iff₀ hNp (by norm_num)]
    have h1 := (div_lt_iff₀ hε).mp hN_eps
    linarith only [h1]
  have hinv_clH : 1 / (Nat.clog 2 H : ℝ) ≤ 1 / (N_eps : ℝ) := by
    have h1 : (N_eps : ℝ) ≤ (Nat.clog 2 H : ℝ) := by exact_mod_cast le_trans (le_max_right 20 N_eps) hH_clog_ge
    have hNp : (0 : ℝ) < N_eps := lt_trans (by positivity) hN_eps
    exact one_div_le_one_div_of_le hNp h1
  have hinv_H : 1 / (H : ℝ) ≤ 1 / (N_eps : ℝ) := by
    have h1 : (N_eps : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : N_eps ≤ H)
    have hNp : (0 : ℝ) < N_eps := lt_trans (by positivity) hN_eps
    exact one_div_le_one_div_of_le hNp h1
  have hinv_Hm : 1 / (H_min : ℝ) ≤ 1 / (N_eps : ℝ) := by
    have h1 : (N_eps : ℝ) ≤ (H_min : ℝ) := by exact_mod_cast le_trans (le_max_right 100 N_eps) (le_max_left _ _)
    have hNp : (0 : ℝ) < N_eps := lt_trans (by positivity) hN_eps
    exact one_div_le_one_div_of_le hNp h1
  have hA_r_le : (A : ℝ) ≤ (s : ℝ) / (H : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.le_div_iff_mul_le (by omega)).mp hA_le_sH
  have hlog1m_mul : ((s : ℝ) - (A : ℝ)) * (2 * Real.log (1 - 1 / (H_min : ℝ))) ≥ -4 * (s : ℝ) / (H_min : ℝ) := by
    have hsA_nn : (0 : ℝ) ≤ (s : ℝ) - (A : ℝ) := by
      have : A ≤ s := by omega
      have hAr : (A : ℝ) ≤ (s : ℝ) := by exact_mod_cast this
      linarith only [hAr]
    have h1 : -4 / (H_min : ℝ) ≤ 2 * Real.log (1 - 1 / (H_min : ℝ)) := by
      linarith only [hlog_1m, show 2 * (-2 / (H_min : ℝ)) = -4 / (H_min : ℝ) by ring]
    have h2 : ((s : ℝ) - (A : ℝ)) * (-4 / (H_min : ℝ)) ≤ ((s : ℝ) - (A : ℝ)) * (2 * Real.log (1 - 1 / (H_min : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 hsA_nn
    have h3 : (s : ℝ) * (-4 / (H_min : ℝ)) ≤ ((s : ℝ) - (A : ℝ)) * (-4 / (H_min : ℝ)) := by
      have hpos : 0 ≤ (A : ℝ) * (4 / (H_min : ℝ)) := by positivity
      linarith only [hpos, show (s : ℝ) * (-4 / (H_min : ℝ)) + (A : ℝ) * (4 / (H_min : ℝ)) =
        ((s : ℝ) - (A : ℝ)) * (-4 / (H_min : ℝ)) by ring]
    linarith only [h2, h3, show (s : ℝ) * (-4 / (H_min : ℝ)) = -4 * (s : ℝ) / (H_min : ℝ) by ring]
  have herr_sum :
      10000 * (s : ℝ) / (Nat.clog 2 H : ℝ) +
      40000 * (s : ℝ) * ((Nat.clog 2 H : ℝ) / (H : ℝ)) +
      12 * (s : ℝ) / (H : ℝ) +
      (A : ℝ) * (Real.log (s : ℝ) + Real.log 2) +
      (A : ℝ) +
      4 * (s : ℝ) / (H_min : ℝ) +
      (s : ℝ) / (H : ℝ) +
      3 * (s : ℝ) / (H : ℝ) ≤ ε * (s : ℝ) := by
    have h1 : 10000 * (s : ℝ) / (Nat.clog 2 H : ℝ) ≤ 10000 * (s : ℝ) * (1 / (N_eps : ℝ)) := by
      rw [div_eq_mul_one_div]; gcongr
    have h2 : 40000 * (s : ℝ) * ((Nat.clog 2 H : ℝ) / (H : ℝ)) ≤ 40000 * (s : ℝ) * (1 / (N_eps : ℝ)) :=
      mul_le_mul_of_nonneg_left (hclH_div_H.trans hinv_clH) (by positivity)
    have h3 : 12 * (s : ℝ) / (H : ℝ) ≤ 12 * (s : ℝ) * (1 / (N_eps : ℝ)) := by
      rw [div_eq_mul_one_div]; gcongr
    have h4 : (A : ℝ) * (Real.log (s : ℝ) + Real.log 2) ≤ 2 * (s : ℝ) * (1 / (N_eps : ℝ)) := by
      refine hA_logs.trans ?_; rw [div_eq_mul_one_div]; gcongr
    have h5 : (A : ℝ) ≤ (s : ℝ) * (1 / (N_eps : ℝ)) := by
      refine hA_r_le.trans ?_; rw [div_eq_mul_one_div]; gcongr
    have h6 : 4 * (s : ℝ) / (H_min : ℝ) ≤ 4 * (s : ℝ) * (1 / (N_eps : ℝ)) := by
      rw [div_eq_mul_one_div]; gcongr
    have h7 : (s : ℝ) / (H : ℝ) ≤ (s : ℝ) * (1 / (N_eps : ℝ)) := by
      rw [div_eq_mul_one_div]; gcongr
    have h8 : 3 * (s : ℝ) / (H : ℝ) ≤ 3 * (s : ℝ) * (1 / (N_eps : ℝ)) := by
      rw [div_eq_mul_one_div]; gcongr
    have h9 : 50023 * (s : ℝ) * (1 / (N_eps : ℝ)) ≤ ε * (s : ℝ) := by
      have : 50023 * (1 / (N_eps : ℝ)) ≤ ε := by linarith only [hNeps_inv, hε]
      nlinarith only [this, show (0 : ℝ) ≤ (s : ℝ) by positivity]
    linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  rw [hlog_expand] at hlog_main
  have hexp :
      ((s : ℝ) - (A : ℝ)) * (Real.log (s : ℝ) + Real.log 2 + 1 + 2 * Real.log (1 - 1 / (H_min : ℝ))) =
      (s : ℝ) * Real.log (s : ℝ) + (s : ℝ) * Real.log 2 + (s : ℝ) -
      (A : ℝ) * (Real.log (s : ℝ) + Real.log 2) - (A : ℝ) +
      ((s : ℝ) - (A : ℝ)) * (2 * Real.log (1 - 1 / (H_min : ℝ))) := by ring
  linarith only [hlog_main, hexp, htotal_def, hstirl_err, hn1_err, hlog1m_mul, herr_sum,
    show -4 * (s : ℝ) / (H_min : ℝ) = -(4 * (s : ℝ) / (H_min : ℝ)) by ring]

/-! ## Section 5: Theorem 10 Encoding Gap, Lossless Obstruction, and Fibre Lower Bound -/

/-- Fibre-counting bound for any encoding `enc` of a finite family `F` into `Table U`. -/
theorem cheap_unordered_le {α U : Type} [Fintype U] (F : Finset α)
    (enc : α → Table U) (t : ℕ) (L : ℝ)
    (hfib : ∀ g : Table U, ((F.filter fun T => enc T = g).card : ℝ) ≤ L) :
    ((F.filter fun T => Fits {enc T} t).card : ℝ) ≤
      ((univ.filter fun g : Table U => Fits {g} t).card : ℝ) * L := by
  let W := F.filter fun T => Fits {enc T} t
  let A := univ.filter fun g : Table U => Fits {g} t
  have hsub : W ⊆ A.biUnion fun g => F.filter fun T => enc T = g := by
    intro T hT
    obtain ⟨hTF, hfit⟩ := mem_filter.mp hT
    exact mem_biUnion.mpr ⟨enc T, mem_filter.mpr ⟨mem_univ _, hfit⟩, mem_filter.mpr ⟨hTF, rfl⟩⟩
  have hcard : (W.card : ℝ) ≤ ∑ g ∈ A, ((F.filter fun T => enc T = g).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  calc (W.card : ℝ) ≤ ∑ g ∈ A, ((F.filter fun T => enc T = g).card : ℝ) := hcard
    _ ≤ ∑ _g ∈ A, L := sum_le_sum fun g _ => hfib g
    _ = (A.card : ℝ) * L := by simp [sum_const, nsmul_eq_mul]

/-- Theorem 10 (unordered encoding tail `<unordered-tail>`):
    For fixed `c : ℝ`, `ρ ≥ 0`, and `ε > 0`, there exist `δ > 0` and `S₀ : ℕ` such that for every
    `s ≥ S₀`, the monotone all-gates family `F` of size `s` on `d = d₀ + 2 ≤ (1 + ε) log₂(log₂ s)` inputs
    satisfies: for ANY input type `U` with `u = Fintype.card U + 1 ≤ δ * s`, ANY encoding
    `enc : Finset (Table (Fin (d₀ + 1))) → Table U`, and ANY fibre bound `L ≤ exp (ρ s + δ s)`,
    at budget `t = ⌊s + c s / log s⌋₊`,
    `#{T ∈ F | Fits {enc T} t} / |F| ≤ exp (-(1 - log 2 - c - ρ) s + ε s)`. -/
theorem theorem10_unordered_tail {c ρ ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (S₀ : ℕ), 0 < δ ∧ ∀ s : ℕ, S₀ ≤ s →
      ∃ (d₀ : ℕ) (F : Finset (Finset (Table (Fin (d₀ + 1))))),
        F.Nonempty ∧
        (∀ T ∈ F, AllGatesSet T s ∧ ∀ f ∈ T, MonotoneTable f) ∧
        ((d₀ + 2 : ℕ) : ℝ) ≤ (1 + ε) * (Real.log (Real.log (s : ℝ) / Real.log 2) / Real.log 2) ∧
        (s : ℝ) * Real.log (s : ℝ) + (s : ℝ) * Real.log 2 - (ε / 4) * (s : ℝ) ≤ Real.log (F.card : ℝ) ∧
        ∀ (U : Type) [Fintype U]
          (enc : Finset (Table (Fin (d₀ + 1))) → Table U) (L : ℝ),
          ((Fintype.card U + 1 : ℕ) : ℝ) ≤ δ * (s : ℝ) →
          (∀ g : Table U, ((F.filter fun T => enc T = g).card : ℝ) ≤ L) →
          L ≤ Real.exp (ρ * (s : ℝ) + δ * (s : ℝ)) →
          let t := Nat.floor ((s : ℝ) + c * (s : ℝ) / Real.log (s : ℝ))
          ((F.filter fun T => Fits {enc T} t).card : ℝ) / (F.card : ℝ) ≤
            Real.exp (-(1 - Real.log 2 - c - ρ) * (s : ℝ) + ε * (s : ℝ)) := by
  -- Choose `δ > 0` small enough that `δ * (1 + log(2 / δ)) + δ < ε / 4`!
  -- Specifically, since `log(2 / δ) ≤ 2 / √δ`, take `δ = min (ε / 32) ((ε / 64)^2)`?
  -- Even simpler: `x * (1 + log (3 / x)) ≤ 2 * √(3 * x)` for `0 < x ≤ 1`,
  -- because `log y ≤ y^(1/2)`? Even simpler: `log y ≤ 2 * √y` (since `log(√y) ≤ √y - 1 < √y`, so `log y = 2 log(√y) ≤ 2 √y`!)
  -- So `x * (1 + log (3 / x)) ≤ x + 2 * √(3 * x) ≤ 5 * √x` for `0 < x ≤ 1`!
  -- Taking `δ = min (1 / 4) (min (ε / 16) ((ε / 40) ^ 2))` gives `δ * (1 + log (3 / δ)) ≤ 5 * (ε / 40) = ε / 8`!
  let δ := min (1 / 4 : ℝ) (min (ε / 32) ((ε / 64) ^ 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_eps32 : δ ≤ ε / 32 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_sq : δ ≤ (ε / 64) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨S₁, hS₁⟩ := theorem10_lower_entropy (ε := ε / 4) (by positivity)
  obtain ⟨K_big, hK_big⟩ := exists_nat_gt (max (max (1000 / ε) (64 * |c| / ε + 10 * |c| + 10)) (10 * ε + 100))
  let S₀ := max S₁ (max (2 ^ K_big) (K_big ^ 2 + 100))
  refine ⟨δ, S₀, hδ_pos, fun s hs => ?_⟩
  have hs_S1 : S₁ ≤ s := le_trans (le_max_left _ _) hs
  obtain ⟨d₀, F, hF_all, hd_bound, hF_log⟩ := hS₁ s hs_S1
  have hs_ge_2K : 2 ^ K_big ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs)
  have hs_ge_K2 : K_big ^ 2 + 100 ≤ s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs)
  have hK_gt_100 : (100 : ℝ) < (K_big : ℝ) := by
    have : 10 * ε + 100 < (K_big : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK_big
    linarith
  have hK_gt_10eps : 10 * ε < (K_big : ℝ) := by
    have : 10 * ε + 100 < (K_big : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK_big
    linarith
  have hK_gt_eps : 1000 / ε < (K_big : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hK_big
  have hK_gt_c : 64 * |c| / ε + 10 * |c| + 10 < (K_big : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hK_big
  have hs_pos : (0 : ℝ) < s := by
    have : 100 ≤ s := by omega
    positivity
  have hlogs_ge : (K_big : ℝ) * Real.log 2 ≤ Real.log (s : ℝ) := by
    have h1 : (2 : ℝ) ^ K_big ≤ (s : ℝ) := by exact_mod_cast hs_ge_2K
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    -- `Real.log 2 ≥ 1 / 2` since `Real.exp (1/2) < 2`, i.e., `Real.exp 1 < 4`!
    -- Wait: `1 - 1/2 = 1/2`, and `Real.log (1/2) ≤ 1/2 - 1 = -1/2`, so `Real.log 2 = -Real.log (1/2) ≥ 1/2`!!
    have h1 : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    linarith
  have hlogs_ge_halfK : (K_big : ℝ) / 2 ≤ Real.log (s : ℝ) := by nlinarith
  have hlogs_pos : (0 : ℝ) < Real.log (s : ℝ) := by linarith
  have hF_nonempty : F.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, card_empty, Nat.cast_zero, Real.log_zero] at hF_log
    have h1 : ε / 4 < Real.log (s : ℝ) := by linarith
    have h2 : 0 < (s : ℝ) * (Real.log (s : ℝ) + Real.log 2 - ε / 4) :=
      mul_pos hs_pos (by linarith [log_two_pos])
    linarith
  refine ⟨d₀, F, hF_nonempty, hF_all, ?_, hF_log, ?_⟩
  · -- `hd_bound` with `ε / 4 ≤ ε`
    have hloglog_nn : 0 ≤ Real.log (Real.log (s : ℝ) / Real.log 2) / Real.log 2 := by
      have h1 : (1 : ℝ) ≤ Real.log (s : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ log_two_pos]; linarith [log_two_lt_one]
      exact div_nonneg (Real.log_nonneg h1) log_two_pos.le
    nlinarith
  · intro U _ enc L hu_le hfib hL_le t
    -- Case 1: if no `T ∈ F` fits in `t` gates, LHS = 0 ≤ RHS!
    by_cases hzero : (F.filter fun T => Fits {enc T} t).card = 0
    · rw [hzero, Nat.cast_zero, zero_div]; positivity
    -- Otherwise `1 ≤ t`? Wait: if `t = 0`, we still have `t ≥ 1` since `c / log s ≥ -1/2`!
    have hK_gt_c0 : 10 * |c| + 10 < (K_big : ℝ) := by
      have : (0 : ℝ) ≤ 64 * |c| / ε := by positivity
      linarith only [hK_gt_c, this]
    have ht_ge_half : (s : ℝ) / 2 ≤ (t : ℝ) := by
      have hc_div : -((s : ℝ) / 4) ≤ c * (s : ℝ) / Real.log (s : ℝ) := by
        have h1 : |c| / Real.log (s : ℝ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hlogs_pos (by norm_num)]
          linarith only [hK_gt_c0, hlogs_ge_halfK, abs_nonneg c]
        have h2 : -(1 / 4 : ℝ) ≤ c / Real.log (s : ℝ) := by
          have := neg_abs_le c
          have hdiv : -(|c| / Real.log (s : ℝ)) ≤ c / Real.log (s : ℝ) := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right this hlogs_pos.le
          linarith only [h1, hdiv]
        calc -((s : ℝ) / 4) = -(1 / 4 : ℝ) * (s : ℝ) := by ring
          _ ≤ (c / Real.log (s : ℝ)) * (s : ℝ) := mul_le_mul_of_nonneg_right h2 hs_pos.le
          _ = c * (s : ℝ) / Real.log (s : ℝ) := by ring
      have hfl : (s : ℝ) + c * (s : ℝ) / Real.log (s : ℝ) - 1 < (t : ℝ) :=
        Nat.sub_one_lt_floor _
      have hs4 : (4 : ℝ) ≤ s := by
        have : 100 ≤ s := by omega
        exact_mod_cast (by omega : 4 ≤ s)
      linarith only [hc_div, hfl, hs4]
    have ht1 : 1 ≤ t := by
      have : (1 : ℝ) ≤ (t : ℝ) := by
        have hs100 : (100 : ℝ) ≤ s := by exact_mod_cast (by omega : 100 ≤ s)
        linarith only [ht_ge_half, hs100]
      exact_mod_cast this
    have ht_le_real : (t : ℝ) ≤ (s : ℝ) + c * (s : ℝ) / Real.log (s : ℝ) :=
      Nat.floor_le (by
        have hfl : (s : ℝ) + c * (s : ℝ) / Real.log (s : ℝ) - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
        have : (0 : ℝ) ≤ (t : ℝ) := by positivity
        have hs100 : (100 : ℝ) ≤ s := by exact_mod_cast (by omega : 100 ≤ s)
        have h1 : |c| / Real.log (s : ℝ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hlogs_pos (by norm_num)]
          linarith only [hK_gt_c0, hlogs_ge_halfK, abs_nonneg c]
        have h2 : -(1 / 4 : ℝ) ≤ c / Real.log (s : ℝ) := by
          have hdiv : -(|c| / Real.log (s : ℝ)) ≤ c / Real.log (s : ℝ) := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le c) hlogs_pos.le
          linarith only [h1, hdiv]
        have h3 : -((s : ℝ) / 4) ≤ c * (s : ℝ) / Real.log (s : ℝ) := by
          calc -((s : ℝ) / 4) = -(1 / 4 : ℝ) * (s : ℝ) := by ring
            _ ≤ (c / Real.log (s : ℝ)) * (s : ℝ) := mul_le_mul_of_nonneg_right h2 hs_pos.le
            _ = c * (s : ℝ) / Real.log (s : ℝ) := by ring
        linarith only [h3, hs100])
    have ht_le_2s : (t : ℝ) ≤ 2 * (s : ℝ) := by
      have h1 : |c| / Real.log (s : ℝ) ≤ 1 := by
        rw [div_le_one hlogs_pos]; linarith only [hK_gt_c0, hlogs_ge_halfK, abs_nonneg c]
      have h2 : c / Real.log (s : ℝ) ≤ 1 := (div_le_div_of_nonneg_right (le_abs_self c) hlogs_pos.le).trans h1
      have h3 : c * (s : ℝ) / Real.log (s : ℝ) ≤ (s : ℝ) := by
        calc c * (s : ℝ) / Real.log (s : ℝ) = (c / Real.log (s : ℝ)) * (s : ℝ) := by ring
          _ ≤ 1 * (s : ℝ) := mul_le_mul_of_nonneg_right h2 hs_pos.le
          _ = (s : ℝ) := one_mul _
      linarith only [ht_le_real, h3]
    -- Apply `cheap_unordered_le` and `scalar_count_log`!
    have hcheap := cheap_unordered_le F enc t L hfib
    have hscal := scalar_count_log (U := U) ht1
    -- Bound the fraction via `Real.log`
    have hW_pos : (0 : ℝ) < (F.filter fun T => Fits {enc T} t).card := by
      exact_mod_cast Nat.pos_of_ne_zero hzero
    have hF_pos : (0 : ℝ) < F.card := by exact_mod_cast hF_nonempty.card_pos
    have hA_pos : (0 : ℝ) < (univ.filter fun g : Table U => Fits {g} t).card := by
      have hne : (univ.filter fun g : Table U => Fits {g} t).Nonempty :=
        ⟨guard U, mem_filter.mpr ⟨mem_univ _, [], .nil, Nat.zero_le t,
          fun g hg => by rw [mem_singleton.mp hg]; exact Or.inl (Or.inl rfl)⟩⟩
      exact_mod_cast hne.card_pos
    have hL_pos : (0 : ℝ) < L := by
      have : (0 : ℝ) < ((univ.filter fun g : Table U => Fits {g} t).card : ℝ) * L :=
        lt_of_lt_of_le hW_pos hcheap
      exact pos_of_mul_pos_right this hA_pos.le
    rw [← Real.log_le_iff_le_exp (div_pos hW_pos hF_pos), Real.log_div hW_pos.ne' hF_pos.ne']
    have hlog_W : Real.log ((F.filter fun T => Fits {enc T} t).card : ℝ) ≤
        Real.log ((univ.filter fun g : Table U => Fits {g} t).card : ℝ) + Real.log L := by
      rw [← Real.log_mul hA_pos.ne' hL_pos.ne']
      exact Real.log_le_log hW_pos hcheap
    have hlog_L : Real.log L ≤ ρ * (s : ℝ) + δ * (s : ℝ) :=
      (Real.log_le_log hL_pos hL_le).trans (by rw [Real.log_exp])
    -- Key term: `t * log t + (log 4 - 1) * t ≤ s * log s + (log 4 - 1 + c) * s + (ε / 4) * s`
    have htlogt : (t : ℝ) * Real.log (t : ℝ) + (Real.log 4 - 1) * (t : ℝ) ≤
        (s : ℝ) * Real.log (s : ℝ) + (Real.log 4 - 1 + c) * (s : ℝ) + (ε / 4) * (s : ℝ) := by
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      -- `log t ≤ log s + (t - s) / s` (since `log(t/s) ≤ t/s - 1`)
      have hlogt_le : Real.log (t : ℝ) ≤ Real.log (s : ℝ) + ((t : ℝ) - (s : ℝ)) / (s : ℝ) := by
        have h1 : Real.log ((t : ℝ) / (s : ℝ)) ≤ (t : ℝ) / (s : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) hs_pos.ne'] at h1
        have h2 : (t : ℝ) / (s : ℝ) - 1 = ((t : ℝ) - (s : ℝ)) / (s : ℝ) := by field_simp
        linarith
      -- So `t * log t ≤ t * log s + t * (t - s) / s = s * log s + (t - s) * log s + (t - s) + (t - s)^2 / s`
      have hdiff_abs : |(t : ℝ) - (s : ℝ)| ≤ (|c| + 1) * (s : ℝ) / Real.log (s : ℝ) := by
        have hfl : (s : ℝ) + c * (s : ℝ) / Real.log (s : ℝ) - 1 ≤ (t : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
        rw [abs_le]
        have h1 : (1 : ℝ) ≤ (s : ℝ) / Real.log (s : ℝ) := by
          rw [le_div_iff₀ hlogs_pos, one_mul]
          linarith [Real.log_le_sub_one_of_pos hs_pos]
        have hc_le : c * (s : ℝ) / Real.log (s : ℝ) ≤ |c| * (s : ℝ) / Real.log (s : ℝ) := by
          gcongr; exact le_abs_self c
        have hneg_c : -(|c| * (s : ℝ) / Real.log (s : ℝ)) ≤ c * (s : ℝ) / Real.log (s : ℝ) := by
          have := neg_abs_le c
          have : (-|c|) * (s : ℝ) / Real.log (s : ℝ) ≤ c * (s : ℝ) / Real.log (s : ℝ) := by gcongr
          linarith [show (-|c|) * (s : ℝ) / Real.log (s : ℝ) = -(|c| * (s : ℝ) / Real.log (s : ℝ)) by ring]
        constructor
        · have : -((|c| + 1) * (s : ℝ) / Real.log (s : ℝ)) = -(|c| * (s : ℝ) / Real.log (s : ℝ)) - (s : ℝ) / Real.log (s : ℝ) := by ring
          linarith
        · have : (|c| + 1) * (s : ℝ) / Real.log (s : ℝ) = |c| * (s : ℝ) / Real.log (s : ℝ) + (s : ℝ) / Real.log (s : ℝ) := by ring
          linarith
      have hts_logs : ((t : ℝ) - (s : ℝ)) * Real.log (s : ℝ) ≤ c * (s : ℝ) := by
        have : (t : ℝ) - (s : ℝ) ≤ c * (s : ℝ) / Real.log (s : ℝ) := by linarith
        calc ((t : ℝ) - (s : ℝ)) * Real.log (s : ℝ)
            ≤ (c * (s : ℝ) / Real.log (s : ℝ)) * Real.log (s : ℝ) :=
              mul_le_mul_of_nonneg_right this hlogs_pos.le
          _ = c * (s : ℝ) := div_mul_cancel₀ _ hlogs_pos.ne'
      have hts_sq : ((t : ℝ) - (s : ℝ)) ^ 2 / (s : ℝ) ≤ (ε / 16) * (s : ℝ) := by
        have h1 : ((t : ℝ) - (s : ℝ)) ^ 2 ≤ ((|c| + 1) * (s : ℝ) / Real.log (s : ℝ)) ^ 2 := by
          rw [← sq_abs ((t : ℝ) - (s : ℝ))]
          exact sq_le_sq' (by linarith [abs_nonneg ((t : ℝ) - (s : ℝ)), show (0 : ℝ) ≤ (|c| + 1) * (s : ℝ) / Real.log (s : ℝ) by positivity]) hdiff_abs
        have h2 : ((|c| + 1) / Real.log (s : ℝ)) ^ 2 ≤ ε / 16 := by
          have ha : (|c| + 1) / Real.log (s : ℝ) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ hlogs_pos (by norm_num)]
            linarith only [hK_gt_c0, hlogs_ge_halfK, abs_nonneg c]
          have hb : (|c| + 1) / Real.log (s : ℝ) ≤ ε / 4 := by
            rw [div_le_div_iff₀ hlogs_pos (by norm_num)]
            have h2' : 1000 < (K_big : ℝ) * ε := (div_lt_iff₀ hε).mp hK_gt_eps
            have h3' : 64 * |c| < (K_big : ℝ) * ε := by
              have : 64 * |c| / ε < (K_big : ℝ) := by linarith only [hK_gt_c, abs_nonneg c]
              exact (div_lt_iff₀ hε).mp this
            have h4' : ε * ((K_big : ℝ) / 2) ≤ ε * Real.log (s : ℝ) :=
              mul_le_mul_of_nonneg_left hlogs_ge_halfK hε.le
            linarith only [h2', h3', h4', abs_nonneg c]
          calc ((|c| + 1) / Real.log (s : ℝ)) ^ 2
              = ((|c| + 1) / Real.log (s : ℝ)) * ((|c| + 1) / Real.log (s : ℝ)) := sq _
            _ ≤ (1 / 4) * (ε / 4) := mul_le_mul ha hb (by positivity) (by norm_num)
            _ = ε / 16 := by ring
        calc ((t : ℝ) - (s : ℝ)) ^ 2 / (s : ℝ)
            ≤ ((|c| + 1) * (s : ℝ) / Real.log (s : ℝ)) ^ 2 / (s : ℝ) := div_le_div_of_nonneg_right h1 hs_pos.le
          _ = ((|c| + 1) / Real.log (s : ℝ)) ^ 2 * (s : ℝ) := by field_simp
          _ ≤ (ε / 16) * (s : ℝ) := mul_le_mul_of_nonneg_right h2 hs_pos.le
      have hts_lin : |(t : ℝ) - (s : ℝ)| * 2 ≤ (ε / 8) * (s : ℝ) := by
        have h1 : 2 * (|c| + 1) / Real.log (s : ℝ) ≤ ε / 8 := by
          rw [div_le_div_iff₀ hlogs_pos (by norm_num)]
          have h2' : 1000 < (K_big : ℝ) * ε := (div_lt_iff₀ hε).mp hK_gt_eps
          have h3' : 64 * |c| < (K_big : ℝ) * ε := by
            have : 64 * |c| / ε < (K_big : ℝ) := by linarith only [hK_gt_c, abs_nonneg c]
            exact (div_lt_iff₀ hε).mp this
          have h4' : ε * ((K_big : ℝ) / 2) ≤ ε * Real.log (s : ℝ) :=
            mul_le_mul_of_nonneg_left hlogs_ge_halfK hε.le
          linarith only [h2', h3', h4', abs_nonneg c]
        calc |(t : ℝ) - (s : ℝ)| * 2
            ≤ ((|c| + 1) * (s : ℝ) / Real.log (s : ℝ)) * 2 := mul_le_mul_of_nonneg_right hdiff_abs (by norm_num)
          _ = (2 * (|c| + 1) / Real.log (s : ℝ)) * (s : ℝ) := by ring
          _ ≤ (ε / 8) * (s : ℝ) := mul_le_mul_of_nonneg_right h1 hs_pos.le
      have hlin_bound : (Real.log 4) * ((t : ℝ) - (s : ℝ)) ≤ |(t : ℝ) - (s : ℝ)| * 2 := by
        have hlog4_le : Real.log 4 ≤ 2 := by linarith only [hlog4, log_two_lt_one]
        have hlog4_nn : 0 ≤ Real.log 4 := by linarith only [hlog4, log_two_pos]
        calc Real.log 4 * ((t : ℝ) - (s : ℝ))
            ≤ Real.log 4 * |(t : ℝ) - (s : ℝ)| := mul_le_mul_of_nonneg_left (le_abs_self _) hlog4_nn
          _ ≤ 2 * |(t : ℝ) - (s : ℝ)| := mul_le_mul_of_nonneg_right hlog4_le (abs_nonneg _)
          _ = |(t : ℝ) - (s : ℝ)| * 2 := mul_comm _ _
      have ht_expand : (t : ℝ) * (Real.log (s : ℝ) + ((t : ℝ) - (s : ℝ)) / (s : ℝ)) =
          (s : ℝ) * Real.log (s : ℝ) + ((t : ℝ) - (s : ℝ)) * Real.log (s : ℝ) +
          ((t : ℝ) - (s : ℝ)) + ((t : ℝ) - (s : ℝ)) ^ 2 / (s : ℝ) := by
        field_simp; ring
      have ht_mul := mul_le_mul_of_nonneg_left hlogt_le (by positivity : (0 : ℝ) ≤ t)
      have hεs_nn : 0 ≤ ε * (s : ℝ) := mul_nonneg hε.le hs_pos.le
      linarith only [ht_mul, ht_expand, hts_logs, hts_sq, hts_lin, hlin_bound, hεs_nn]
    -- Bound the `u` and lower-order terms in `scalar_count_log` by `(ε / 4) * s`!
    let u := Fintype.card U + 1
    have hu_pos : (0 : ℝ) < u := by positivity
    have hu_le_s : (u : ℝ) ≤ (s : ℝ) :=
      hu_le.trans (by nlinarith only [hδ_le_quarter, hs_pos])
    have hlog_sqrt : ∀ y : ℝ, 0 < y → Real.log y ≤ 2 * Real.sqrt y := by
      intro y hy
      have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
      have h2 : Real.log y = 2 * Real.log (Real.sqrt y) := by
        have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy.le
        conv_lhs => rw [← hsq, Real.log_pow]
        push_cast; rfl
      linarith only [h1, h2]
    have hu_term : (u : ℝ) * (1 + Real.log (((t : ℝ) + u) / u)) ≤ (ε / 8) * (s : ℝ) := by
      have htu : ((t : ℝ) + u) / (u : ℝ) ≤ 3 * (s : ℝ) / (u : ℝ) := by
        gcongr; linarith only [ht_le_2s, hu_le_s]
      have h1 : 1 + Real.log (((t : ℝ) + u) / (u : ℝ)) ≤ 1 + 2 * Real.sqrt (3 * (s : ℝ) / (u : ℝ)) := by
        have h1' := (Real.log_le_log (by positivity) htu).trans (hlog_sqrt _ (by positivity))
        linarith only [h1']
      have h2 : (u : ℝ) * (1 + 2 * Real.sqrt (3 * (s : ℝ) / (u : ℝ))) =
          (u : ℝ) + 2 * Real.sqrt (3 * (u : ℝ) * (s : ℝ)) := by
        have hsq : (u : ℝ) * Real.sqrt (3 * (s : ℝ) / (u : ℝ)) = Real.sqrt (3 * (u : ℝ) * (s : ℝ)) := by
          conv_lhs => arg 1; rw [← Real.sqrt_sq hu_pos.le]
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; field_simp
        linarith only [hsq]
      have hsqrt_le : Real.sqrt (3 * (u : ℝ) * (s : ℝ)) ≤ 2 * (ε / 64) * (s : ℝ) := by
        have h3u : 3 * (u : ℝ) * (s : ℝ) ≤ (2 * (ε / 64) * (s : ℝ)) ^ 2 := by
          have : 3 * δ ≤ 4 * (ε / 64) ^ 2 := by linarith only [hδ_le_sq, hδ_pos]
          calc 3 * (u : ℝ) * (s : ℝ) ≤ 3 * (δ * (s : ℝ)) * (s : ℝ) := by gcongr
            _ = (3 * δ) * (s : ℝ) ^ 2 := by ring
            _ ≤ (4 * (ε / 64) ^ 2) * (s : ℝ) ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
            _ = (2 * (ε / 64) * (s : ℝ)) ^ 2 := by ring
        calc Real.sqrt (3 * (u : ℝ) * (s : ℝ)) ≤ Real.sqrt ((2 * (ε / 64) * (s : ℝ)) ^ 2) := Real.sqrt_le_sqrt h3u
          _ = 2 * (ε / 64) * (s : ℝ) := Real.sqrt_sq (by positivity)
      have hu_e : (u : ℝ) ≤ (ε / 32) * (s : ℝ) := hu_le.trans (mul_le_mul_of_nonneg_right hδ_le_eps32 hs_pos.le)
      have hεs_nn : 0 ≤ ε * (s : ℝ) := mul_nonneg hε.le hs_pos.le
      calc (u : ℝ) * (1 + Real.log (((t : ℝ) + u) / (u : ℝ)))
          ≤ (u : ℝ) * (1 + 2 * Real.sqrt (3 * (s : ℝ) / (u : ℝ))) := mul_le_mul_of_nonneg_left h1 hu_pos.le
        _ = (u : ℝ) + 2 * Real.sqrt (3 * (u : ℝ) * (s : ℝ)) := h2
        _ ≤ (ε / 32) * (s : ℝ) + 2 * (2 * (ε / 64) * (s : ℝ)) := by linarith only [hu_e, hsqrt_le]
        _ ≤ (ε / 8) * (s : ℝ) := by linarith only [hεs_nn]
    have hlow_term : Real.log (u : ℝ) + Real.log (t : ℝ) + Real.log ((t : ℝ) + 1) + 1 +
        2 * Real.sqrt (2 * (t : ℝ)) ≤ (ε / 8) * (s : ℝ) := by
      have hK_pos : (0 : ℝ) < K_big := by linarith only [hK_gt_100]
      have hsq_s : Real.sqrt (s : ℝ) ≤ (s : ℝ) / (K_big : ℝ) := by
        rw [le_div_iff₀ hK_pos]
        have h1 : (K_big : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast (by omega : K_big ^ 2 ≤ s)
        calc Real.sqrt (s : ℝ) * (K_big : ℝ)
            = Real.sqrt ((s : ℝ) * (K_big : ℝ) ^ 2) := by
              rw [Real.sqrt_mul hs_pos.le, Real.sqrt_sq hK_pos.le]
          _ ≤ Real.sqrt ((s : ℝ) * (s : ℝ)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 hs_pos.le)
          _ = (s : ℝ) := Real.sqrt_mul_self hs_pos.le
      have hs100 : (100 : ℝ) ≤ s := by exact_mod_cast (by omega : 100 ≤ s)
      have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (s : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hs100])
      have hlu : Real.log (u : ℝ) ≤ 2 * Real.sqrt (s : ℝ) :=
        (hlog_sqrt u hu_pos).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_le_s) (by norm_num))
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlt : Real.log (t : ℝ) ≤ 4 * Real.sqrt (s : ℝ) := by
        have h1 : Real.sqrt (t : ℝ) ≤ 2 * Real.sqrt (s : ℝ) := by
          calc Real.sqrt (t : ℝ) ≤ Real.sqrt (4 * (s : ℝ)) := Real.sqrt_le_sqrt (by linarith only [ht_le_2s, hs_pos])
            _ = 2 * Real.sqrt (s : ℝ) := by rw [Real.sqrt_mul (by norm_num), hsqrt4]
        linarith only [hlog_sqrt t (by positivity), h1]
      have hlt1 : Real.log ((t : ℝ) + 1) ≤ 4 * Real.sqrt (s : ℝ) := by
        have h1 : Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt (s : ℝ) := by
          calc Real.sqrt ((t : ℝ) + 1) ≤ Real.sqrt (4 * (s : ℝ)) := Real.sqrt_le_sqrt (by linarith only [ht_le_2s, hs100])
            _ = 2 * Real.sqrt (s : ℝ) := by rw [Real.sqrt_mul (by norm_num), hsqrt4]
        linarith only [hlog_sqrt ((t : ℝ) + 1) (by positivity), h1]
      have h2sq : 2 * Real.sqrt (2 * (t : ℝ)) ≤ 4 * Real.sqrt (s : ℝ) := by
        have h1 : Real.sqrt (2 * (t : ℝ)) ≤ 2 * Real.sqrt (s : ℝ) := by
          calc Real.sqrt (2 * (t : ℝ)) ≤ Real.sqrt (4 * (s : ℝ)) := Real.sqrt_le_sqrt (by linarith only [ht_le_2s])
            _ = 2 * Real.sqrt (s : ℝ) := by rw [Real.sqrt_mul (by norm_num), hsqrt4]
        linarith only [h1]
      have h15 : 15 * ((s : ℝ) / (K_big : ℝ)) ≤ (ε / 8) * (s : ℝ) := by
        have hinv : 15 / (K_big : ℝ) ≤ ε / 8 := by
          rw [div_le_div_iff₀ hK_pos (by norm_num)]
          have h2' : 1000 < (K_big : ℝ) * ε := (div_lt_iff₀ hε).mp hK_gt_eps
          linarith only [h2']
        calc 15 * ((s : ℝ) / (K_big : ℝ)) = (15 / (K_big : ℝ)) * (s : ℝ) := by ring
          _ ≤ (ε / 8) * (s : ℝ) := mul_le_mul_of_nonneg_right hinv hs_pos.le
      linarith only [hlu, hlt, hlt1, h1_le_sq, h2sq, hsq_s, h15]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hδs : δ * (s : ℝ) ≤ (ε / 32) * (s : ℝ) := mul_le_mul_of_nonneg_right hδ_le_eps32 hs_pos.le
    have hεs_nn : 0 ≤ ε * (s : ℝ) := mul_nonneg hε.le hs_pos.le
    have hscal' : Real.log ((univ.filter fun g : Table U => Fits {g} t).card : ℝ) ≤
        (t : ℝ) * Real.log (t : ℝ) + (Real.log 4 - 1) * (t : ℝ) +
        (u : ℝ) * (1 + Real.log (((t : ℝ) + u) / u)) +
        Real.log (u : ℝ) + Real.log (t : ℝ) + Real.log ((t : ℝ) + 1) + 1 + 2 * Real.sqrt (2 * (t : ℝ)) := hscal
    rw [hlog4] at htlogt hscal'
    linarith only [hlog_W, hscal', hlog_L, hF_log, htlogt, hu_term, hlow_term, hδs, hεs_nn]

/-- Theorem 10 (lossless encoding gap):
    For any fixed `c < 1 - log 2`, there exist `δ > 0` and `S₀ : ℕ` such that for every `s ≥ S₀`,
    there is a family `F` of monotone all-gates sets of size `s` on `d ≤ (1 + δ) log₂(log₂ s)` inputs
    such that for ANY input type `U` with `Fintype.card U + 1 ≤ δ * s` and ANY injective encoding
    `enc : Finset (Table (Fin (d₀ + 1))) → Table U` (lossless on `F`), the fraction of `T ∈ F`
    with scalar cost at most `⌊s + c * s / log s⌋₊` is exponentially small: at most `exp (-γ * s)`
    where `γ = (1 - log 2 - c) / 2 > 0`. -/
theorem theorem10_lossless_gap {c : ℝ} (hc : c < 1 - Real.log 2) :
    let γ := (1 - Real.log 2 - c) / 2
    0 < γ ∧
    ∃ (δ : ℝ) (S₀ : ℕ), 0 < δ ∧ ∀ s : ℕ, S₀ ≤ s →
      ∃ (d₀ : ℕ) (F : Finset (Finset (Table (Fin (d₀ + 1))))),
        F.Nonempty ∧
        (∀ T ∈ F, AllGatesSet T s ∧ ∀ f ∈ T, MonotoneTable f) ∧
        ((d₀ + 2 : ℕ) : ℝ) ≤ (1 + γ) * (Real.log (Real.log (s : ℝ) / Real.log 2) / Real.log 2) ∧
        ∀ (U : Type) [Fintype U]
          (enc : Finset (Table (Fin (d₀ + 1))) → Table U),
          ((Fintype.card U + 1 : ℕ) : ℝ) ≤ δ * (s : ℝ) →
          Set.InjOn enc (F : Set (Finset (Table (Fin (d₀ + 1))))) →
          let t := Nat.floor ((s : ℝ) + c * (s : ℝ) / Real.log (s : ℝ))
          ((F.filter fun T => Fits {enc T} t).card : ℝ) / (F.card : ℝ) ≤ Real.exp (-γ * (s : ℝ)) := by
  intro γ
  have hγ : 0 < γ := by simp only [γ]; linarith
  refine ⟨hγ, ?_⟩
  obtain ⟨δ, S₀, hδ, htail⟩ := theorem10_unordered_tail (c := c) (ρ := 0) (ε := γ) hγ
  refine ⟨δ, S₀, hδ, fun s hs => ?_⟩
  obtain ⟨d₀, F, hne, hall, hd, _, hbound⟩ := htail s hs
  refine ⟨d₀, F, hne, hall, hd, fun U _ enc hu hinj => ?_⟩
  intro t
  have hfib : ∀ g : Table U, ((F.filter fun T => enc T = g).card : ℝ) ≤ 1 := by
    intro g
    have h1 : (F.filter fun T => enc T = g).card ≤ 1 := by
      rw [card_le_one]
      intro T₁ hT₁ T₂ hT₂
      exact hinj (mem_filter.mp hT₁).1 (mem_filter.mp hT₂).1
        (((mem_filter.mp hT₁).2).trans ((mem_filter.mp hT₂).2).symm)
    exact_mod_cast h1
  have h1_le : (1 : ℝ) ≤ Real.exp (0 * (s : ℝ) + δ * (s : ℝ)) :=
    Real.one_le_exp (by positivity)
  have hb := hbound U enc 1 hu hfib h1_le
  have hexp_eq : -(1 - Real.log 2 - c - 0) * (s : ℝ) + γ * (s : ℝ) = -γ * (s : ℝ) := by
    simp only [γ]; ring
  simpa only [hexp_eq, t] using hb

/-- Theorem 10 (fibre lower bound at budget `s`):
    For any fixed constant fraction `α > 0` and any `ε > 0`, there exist `δ > 0` and `S₀ : ℕ`
    such that for every `s ≥ S₀`, on the monotone all-gates family `F`, for ANY encoding `enc`
    into `Table U` with `Fintype.card U + 1 ≤ δ * s`, if at least an `α`-fraction of `F` fits
    in scalar budget `s`, then some function `g : Table U` has at least
    `exp ((1 - log 2 - ε) * s)` preimages in `F`. -/
theorem theorem10_fibre_lower {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ (δ : ℝ) (S₀ : ℕ), 0 < δ ∧ ∀ s : ℕ, S₀ ≤ s →
      ∃ (d₀ : ℕ) (F : Finset (Finset (Table (Fin (d₀ + 1))))),
        F.Nonempty ∧
        (∀ T ∈ F, AllGatesSet T s ∧ ∀ f ∈ T, MonotoneTable f) ∧
        ∀ (U : Type) [Fintype U]
          (enc : Finset (Table (Fin (d₀ + 1))) → Table U),
          ((Fintype.card U + 1 : ℕ) : ℝ) ≤ δ * (s : ℝ) →
          α * (F.card : ℝ) ≤ ((F.filter fun T => Fits {enc T} s).card : ℝ) →
          ∃ g : Table U, Real.exp ((1 - Real.log 2 - ε) * (s : ℝ)) ≤
            ((F.filter fun T => enc T = g).card : ℝ) := by
  obtain ⟨δ, S₁, hδ, htail⟩ := theorem10_unordered_tail (c := 0) (ρ := 1 - Real.log 2 - ε) (ε := ε / 2) (by positivity)
  -- Need `exp (-(ε/2) * s) < α`, i.e., `s > 2 * (-log α) / ε`!
  obtain ⟨S₂, hS₂⟩ := exists_nat_gt (max 1 (2 * (-Real.log α) / ε + 1))
  refine ⟨δ, max S₁ S₂, hδ, fun s hs => ?_⟩
  obtain ⟨d₀, F, hne, hall, _, _, hbound⟩ := htail s (le_trans (le_max_left _ _) hs)
  refine ⟨d₀, F, hne, hall, fun U _ enc hu hfrac => ?_⟩
  by_contra hno
  push Not at hno
  have hfib : ∀ g : Table U, ((F.filter fun T => enc T = g).card : ℝ) ≤
      Real.exp ((1 - Real.log 2 - ε) * (s : ℝ)) := fun g => le_of_lt (hno g)
  have hL_le : Real.exp ((1 - Real.log 2 - ε) * (s : ℝ)) ≤
      Real.exp ((1 - Real.log 2 - ε) * (s : ℝ) + δ * (s : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ δ * (s : ℝ) by positivity])
  have hb := hbound U enc (Real.exp ((1 - Real.log 2 - ε) * (s : ℝ))) hu hfib hL_le
  have ht_eq : Nat.floor ((s : ℝ) + 0 * (s : ℝ) / Real.log (s : ℝ)) = s := by
    simp [Nat.floor_natCast]
  rw [ht_eq] at hb
  have hF_pos : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  have hα_le : α ≤ ((F.filter fun T => Fits {enc T} s).card : ℝ) / (F.card : ℝ) :=
    (le_div_iff₀ hF_pos).mpr hfrac
  have hexp_lt : Real.exp (-(1 - Real.log 2 - 0 - (1 - Real.log 2 - ε)) * (s : ℝ) + (ε / 2) * (s : ℝ)) < α := by
    have h1 : -(1 - Real.log 2 - 0 - (1 - Real.log 2 - ε)) * (s : ℝ) + (ε / 2) * (s : ℝ) = -(ε / 2) * (s : ℝ) := by ring
    rw [h1, ← Real.exp_log hα]
    apply Real.exp_lt_exp.mpr
    have hs_ge : (S₂ : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hs
    have h2 : 2 * (-Real.log α) / ε < (s : ℝ) := by
      have := lt_of_le_of_lt (le_max_right _ _) hS₂
      linarith
    have h3 := (div_lt_iff₀ hε).mp h2
    linarith
  linarith

#check scalar_count_finite
#check scalar_count_log
#check allGates_count_finite
#check allGates_count_log
#check theorem10_lower_entropy
#check theorem10_unordered_tail
#check theorem10_lossless_gap
#check theorem10_fibre_lower

#print axioms scalar_count_finite
#print axioms scalar_count_log
#print axioms allGates_count_finite
#print axioms allGates_count_log
#print axioms theorem10_lower_entropy
#print axioms theorem10_unordered_tail
#print axioms theorem10_lossless_gap
#print axioms theorem10_fibre_lower

end Multi.UnorderedGap
end
