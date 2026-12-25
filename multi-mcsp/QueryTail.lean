module

public import ParityEdges
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Multi.QueryTail
open Finset Classical Multi.ParityEdges

variable {b : ℕ}

/-! ### Adaptive OR-of-literals query trees -/

/-- A single query: an OR of literals `x j = pol` read in a fixed order,
    terminating at the first true literal or returning a constant at the end. -/
inductive Query (b : ℕ) where
  | stop (v : Bool)
  | lit (j : Fin b) (pol : Bool) (rest : Query b)

/-- An adaptive tree of at most `p` OR-of-literals queries. -/
inductive QueryTree (b : ℕ) : ℕ → Type where
  | leaf (v : Bool) : QueryTree b 0
  | branch {p : ℕ} (q : Query b) (next : Bool → QueryTree b p) : QueryTree b (p + 1)

/-- Compile a single query with continuation into a bit-level decision tree. -/
def compileQuery (q : Query b) (next : Bool → Row b) : Row b :=
  match q with
  | .stop v => next v
  | .lit j pol rest =>
    .test j fun val => if val = pol then next true else compileQuery rest next

/-- Compile an adaptive query tree of depth `p` into a `Row b`. -/
def compileTree : ∀ {p : ℕ}, QueryTree b p → Row b
  | _, .leaf v => .leaf v
  | _, .branch q next => compileQuery q fun v => compileTree (next v)

/-- Direct Boolean semantics of a query as an OR of literals and constants. -/
def evalQuery (q : Query b) (x : Cube b) : Bool :=
  match q with
  | .stop v => v
  | .lit j pol rest => (x j == pol) || evalQuery rest x

/-- Direct Boolean semantics of an adaptive query tree. -/
def evalTree : ∀ {p : ℕ}, QueryTree b p → Cube b → Bool
  | _, .leaf v, _ => v
  | _, .branch q next, x => evalTree (next (evalQuery q x)) x

theorem run_compileQuery_fst (q : Query b) (next : Bool → Row b) (x : Cube b) :
    (run x (compileQuery q next)).1 = (run x (next (evalQuery q x))).1 := by
  induction q with
  | stop v => rfl
  | lit j pol rest ih =>
    simp only [compileQuery, evalQuery, run]
    cases hx : x j <;> cases pol <;> simp [ih]

theorem run_compileTree_fst {p : ℕ} (t : QueryTree b p) (x : Cube b) :
    (run x (compileTree t)).1 = evalTree t x := by
  induction t with
  | leaf v => rfl
  | branch q next ih =>
    simp only [compileTree, evalTree, run_compileQuery_fst, ih]

theorem output_compileTree {p : ℕ} (ts : List (QueryTree b p)) (x : Cube b) :
    output (ts.map compileTree) x = ts.map fun t => evalTree t x := by
  simp [output, List.map_map, Function.comp_def, run_compileTree_fst]

/-! ### Subcube fibers over pinned coordinates -/

/-- The subcube of assignments agreeing with `x₀` on `s`. -/
def fiber (s : Finset (Fin b)) (x₀ : Cube b) : Finset (Cube b) :=
  univ.filter fun x => ∀ j ∈ s, x j = x₀ j

def setBit (x₀ : Cube b) (j : Fin b) (v : Bool) : Cube b :=
  fun i => if i = j then v else x₀ i

theorem mem_fiber {s : Finset (Fin b)} {x₀ x : Cube b} :
    x ∈ fiber s x₀ ↔ ∀ j ∈ s, x j = x₀ j := by
  simp [fiber]

theorem fiber_empty (x₀ : Cube b) : fiber ∅ x₀ = univ := by
  ext x; simp [fiber]

theorem fiber_congr {s : Finset (Fin b)} {x₀ x₁ : Cube b} (h : x₁ ∈ fiber s x₀) :
    fiber s x₁ = fiber s x₀ := by
  ext x
  simp only [mem_fiber] at h ⊢
  exact ⟨fun hx j hj => (hx j hj).trans (h j hj), fun hx j hj => (hx j hj).trans (h j hj).symm⟩

theorem setBit_self (x₀ : Cube b) (j : Fin b) (v : Bool) : setBit x₀ j v j = v := by
  simp [setBit]

theorem setBit_ne (x₀ : Cube b) {j i : Fin b} (h : i ≠ j) (v : Bool) :
    setBit x₀ j v i = x₀ i := by
  simp [setBit, h]

theorem fiber_split_disjoint (s : Finset (Fin b)) (x₀ : Cube b) (j : Fin b) (pol : Bool) :
    Disjoint (fiber (insert j s) (setBit x₀ j pol))
             (fiber (insert j s) (setBit x₀ j (!pol))) := by
  rw [Finset.disjoint_left]
  intro x h₁ h₂
  have e₁ := mem_fiber.mp h₁ j (mem_insert_self j s)
  have e₂ := mem_fiber.mp h₂ j (mem_insert_self j s)
  rw [setBit_self] at e₁ e₂
  have : pol = !pol := e₁.symm.trans e₂
  cases pol <;> simp at this

theorem fiber_split_union (s : Finset (Fin b)) (x₀ : Cube b) {j : Fin b} (hj : j ∉ s) (pol : Bool) :
    fiber (insert j s) (setBit x₀ j pol) ∪ fiber (insert j s) (setBit x₀ j (!pol)) = fiber s x₀ := by
  ext x
  simp only [mem_union, mem_fiber, mem_insert]
  constructor
  · rintro (h | h) i hi
    · have ne : i ≠ j := fun e => hj (e ▸ hi)
      simpa [setBit_ne x₀ ne] using h i (Or.inr hi)
    · have ne : i ≠ j := fun e => hj (e ▸ hi)
      simpa [setBit_ne x₀ ne] using h i (Or.inr hi)
  · intro h
    by_cases hv : x j = pol
    · left
      rintro i (rfl | hi)
      · simpa [setBit_self] using hv
      · have ne : i ≠ j := fun e => hj (e ▸ hi)
        simpa [setBit_ne x₀ ne] using h i hi
    · right
      rintro i (rfl | hi)
      · rw [setBit_self]
        cases hx : x i <;> cases pol <;> simp_all
      · have ne : i ≠ j := fun e => hj (e ▸ hi)
        simpa [setBit_ne x₀ ne] using h i hi

theorem sum_fiber_split {R : Type} [AddCommMonoid R] (s : Finset (Fin b)) (x₀ : Cube b)
    {j : Fin b} (hj : j ∉ s) (pol : Bool) (f : Cube b → R) :
    ∑ x ∈ fiber s x₀, f x =
      (∑ x ∈ fiber (insert j s) (setBit x₀ j pol), f x) +
      (∑ x ∈ fiber (insert j s) (setBit x₀ j (!pol)), f x) := by
  rw [← fiber_split_union s x₀ hj pol, sum_union (fiber_split_disjoint s x₀ j pol)]

theorem fiber_half_card (s : Finset (Fin b)) (x₀ : Cube b) {j : Fin b} (hj : j ∉ s) (pol : Bool) :
    (fiber (insert j s) (setBit x₀ j pol)).card =
    (fiber (insert j s) (setBit x₀ j (!pol))).card := by
  apply Finset.card_bij (fun x _ => ParityEdges.flip j x)
  · intro x hx
    rw [mem_fiber] at hx ⊢
    rintro i hi
    rcases mem_insert.mp hi with rfl | hi
    · have e := hx i (mem_insert_self i s)
      rw [setBit_self] at e ⊢
      simp [ParityEdges.flip, e]
    · have ne : i ≠ j := fun e => hj (e ▸ hi)
      have e := hx i (mem_insert_of_mem hi)
      rw [setBit_ne x₀ ne] at e ⊢
      simp [ParityEdges.flip, ne, e]
  · intro x₁ _ x₂ _ h
    have := congrArg (ParityEdges.flip j) h
    simpa [flip_twice] using this
  · intro y hy
    refine ⟨ParityEdges.flip j y, ?_, flip_twice j y⟩
    rw [mem_fiber] at hy ⊢
    rintro i hi
    rcases mem_insert.mp hi with rfl | hi
    · have e := hy i (mem_insert_self i s)
      rw [setBit_self] at e ⊢
      simp [ParityEdges.flip, e]
    · have ne : i ≠ j := fun e => hj (e ▸ hi)
      have e := hy i (mem_insert_of_mem hi)
      rw [setBit_ne x₀ ne] at e ⊢
      simp [ParityEdges.flip, ne, e]

theorem fiber_insert_card_real (s : Finset (Fin b)) (x₀ : Cube b) {j : Fin b} (hj : j ∉ s)
    (v : Bool) :
    ((fiber (insert j s) (setBit x₀ j v)).card : ℝ) = ((fiber s x₀).card : ℝ) / 2 := by
  have hsum : (fiber s x₀).card =
      (fiber (insert j s) (setBit x₀ j v)).card +
      (fiber (insert j s) (setBit x₀ j (!v))).card := by
    rw [← fiber_split_union s x₀ hj v, card_union_of_disjoint (fiber_split_disjoint s x₀ j v)]
  have heq := fiber_half_card s x₀ hj v
  have h2 : (fiber s x₀).card = 2 * (fiber (insert j s) (setBit x₀ j v)).card := by omega
  have h2r : ((fiber s x₀).card : ℝ) = 2 * ((fiber (insert j s) (setBit x₀ j v)).card : ℝ) := by
    exact_mod_cast h2
  linarith

theorem fiber_nonempty (s : Finset (Fin b)) (x₀ : Cube b) : (fiber s x₀).Nonempty :=
  ⟨x₀, mem_fiber.mpr fun _ _ => rfl⟩

/-! ### Exponential moment bound for adaptive OR-of-literals queries -/

private lemma r_bound : (5 : ℝ) / 4 * (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 3 / 2 := by
  have h1 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 6 / 5 := by
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    have h4 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) ≤ (6 / 5 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [sq_nonneg ((2 : ℝ) ^ ((1 : ℝ) / 4) - 6 / 5),
               sq_nonneg (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 - (6 / 5 : ℝ) ^ 2)]
  linarith

private lemma insert_sdiff_of_mem {α : Type} [DecidableEq α] {j : α} {A s : Finset α}
    (hj : j ∈ s) : insert j A \ s = A \ s := by
  ext i
  simp only [mem_sdiff, mem_insert]
  constructor
  · rintro ⟨rfl | hi, his⟩
    · exact absurd hj his
    · exact ⟨hi, his⟩
  · rintro ⟨hi, his⟩
    exact ⟨Or.inr hi, his⟩

private lemma insert_sdiff_card_of_not_mem {α : Type} [DecidableEq α] {j : α} {A s : Finset α}
    (hj : j ∉ s) : (insert j A \ s).card = (A \ insert j s).card + 1 := by
  have eq : insert j A \ s = insert j (A \ insert j s) := by
    ext i
    simp only [mem_sdiff, mem_insert]
    by_cases h : i = j
    · subst h; simp [hj]
    · simp [h]
  rw [eq, card_insert_of_notMem]
  simp

/-- Unnormalized exponential moment of newly read bits on a subcube fiber. -/
def momentSum (row : Row b) (s : Finset (Fin b)) (x₀ : Cube b) : ℝ :=
  ∑ x ∈ fiber s x₀, (2 : ℝ) ^ ((((run x row).2 \ s).card : ℝ) / 4)

/-- One OR-of-literals query with continuation multiplies the conditional
    exponential moment at base `2^(1/4)` by at most `3/2`. -/
theorem query_moment (q : Query b) (next : Bool → Row b) (C : ℝ) (hC : 0 ≤ C)
    (hnext : ∀ v s' x', momentSum (next v) s' x' ≤ ((fiber s' x').card : ℝ) * C)
    (s : Finset (Fin b)) (x₀ : Cube b) :
    momentSum (compileQuery q next) s x₀ ≤ ((fiber s x₀).card : ℝ) * (3 / 2 * C) := by
  induction q generalizing s x₀ with
  | stop v =>
    refine (hnext v s x₀).trans ?_
    have hcard : (0 : ℝ) ≤ (fiber s x₀).card := Nat.cast_nonneg _
    nlinarith
  | lit j pol rest ih =>
    unfold momentSum compileQuery
    by_cases hj : j ∈ s
    · have hcongr : ∀ x ∈ fiber s x₀,
          (2 : ℝ) ^ ((((run x (.test j fun val =>
            if val = pol then next true else compileQuery rest next)).2 \ s).card : ℝ) / 4) =
          (2 : ℝ) ^ ((((run x (if x₀ j = pol then next true else compileQuery rest next)).2 \ s).card : ℝ) / 4) := by
        intro x hx
        have hxj : x j = x₀ j := mem_fiber.mp hx j hj
        simp only [run, hxj, insert_sdiff_of_mem hj]
      rw [sum_congr rfl hcongr]
      by_cases hpol : x₀ j = pol
      · simp only [hpol, ↓reduceIte]
        refine (hnext true s x₀).trans ?_
        have hcard : (0 : ℝ) ≤ (fiber s x₀).card := Nat.cast_nonneg _
        nlinarith
      · simp only [hpol, ↓reduceIte]
        exact ih s x₀
    · rw [sum_fiber_split s x₀ hj pol]
      have hhit :
          ∑ x ∈ fiber (insert j s) (setBit x₀ j pol),
            (2 : ℝ) ^ ((((run x (.test j fun val =>
              if val = pol then next true else compileQuery rest next)).2 \ s).card : ℝ) / 4) =
          (2 : ℝ) ^ ((1 : ℝ) / 4) * momentSum (next true) (insert j s) (setBit x₀ j pol) := by
        rw [momentSum, mul_sum]
        apply sum_congr rfl
        intro x hx
        have hxj : x j = pol := by simpa [setBit_self] using mem_fiber.mp hx j (mem_insert_self j s)
        simp only [run, hxj, ↓reduceIte, insert_sdiff_card_of_not_mem hj, Nat.cast_add, Nat.cast_one]
        rw [add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm]
      have hmiss :
          ∑ x ∈ fiber (insert j s) (setBit x₀ j (!pol)),
            (2 : ℝ) ^ ((((run x (.test j fun val =>
              if val = pol then next true else compileQuery rest next)).2 \ s).card : ℝ) / 4) =
          (2 : ℝ) ^ ((1 : ℝ) / 4) *
            momentSum (compileQuery rest next) (insert j s) (setBit x₀ j (!pol)) := by
        rw [momentSum, mul_sum]
        apply sum_congr rfl
        intro x hx
        have hxj : x j = !pol := by
          simpa [setBit_self] using mem_fiber.mp hx j (mem_insert_self j s)
        have hne : x j ≠ pol := by rw [hxj]; cases pol <;> simp
        simp only [run, hne, ↓reduceIte, insert_sdiff_card_of_not_mem hj, Nat.cast_add, Nat.cast_one]
        rw [add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [hhit, hmiss]
      have hrpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      have b₁ := mul_le_mul_of_nonneg_left
        (hnext true (insert j s) (setBit x₀ j pol)) hrpos
      have b₂ := mul_le_mul_of_nonneg_left
        (ih (insert j s) (setBit x₀ j (!pol))) hrpos
      rw [fiber_insert_card_real s x₀ hj pol] at b₁
      rw [fiber_insert_card_real s x₀ hj (!pol)] at b₂
      have hcard : (0 : ℝ) ≤ (fiber s x₀).card := Nat.cast_nonneg _
      have hr := r_bound
      calc
        _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * (((fiber s x₀).card : ℝ) / 2 * C) +
            (2 : ℝ) ^ ((1 : ℝ) / 4) * (((fiber s x₀).card : ℝ) / 2 * (3 / 2 * C)) :=
          add_le_add b₁ b₂
        _ = ((fiber s x₀).card : ℝ) * (((5 : ℝ) / 4 * (2 : ℝ) ^ ((1 : ℝ) / 4)) * C) := by ring
        _ ≤ ((fiber s x₀).card : ℝ) * (3 / 2 * C) := by
          gcongr

/-- Iterating conditionally over an adaptive tree of at most `p` queries gives
    `𝔼[2^(ℓ/4) | pins s] ≤ (3/2)^p`. -/
theorem tree_moment {p : ℕ} (t : QueryTree b p) (s : Finset (Fin b)) (x₀ : Cube b) :
    momentSum (compileTree t) s x₀ ≤ ((fiber s x₀).card : ℝ) * (3 / 2 : ℝ) ^ p := by
  induction t generalizing s x₀ with
  | leaf v =>
    simp only [compileTree, momentSum, run, empty_sdiff, card_empty, Nat.cast_zero, zero_div,
      Real.rpow_zero, sum_const, nsmul_eq_mul, mul_one, pow_zero, le_refl]
  | @branch p q next ih =>
    simpa only [compileTree, pow_succ'] using
      query_moment q (fun v => compileTree (next v)) ((3 / 2 : ℝ) ^ p) (by positivity)
        (fun v s' x' => ih v s' x') s x₀

/-! ### Majority predictor and per-string exponential tail -/

def fiberOf (π : Fin b → Option Bool) : Finset (Cube b) :=
  univ.filter fun x => ∀ j w, π j = some w → x j = w

def countVal (r : Row b) (π : Fin b → Option Bool) (v : Bool) : ℕ :=
  (fiberOf π).filter (fun x => (run x r).1 = v) |>.card

/-- Predict the unique answer whose conditional probability under uniform completion
    of the unpinned bits strictly exceeds `1/2`, or `none` if tied. -/
def majPred : Predictor b := fun r π =>
  if (fiberOf π).card < 2 * countVal r π true then some true
  else if (fiberOf π).card < 2 * countVal r π false then some false
  else none

theorem fiberOf_pins (s : Finset (Fin b)) (x₀ : Cube b) :
    fiberOf (pins x₀ s) = fiber s x₀ := by
  ext x
  unfold fiberOf fiber
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and, pins]
  constructor
  · intro h j hj
    exact h j (x₀ j) (by simp [hj])
  · intro h j w hw
    split_ifs at hw with hj
    exact (h j hj).trans (Option.some.inj hw)

theorem pins_eq_of_mem_fiber {s : Finset (Fin b)} {x₀ x : Cube b} (hx : x ∈ fiber s x₀) :
    pins x s = pins x₀ s := by
  funext j
  unfold pins
  split_ifs with hj
  · exact congrArg some (mem_fiber.mp hx j hj)
  · rfl

theorem majPred_not_some {r : Row b} {s : Finset (Fin b)} {x₀ : Cube b} {v : Bool}
    (h : majPred r (pins x₀ s) ≠ some v) :
    2 * ((fiber s x₀).filter fun x => (run x r).1 = v).card ≤ (fiber s x₀).card := by
  have hsum : countVal r (pins x₀ s) true + countVal r (pins x₀ s) false =
      (fiberOf (pins x₀ s)).card := by
    unfold countVal
    have hcomp : (fiberOf (pins x₀ s)).filter (fun x => (run x r).1 = false) =
        (fiberOf (pins x₀ s)).filter (fun x => ¬((run x r).1 = true)) := by
      ext x; simp only [mem_filter, Bool.eq_false_iff]
    rw [hcomp, card_filter_add_card_filter_not]
  have hcard : ((fiber s x₀).filter fun x => (run x r).1 = v).card = countVal r (pins x₀ s) v := by
    rw [countVal, fiberOf_pins]
  rw [hcard, ← fiberOf_pins s x₀]
  unfold majPred at h
  cases v
  · by_contra! hlt
    have hnot : ¬(fiberOf (pins x₀ s)).card < 2 * countVal r (pins x₀ s) true := by omega
    rw [ite_eq_right hnot, ite_eq_left hlt] at h
    exact h rfl
  · by_contra! hlt
    rw [ite_eq_left hlt] at h
    exact h rfl

/-- Structural induction on a `Row b` pushing a conditional fiber bound through
    the leaf partition induced by `run x r`. -/
private theorem row_fiber_bound (r : Row b) (b₀ : Bool) (α : ℝ)
    (g : Finset (Fin b) → Cube b → ℝ)
    (hg : ∀ s' x', ∑ x ∈ fiber s' x', g s' x ≤ ((fiber s' x').card : ℝ))
    (s : Finset (Fin b)) (x₀ : Cube b) :
    ∑ x ∈ fiber s x₀,
      (if (run x r).1 = b₀ then
        (2 : ℝ) ^ ((((run x r).2 \ s).card : ℝ) * α) * g (s ∪ (run x r).2) x
      else 0) ≤
    ∑ x ∈ fiber s x₀,
      (if (run x r).1 = b₀ then
        (2 : ℝ) ^ ((((run x r).2 \ s).card : ℝ) * α)
      else 0) := by
  induction r generalizing s x₀ with
  | leaf v =>
    simp only [run, empty_sdiff, card_empty, Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul,
      union_empty]
    by_cases hv : v = b₀
    · simp only [hv, ↓reduceIte, sum_const, nsmul_eq_mul, mul_one]
      exact hg s x₀
    · simp [hv]
  | test j next ih =>
    by_cases hj : j ∈ s
    · have hcongrL : ∀ x ∈ fiber s x₀,
          (if (run x (.test j next)).1 = b₀ then
            (2 : ℝ) ^ ((((run x (.test j next)).2 \ s).card : ℝ) * α) *
              g (s ∪ (run x (.test j next)).2) x
          else 0) =
          (if (run x (next (x₀ j))).1 = b₀ then
            (2 : ℝ) ^ ((((run x (next (x₀ j))).2 \ s).card : ℝ) * α) *
              g (s ∪ (run x (next (x₀ j))).2) x
          else 0) := by
        intro x hx
        have hxj : x j = x₀ j := mem_fiber.mp hx j hj
        have hu : s ∪ insert j (run x (next (x₀ j))).2 = s ∪ (run x (next (x₀ j))).2 := by
          ext i; simp only [mem_union, mem_insert]
          exact ⟨fun h => by rcases h with h | rfl | h <;> [exact Or.inl h; exact Or.inl hj; exact Or.inr h],
                 fun h => by rcases h with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)]⟩
        simp only [run, hxj, insert_sdiff_of_mem hj, hu]
      have hcongrR : ∀ x ∈ fiber s x₀,
          (if (run x (.test j next)).1 = b₀ then
            (2 : ℝ) ^ ((((run x (.test j next)).2 \ s).card : ℝ) * α)
          else 0) =
          (if (run x (next (x₀ j))).1 = b₀ then
            (2 : ℝ) ^ ((((run x (next (x₀ j))).2 \ s).card : ℝ) * α)
          else 0) := by
        intro x hx
        have hxj : x j = x₀ j := mem_fiber.mp hx j hj
        simp only [run, hxj, insert_sdiff_of_mem hj]
      rw [sum_congr rfl hcongrL, sum_congr rfl hcongrR]
      exact ih (x₀ j) s x₀
    · rw [sum_fiber_split s x₀ hj false, sum_fiber_split s x₀ hj false]
      have half (v : Bool) :
          ∑ x ∈ fiber (insert j s) (setBit x₀ j v),
            (if (run x (.test j next)).1 = b₀ then
              (2 : ℝ) ^ ((((run x (.test j next)).2 \ s).card : ℝ) * α) *
                g (s ∪ (run x (.test j next)).2) x
            else 0) ≤
          ∑ x ∈ fiber (insert j s) (setBit x₀ j v),
            (if (run x (.test j next)).1 = b₀ then
              (2 : ℝ) ^ ((((run x (.test j next)).2 \ s).card : ℝ) * α)
            else 0) := by
        have hL :
            ∑ x ∈ fiber (insert j s) (setBit x₀ j v),
              (if (run x (.test j next)).1 = b₀ then
                (2 : ℝ) ^ ((((run x (.test j next)).2 \ s).card : ℝ) * α) *
                  g (s ∪ (run x (.test j next)).2) x
              else 0) =
            (2 : ℝ) ^ α * ∑ x ∈ fiber (insert j s) (setBit x₀ j v),
              (if (run x (next v)).1 = b₀ then
                (2 : ℝ) ^ ((((run x (next v)).2 \ insert j s).card : ℝ) * α) *
                  g (insert j s ∪ (run x (next v)).2) x
              else 0) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro x hx
          have hxj : x j = v := by
            simpa [setBit_self] using mem_fiber.mp hx j (mem_insert_self j s)
          have hu : s ∪ insert j (run x (next v)).2 = insert j s ∪ (run x (next v)).2 := by
            ext i; simp only [mem_union, mem_insert]; tauto
          simp only [run, hxj, insert_sdiff_card_of_not_mem hj, hu, Nat.cast_add, Nat.cast_one]
          split_ifs
          · rw [add_mul, one_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            ring
          · ring
        have hR :
            ∑ x ∈ fiber (insert j s) (setBit x₀ j v),
              (if (run x (.test j next)).1 = b₀ then
                (2 : ℝ) ^ ((((run x (.test j next)).2 \ s).card : ℝ) * α)
              else 0) =
            (2 : ℝ) ^ α * ∑ x ∈ fiber (insert j s) (setBit x₀ j v),
              (if (run x (next v)).1 = b₀ then
                (2 : ℝ) ^ ((((run x (next v)).2 \ insert j s).card : ℝ) * α)
              else 0) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro x hx
          have hxj : x j = v := by
            simpa [setBit_self] using mem_fiber.mp hx j (mem_insert_self j s)
          simp only [run, hxj, insert_sdiff_card_of_not_mem hj, Nat.cast_add, Nat.cast_one]
          split_ifs
          · rw [add_mul, one_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            ring
          · ring
        rw [hL, hR]
        exact mul_le_mul_of_nonneg_left (ih v (insert j s) (setBit x₀ j v)) (by positivity)
      exact add_le_add (half false) (half true)

/-- Cauchy-Schwarz + convexity of `t ↦ t^p`: if an event has probability at most `1/2`
    and `𝔼[2^(ℓ/4)] ≤ (3/2)^p`, then `𝔼[1_E · 2^(ℓ/(8p))] ≤ 1`. -/
private theorem cs_jensen_step {α : Type} [DecidableEq α] (F : Finset α) (hF : F.Nonempty)
    (P : α → Prop) [DecidablePred P] (ℓ : α → ℝ) (p : ℕ) (hp : 0 < p)
    (hprob : 2 * (F.filter P).card ≤ F.card)
    (hmom : ∑ x ∈ F, (2 : ℝ) ^ (ℓ x / 4) ≤ (F.card : ℝ) * (3 / 2 : ℝ) ^ p) :
    ∑ x ∈ F, (if P x then (2 : ℝ) ^ (ℓ x / (8 * p)) else 0) ≤ (F.card : ℝ) := by
  have hFpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  -- Step 1: Jensen via convexity of `t ↦ t^p` on `[0, ∞)`
  have hjensen : ∑ x ∈ F, (2 : ℝ) ^ (ℓ x / (4 * p)) ≤ (F.card : ℝ) * (3 / 2) := by
    let y : α → ℝ := fun x => (2 : ℝ) ^ (ℓ x / (4 * p))
    have hy0 : ∀ x ∈ F, (0 : ℝ) ≤ y x := fun x _ => by positivity
    have hpow : ∀ x ∈ F, (y x) ^ p = (2 : ℝ) ^ (ℓ x / 4) := by
      intro x _
      dsimp only [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      field_simp
    have hconv := (convexOn_pow p).map_sum_le
      (t := F) (w := fun _ => (1 : ℝ) / F.card) (p := y)
      (fun _ _ => by positivity)
      (by simp [sum_const, nsmul_eq_mul, hFpos.ne'])
      (fun x hx => hy0 x hx)
    simp only [smul_eq_mul] at hconv
    have hmean_pow : (∑ x ∈ F, (1 : ℝ) / F.card * y x) ^ p ≤ (3 / 2 : ℝ) ^ p := by
      calc
        (∑ x ∈ F, (1 : ℝ) / F.card * y x) ^ p
            ≤ ∑ x ∈ F, (1 : ℝ) / F.card * (y x) ^ p := hconv
        _ = (1 : ℝ) / F.card * ∑ x ∈ F, (2 : ℝ) ^ (ℓ x / 4) := by
            rw [mul_sum]
            exact sum_congr rfl fun x hx => by rw [hpow x hx]
        _ ≤ (1 : ℝ) / F.card * ((F.card : ℝ) * (3 / 2 : ℝ) ^ p) := by gcongr
        _ = (3 / 2 : ℝ) ^ p := by field_simp
    have hmean_nn : 0 ≤ ∑ x ∈ F, (1 : ℝ) / F.card * y x :=
      sum_nonneg fun x hx => mul_nonneg (by positivity) (hy0 x hx)
    have hmean : ∑ x ∈ F, (1 : ℝ) / F.card * y x ≤ 3 / 2 :=
      le_of_pow_le_pow_left₀ hp.ne' (by norm_num) hmean_pow
    rw [← mul_sum] at hmean
    have := mul_le_mul_of_nonneg_left hmean hFpos.le
    simpa [hFpos.ne'] using this
  -- Step 2: Cauchy-Schwarz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun x => if P x then (1 : ℝ) else 0)
    (fun x => (2 : ℝ) ^ (ℓ x / (8 * p)))
  have hL : ∑ x ∈ F, (if P x then (1 : ℝ) else 0) * (2 : ℝ) ^ (ℓ x / (8 * p)) =
      ∑ x ∈ F, (if P x then (2 : ℝ) ^ (ℓ x / (8 * p)) else 0) := by
    apply sum_congr rfl; intro x _; split_ifs <;> ring
  have hA : ∑ x ∈ F, (if P x then (1 : ℝ) else 0) ^ 2 = ((F.filter P).card : ℝ) := by
    simp [sq]
  have hB : ∑ x ∈ F, ((2 : ℝ) ^ (ℓ x / (8 * p))) ^ 2 = ∑ x ∈ F, (2 : ℝ) ^ (ℓ x / (4 * p)) := by
    apply sum_congr rfl
    intro x _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [hL, hA, hB] at hcs
  have hprobR : ((F.filter P).card : ℝ) ≤ (F.card : ℝ) / 2 := by
    have : (2 : ℝ) * ((F.filter P).card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hprob
    linarith
  have hsq : (∑ x ∈ F, (if P x then (2 : ℝ) ^ (ℓ x / (8 * p)) else 0)) ^ 2 ≤ (F.card : ℝ) ^ 2 := by
    calc
      (∑ x ∈ F, (if P x then (2 : ℝ) ^ (ℓ x / (8 * p)) else 0)) ^ 2
          ≤ ((F.filter P).card : ℝ) * ∑ x ∈ F, (2 : ℝ) ^ (ℓ x / (4 * p)) := hcs
      _ ≤ ((F.card : ℝ) / 2) * ((F.card : ℝ) * (3 / 2)) :=
          mul_le_mul hprobR hjensen (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 3 / 4 * (F.card : ℝ) ^ 2 := by ring
      _ ≤ (F.card : ℝ) ^ 2 := by nlinarith
  have hnn : 0 ≤ ∑ x ∈ F, (if P x then (2 : ℝ) ^ (ℓ x / (8 * p)) else 0) :=
    sum_nonneg fun _ _ => by split_ifs <;> positivity
  nlinarith

private lemma full_extends (P : Predictor b) (x : Cube b) (rs : List (Row b))
    (s : Finset (Fin b)) : s ⊆ full P x rs s := by
  induction rs generalizing s with
  | nil => exact Subset.rfl
  | cons r rs ih =>
    change s ⊆ full P x rs (step P x s r)
    refine Subset.trans ?_ (ih _)
    unfold step
    split
    · exact Subset.rfl
    · exact subset_union_left

private lemma card_union_sub_card {α : Type} [DecidableEq α] (s t : Finset α) :
    (s ∪ t).card = s.card + (t \ s).card := by
  rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]

/-- Supermartingale bound for the fixed-`y` procedure: for any list of rows
    satisfying the conditional exponential moment bound, the expected value of
    `1_{output = y} · 2^((|full| - |s|) / (8p))` over any subcube fiber is at most `1`. -/
theorem supermartingale (p : ℕ) (hp : 0 < p) (rs : List (Row b))
    (hmom : ∀ r ∈ rs, ∀ s x₀, momentSum r s x₀ ≤ ((fiber s x₀).card : ℝ) * (3 / 2 : ℝ) ^ p)
    (y : List Bool) (s : Finset (Fin b)) (x₀ : Cube b) :
    ∑ x ∈ fiber s x₀,
      (if output rs x = y then
        (2 : ℝ) ^ ((((full majPred x rs s).card - s.card : ℕ) : ℝ) / (8 * p))
      else 0) ≤ ((fiber s x₀).card : ℝ) := by
  induction rs generalizing y s x₀ with
  | nil =>
    simp only [output, List.map_nil, full, List.foldl_nil, Nat.sub_self, Nat.cast_zero, zero_div,
      Real.rpow_zero]
    by_cases hy : ([] : List Bool) = y
    · simp [hy]
    · simp [hy]
  | cons r rs ih =>
    cases y with
    | nil =>
      simp [output]
    | cons b₀ ys =>
      by_cases hskip : majPred r (pins x₀ s) = some b₀
      · -- Skipped row: no condition imposed on `r`, step leaves `s` unchanged on `output = b₀ :: ys`.
        calc
          ∑ x ∈ fiber s x₀,
              (if output (r :: rs) x = b₀ :: ys then
                (2 : ℝ) ^ ((((full majPred x (r :: rs) s).card - s.card : ℕ) : ℝ) / (8 * p))
              else 0)
            ≤ ∑ x ∈ fiber s x₀,
              (if output rs x = ys then
                (2 : ℝ) ^ ((((full majPred x rs s).card - s.card : ℕ) : ℝ) / (8 * p))
              else 0) := by
                apply sum_le_sum
                intro x hx
                by_cases ho : output (r :: rs) x = b₀ :: ys
                · have hcons : (run x r).1 = b₀ ∧ output rs x = ys := by
                    simpa [output] using ho
                  have hstep : step majPred x s r = s := by
                    unfold step
                    rw [pins_eq_of_mem_fiber hx, hcons.1, ite_eq_left hskip]
                  have hfull : full majPred x (r :: rs) s = full majPred x rs s := by
                    simp [full, hstep]
                  simp [ho, hcons.2, hfull]
                · rw [ite_eq_right ho]
                  split_ifs <;> positivity
          _ ≤ ((fiber s x₀).card : ℝ) :=
              ih (fun t ht => hmom t (List.mem_cons_of_mem _ ht)) ys s x₀
      · -- Evaluated row: `Pr(r = b₀ | pins) ≤ 1/2`, step adds `(run x r).2` on `output = b₀ :: ys`.
        let g : Finset (Fin b) → Cube b → ℝ := fun s' x =>
          if output rs x = ys then
            (2 : ℝ) ^ ((((full majPred x rs s').card - s'.card : ℕ) : ℝ) / (8 * p))
          else 0
        have hg : ∀ s' x', ∑ x ∈ fiber s' x', g s' x ≤ ((fiber s' x').card : ℝ) :=
          fun s' x' => ih (fun t ht => hmom t (List.mem_cons_of_mem _ ht)) ys s' x'
        have hrew :
            ∑ x ∈ fiber s x₀,
              (if output (r :: rs) x = b₀ :: ys then
                (2 : ℝ) ^ ((((full majPred x (r :: rs) s).card - s.card : ℕ) : ℝ) / (8 * p))
              else 0) =
            ∑ x ∈ fiber s x₀,
              (if (run x r).1 = b₀ then
                (2 : ℝ) ^ ((((run x r).2 \ s).card : ℝ) * (1 / (8 * p))) *
                  g (s ∪ (run x r).2) x
              else 0) := by
          apply sum_congr rfl
          intro x hx
          by_cases hr : (run x r).1 = b₀
          · have hstep : step majPred x s r = s ∪ (run x r).2 := by
              unfold step
              rw [pins_eq_of_mem_fiber hx, hr, ite_eq_right hskip]
            have hfull : full majPred x (r :: rs) s = full majPred x rs (s ∪ (run x r).2) := by
              simp [full, hstep]
            by_cases hys : output rs x = ys
            · have ho : output (r :: rs) x = b₀ :: ys := by
                simp only [output, List.map_cons, hr]
                exact congrArg (List.cons b₀) hys
              have hsub1 : s.card ≤ (s ∪ (run x r).2).card := card_le_card subset_union_left
              have hsub2 : (s ∪ (run x r).2).card ≤
                  (full majPred x rs (s ∪ (run x r).2)).card :=
                card_le_card (full_extends majPred x rs (s ∪ (run x r).2))
              have hdiff : (full majPred x rs (s ∪ (run x r).2)).card - s.card =
                  ((run x r).2 \ s).card +
                  ((full majPred x rs (s ∪ (run x r).2)).card - (s ∪ (run x r).2).card) := by
                have hc := card_union_sub_card s (run x r).2
                omega
              simp only [ho, hr, hys, hfull, g, ↓reduceIte, hdiff, Nat.cast_add]
              rw [add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1
              congr 1
              ring
            · have ho : output (r :: rs) x ≠ b₀ :: ys := by
                intro h
                simp only [output, List.map_cons, List.cons.injEq] at h
                exact hys h.2
              simp [ho, hr, hys, g]
          · have ho : output (r :: rs) x ≠ b₀ :: ys := by
              intro h
              simp only [output, List.map_cons, List.cons.injEq] at h
              exact hr h.1
            simp [ho, hr]
        rw [hrew]
        refine (row_fiber_bound r b₀ (1 / (8 * p)) g hg s x₀).trans ?_
        have hfmt :
            ∑ x ∈ fiber s x₀,
              (if (run x r).1 = b₀ then
                (2 : ℝ) ^ ((((run x r).2 \ s).card : ℝ) * (1 / (8 * p)))
              else 0) =
            ∑ x ∈ fiber s x₀,
              (if (run x r).1 = b₀ then
                (2 : ℝ) ^ ((((run x r).2 \ s).card : ℝ) / (8 * p))
              else 0) := by
          apply sum_congr rfl
          intro x _
          split_ifs
          · congr 1; ring
          · rfl
        rw [hfmt]
        exact cs_jensen_step (fiber s x₀) (fiber_nonempty s x₀)
          (fun x => (run x r).1 = b₀) (fun x => (((run x r).2 \ s).card : ℝ)) p hp
          (majPred_not_some hskip) (hmom r (List.mem_cons_self ..) s x₀)

/-- Per-string tail estimate `(read-tail)` discharging the tail hypothesis of
    `Multi.ParityEdges.query_bias` for any list of adaptive depth-`p` OR-query trees. -/
theorem per_string_tail (p : ℕ) (hp : 0 < p) (ts : List (QueryTree b p)) (y : List Bool) (a : ℝ) :
    let rs := ts.map compileTree
    (#{x | output rs x = y ∧ a ≤ ((full majPred x rs ∅).card : ℝ)} : ℝ) ≤
      2 ^ b * (2 : ℝ) ^ (-a / (8 * p)) := by
  intro rs
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hmom : ∀ r ∈ rs, ∀ s x₀, momentSum r s x₀ ≤ ((fiber s x₀).card : ℝ) * (3 / 2 : ℝ) ^ p := by
    intro r hr s x₀
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    exact tree_moment t s x₀
  have x₀ : Cube b := fun _ => false
  have hsm := supermartingale p hp rs hmom y ∅ x₀
  rw [fiber_empty, card_univ, cube_card, Nat.cast_pow, Nat.cast_ofNat] at hsm
  let E := univ.filter fun x : Cube b => output rs x = y ∧ a ≤ ((full majPred x rs ∅).card : ℝ)
  have hmarkov : (E.card : ℝ) * (2 : ℝ) ^ (a / (8 * p)) ≤ (2 : ℝ) ^ b := by
    calc
      (E.card : ℝ) * (2 : ℝ) ^ (a / (8 * p))
          = ∑ _x ∈ E, (2 : ℝ) ^ (a / (8 * p)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ E, (if output rs x = y then
            (2 : ℝ) ^ ((((full majPred x rs ∅).card - (∅ : Finset (Fin b)).card : ℕ) : ℝ) / (8 * p))
          else 0) := by
            apply sum_le_sum
            intro x hx
            obtain ⟨hy, ha⟩ := (mem_filter.mp hx).2
            simp only [hy, ↓reduceIte, card_empty, Nat.sub_zero]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
      _ ≤ ∑ x ∈ univ, (if output rs x = y then
            (2 : ℝ) ^ ((((full majPred x rs ∅).card - (∅ : Finset (Fin b)).card : ℕ) : ℝ) / (8 * p))
          else 0) := by
            apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
            intro x _ _; split_ifs <;> positivity
      _ ≤ (2 : ℝ) ^ b := hsm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (a / (8 * p)) := by positivity
  have hinv : (2 : ℝ) ^ (-a / (8 * p)) = ((2 : ℝ) ^ (a / (8 * p)))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact hmarkov

/-! ### Mean-width bound and full Theorem 12 query-bias inequality -/

/-- Upper bound on the expected maximum from-scratch read count across `M` rows:
    `𝔼[W] ≤ 4 (log₂ M + p log₂(3/2))`. -/
theorem meanWidth_le (p : ℕ) (ts : List (QueryTree b p)) (hts : ts ≠ []) :
    let rs := ts.map compileTree
    meanWidth rs ≤ 4 * (Real.logb 2 ts.length + p * Real.logb 2 (3 / 2)) := by
  intro rs
  have hrs : rs.toFinset.Nonempty := by
    cases ts with
    | nil => exact absurd rfl hts
    | cons t ts' => exact ⟨compileTree t, by simp [rs]⟩
  have hlen_pos : (0 : ℝ) < ts.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hts)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hpoint (x : Cube b) :
      (2 : ℝ) ^ ((width rs x : ℝ) / 4) ≤
      ∑ r ∈ rs.toFinset, (2 : ℝ) ^ (((run x r).2.card : ℝ) / 4) := by
    obtain ⟨r₀, hr₀, hmax⟩ := exists_mem_eq_sup rs.toFinset hrs fun r => (run x r).2.card
    rw [width, hmax]
    exact single_le_sum (f := fun r => (2 : ℝ) ^ (((run x r).2.card : ℝ) / 4))
      (fun r _ => by positivity) hr₀
  have hsum : ∑ x : Cube b, (2 : ℝ) ^ ((width rs x : ℝ) / 4) ≤
      (ts.length : ℝ) * ((2 : ℝ) ^ b * (3 / 2 : ℝ) ^ p) := by
    calc
      ∑ x : Cube b, (2 : ℝ) ^ ((width rs x : ℝ) / 4)
          ≤ ∑ x : Cube b, ∑ r ∈ rs.toFinset, (2 : ℝ) ^ (((run x r).2.card : ℝ) / 4) :=
            sum_le_sum fun x _ => hpoint x
      _ = ∑ r ∈ rs.toFinset, ∑ x : Cube b, (2 : ℝ) ^ (((run x r).2.card : ℝ) / 4) := sum_comm
      _ ≤ ∑ _r ∈ rs.toFinset, ((2 : ℝ) ^ b * (3 / 2 : ℝ) ^ p) := by
            apply sum_le_sum
            intro r hr
            obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
            have h := tree_moment t ∅ (fun _ => false)
            simpa [momentSum, fiber_empty, card_univ, cube_card] using h
      _ = (rs.toFinset.card : ℝ) * ((2 : ℝ) ^ b * (3 / 2 : ℝ) ^ p) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ (ts.length : ℝ) * ((2 : ℝ) ^ b * (3 / 2 : ℝ) ^ p) := by
            have hcard : rs.toFinset.card ≤ ts.length :=
              (List.toFinset_card_le rs).trans (by simp [rs])
            gcongr
  -- Apply Jensen via `convexOn_exp`
  have hexp_eq (u : ℝ) : (2 : ℝ) ^ (u / 4) = Real.exp (u * (Real.log 2 / 4)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hconv := convexOn_exp.map_sum_le
    (t := (univ : Finset (Cube b)))
    (w := fun _ => (1 : ℝ) / (2 : ℝ) ^ b)
    (p := fun x => (width rs x : ℝ) * (Real.log 2 / 4))
    (fun _ _ => by positivity)
    (by simp [sum_const, nsmul_eq_mul, h2b.ne'])
    (fun _ _ => trivial)
  simp only [smul_eq_mul] at hconv
  have hmean_arg : ∑ x : Cube b, (1 : ℝ) / (2 : ℝ) ^ b * ((width rs x : ℝ) * (Real.log 2 / 4)) =
      meanWidth rs * (Real.log 2 / 4) := by
    rw [meanWidth, ← mul_sum, ← sum_mul]
    ring
  rw [hmean_arg] at hconv
  have hexp_bound : Real.exp (meanWidth rs * (Real.log 2 / 4)) ≤
      (ts.length : ℝ) * (3 / 2 : ℝ) ^ p := by
    calc
      Real.exp (meanWidth rs * (Real.log 2 / 4))
          ≤ ∑ x : Cube b, (1 : ℝ) / (2 : ℝ) ^ b *
              Real.exp ((width rs x : ℝ) * (Real.log 2 / 4)) := hconv
      _ = (1 : ℝ) / (2 : ℝ) ^ b * ∑ x : Cube b, (2 : ℝ) ^ ((width rs x : ℝ) / 4) := by
            rw [mul_sum]
            exact sum_congr rfl fun x _ => by rw [hexp_eq]
      _ ≤ (1 : ℝ) / (2 : ℝ) ^ b * ((ts.length : ℝ) * ((2 : ℝ) ^ b * (3 / 2 : ℝ) ^ p)) := by
            gcongr
      _ = (ts.length : ℝ) * (3 / 2 : ℝ) ^ p := by field_simp
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_bound
  rw [Real.log_exp, Real.log_mul hlen_pos.ne' (by positivity), Real.log_pow] at hlog
  rw [Real.logb, Real.logb]
  have h4 : (0 : ℝ) < Real.log 2 / 4 := by positivity
  rw [← le_div_iff₀ h4] at hlog
  calc
    meanWidth rs ≤ (Real.log ts.length + p * Real.log (3 / 2)) / (Real.log 2 / 4) := hlog
    _ = 4 * (Real.log ts.length / Real.log 2 + p * (Real.log (3 / 2) / Real.log 2)) := by
        field_simp

/-- Full Theorem 12 query-bias inequality (`query-bias` in Paper.typ):
    for any `M ≥ 1` output bits computed by adaptive trees of at most `p`
    OR-of-literals queries (`1 ≤ p ≤ b`) and any collection `S` of `K ≥ 1` strings,
    `|Pr_even(Y ∈ S) - Pr_odd(Y ∈ S)| ≤ (16 p log₂(2 K b / p) + 9 p + 8 log₂ M) / b`. -/
theorem adaptive_query_bias (hb : 0 < b) (p : ℕ) (hp : 1 ≤ p) (hpb : p ≤ b)
    (ts : List (QueryTree b p)) (hts : ts ≠ [])
    (S : Finset (List Bool)) (hS : S.Nonempty) :
    let rs := ts.map compileTree
    |prob false (accepted rs S) - prob true (accepted rs S)| ≤
      (16 * p * Real.logb 2 (2 * S.card * b / p) + 9 * p + 8 * Real.logb 2 ts.length) / b := by
  intro rs
  have hp0 : 0 < p := hp
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp0
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hSR : (1 : ℝ) ≤ S.card := Nat.one_le_cast.mpr hS.card_pos
  have hpbR : (p : ℝ) ≤ b := Nat.cast_le.mpr hpb
  have harg : (2 : ℝ) ≤ 2 * S.card * b / p := by
    rw [le_div_iff₀ hpR]
    nlinarith
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (2 * S.card * b / p) := by
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (2 * S.card * b / p) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) harg
  let a : ℝ := 8 * p * Real.logb 2 (2 * S.card * b / p)
  have ha : 0 < a := by
    dsimp only [a]
    nlinarith
  have hqb := query_bias hb rs S majPred a ha p hp0
    (fun y _ => per_string_tail p hp0 ts y a)
  have hpow : (2 : ℝ) ^ (-a / (8 * p)) = (p : ℝ) / (2 * S.card * b) := by
    have hexp : -a / (8 * p) = -Real.logb 2 (2 * S.card * b / p) := by
      dsimp only [a]; field_simp
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    field_simp
  have hterm1 : 2 * (S.card : ℝ) * (2 : ℝ) ^ (-a / (8 * p)) = (p : ℝ) / b := by
    rw [hpow]
    have hSne : (S.card : ℝ) ≠ 0 := by linarith
    field_simp
  have hlog32 : Real.logb 2 (3 / 2) ≤ 1 := by
    calc
      Real.logb 2 (3 / 2) ≤ Real.logb 2 2 :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  have hmw := meanWidth_le p ts hts
  rw [hterm1] at hqb
  refine hqb.trans ?_
  rw [show (p : ℝ) / b + 2 * (a + meanWidth rs) / b = (p + 2 * a + 2 * meanWidth rs) / b by ring]
  apply div_le_div_of_nonneg_right _ hbR.le
  dsimp only [a]
  nlinarith

#check run_compileTree_fst
#check output_compileTree
#check query_moment
#check tree_moment
#check supermartingale
#check per_string_tail
#check meanWidth_le
#check adaptive_query_bias
#print axioms run_compileTree_fst
#print axioms per_string_tail
#print axioms meanWidth_le
#print axioms adaptive_query_bias
end Multi.QueryTail
