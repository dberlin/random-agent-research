module
public import Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# 4-Variable First-Order Logic (`FO4`) and Bijective Pebble Game Preservation

This file formalizes:
1. 4-variable first-order logic (`FO4`) with quantifier depth (`qdepth`), semantics (`eval`),
   and derived connectives (`or`, `imp`, `iff`, `all`, `top`, `bot`, `ne`, `bigAnd`, `bigOr`).
2. Preservation of `FO4` formulas by winning positions in the uncolored bijective `m`-pebble
   game (`fo4_preserved_by_bijective_game`), together with 1-variable and 2-variable corollaries
   for `m ≥ 4`.
3. Reusable subcubic degree formulas (`degEq1`, `degEq2`, `degEq3`), degree-2 internal walk
   formulas (`walkDeg2`), shortest degree-2 path link formulas (`link`), and binary relation
   composition (`compBin`).
-/

@[expose] public section

namespace WlTransfer

/-! ### 4-Variable First-Order Logic (`FO4`) -/

/-- Syntax of 4-variable first-order logic over graphs. -/
inductive FO4 : Type
  | eq (i j : Fin 4) : FO4
  | adj (i j : Fin 4) : FO4
  | not (φ : FO4) : FO4
  | and (φ ψ : FO4) : FO4
  | ex (i : Fin 4) (φ : FO4) : FO4

namespace FO4

/-- Quantifier depth of an `FO4` formula. -/
def qdepth : FO4 → ℕ
  | .eq _ _ => 0
  | .adj _ _ => 0
  | .not φ => φ.qdepth
  | .and φ ψ => max φ.qdepth ψ.qdepth
  | .ex _ φ => φ.qdepth + 1

/-- Satisfaction of an `FO4` formula in a simple graph `G` under variable assignment `env`. -/
def eval {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) : FO4 → Prop
  | .eq i j => env i = env j
  | .adj i j => G.Adj (env i) (env j)
  | .not φ => ¬ φ.eval G env
  | .and φ ψ => φ.eval G env ∧ ψ.eval G env
  | .ex i φ => ∃ v : V, φ.eval G (Function.update env i v)

@[simp]
lemma eval_eq {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) (i j : Fin 4) :
    (FO4.eq i j).eval G env ↔ env i = env j :=
  Iff.rfl

@[simp]
lemma eval_adj {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) (i j : Fin 4) :
    (FO4.adj i j).eval G env ↔ G.Adj (env i) (env j) :=
  Iff.rfl

@[simp]
lemma eval_not {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) (φ : FO4) :
    (FO4.not φ).eval G env ↔ ¬ φ.eval G env :=
  Iff.rfl

@[simp]
lemma eval_and {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) (φ ψ : FO4) :
    (FO4.and φ ψ).eval G env ↔ φ.eval G env ∧ ψ.eval G env :=
  Iff.rfl

@[simp]
lemma eval_ex {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) (i : Fin 4) (φ : FO4) :
    (FO4.ex i φ).eval G env ↔ ∃ v : V, φ.eval G (Function.update env i v) :=
  Iff.rfl

/-! #### Derived Connectives -/

/-- Disjunction `φ ∨ ψ`. -/
def or (φ ψ : FO4) : FO4 :=
  .not (.and (.not φ) (.not ψ))

/-- Implication `φ → ψ`. -/
def imp (φ ψ : FO4) : FO4 :=
  .or (.not φ) ψ

/-- Biconditional `φ ↔ ψ`. -/
def iff (φ ψ : FO4) : FO4 :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Universal quantification `∀ x_i, φ`. -/
def all (i : Fin 4) (φ : FO4) : FO4 :=
  .not (.ex i (.not φ))

/-- Logical truth `⊤`. -/
def top : FO4 :=
  .eq 0 0

/-- Logical falsehood `⊥`. -/
def bot : FO4 :=
  .not .top

/-- Disequality `x_i ≠ x_j`. -/
def ne (i j : Fin 4) : FO4 :=
  .not (.eq i j)

/-- Finite conjunction of a list of formulas. -/
def bigAnd : List FO4 → FO4
  | [] => .top
  | φ :: rest => .and φ (bigAnd rest)

/-- Finite disjunction of a list of formulas. -/
def bigOr : List FO4 → FO4
  | [] => .bot
  | φ :: rest => .or φ (bigOr rest)

@[simp]
lemma eval_or {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) (φ ψ : FO4) :
    (φ.or ψ).eval G env ↔ φ.eval G env ∨ ψ.eval G env := by
  simp only [FO4.or, eval_not, eval_and]
  by_cases h : φ.eval G env <;> simp [h]

@[simp]
lemma eval_imp {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) (φ ψ : FO4) :
    (φ.imp ψ).eval G env ↔ (φ.eval G env → ψ.eval G env) := by
  simp [FO4.imp, imp_iff_not_or]

@[simp]
lemma eval_iff {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) (φ ψ : FO4) :
    (φ.iff ψ).eval G env ↔ (φ.eval G env ↔ ψ.eval G env) := by
  simp [FO4.iff, iff_iff_implies_and_implies]

@[simp]
lemma eval_all {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) (i : Fin 4) (φ : FO4) :
    (FO4.all i φ).eval G env ↔ ∀ v : V, φ.eval G (Function.update env i v) := by
  simp [FO4.all]

@[simp]
lemma eval_top {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) :
    FO4.top.eval G env ↔ True := by
  simp [FO4.top]

@[simp]
lemma eval_bot {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) :
    FO4.bot.eval G env ↔ False := by
  simp [FO4.bot]

@[simp]
lemma eval_ne {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) (i j : Fin 4) :
    (FO4.ne i j).eval G env ↔ env i ≠ env j :=
  Iff.rfl

@[simp]
lemma eval_bigAnd {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) :
    ∀ l : List FO4, (FO4.bigAnd l).eval G env ↔ ∀ φ ∈ l, φ.eval G env
  | [] => by simp [FO4.bigAnd]
  | φ :: rest => by simp [FO4.bigAnd, eval_bigAnd G env rest]

@[simp]
lemma eval_bigOr {V : Type*} (G : SimpleGraph V) (env : Fin 4 → V) :
    ∀ l : List FO4, (FO4.bigOr l).eval G env ↔ ∃ φ ∈ l, φ.eval G env
  | [] => by simp [FO4.bigOr]
  | φ :: rest => by simp [FO4.bigOr, eval_bigOr G env rest]

end FO4

/-! ### Bijective `m`-Pebble Game Preservation -/

section BijectiveGamePreservation

variable {V₀ V₁ : Type*}

/-- Every winning position of depth `φ.qdepth` in the uncolored bijective `m`-pebble game
preserves the truth value of `φ : FO4` on any 4 distinct pebble slots. -/
theorem fo4_preserved_by_bijective_game
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    {m : ℕ} (pos : Fin m → Option (V₀ × V₁))
    (slots : Fin 4 → Fin m) (hslots : Function.Injective slots)
    (env₀ : Fin 4 → V₀) (env₁ : Fin 4 → V₁)
    (hmatch : ∀ i : Fin 4, pos (slots i) = some (env₀ i, env₁ i))
    (φ : FO4) (hwin : DuplicatorWinsNUncolored G₀ G₁ m φ.qdepth pos) :
    φ.eval G₀ env₀ ↔ φ.eval G₁ env₁ := by
  induction φ generalizing pos env₀ env₁ with
  | eq i j =>
      exact (hwin.isPartialIso (slots i) (slots j) (env₀ i) (env₀ j) (env₁ i) (env₁ j)
        (hmatch i) (hmatch j)).1
  | adj i j =>
      exact (hwin.isPartialIso (slots i) (slots j) (env₀ i) (env₀ j) (env₁ i) (env₁ j)
        (hmatch i) (hmatch j)).2.1
  | not φ ih =>
      exact not_congr (ih pos env₀ env₁ hmatch hwin)
  | and φ ψ ihφ ihψ =>
      have hφ : DuplicatorWinsNUncolored G₀ G₁ m φ.qdepth pos :=
        DuplicatorWinsN_mono (Nat.le_max_left _ _) hwin
      have hψ : DuplicatorWinsNUncolored G₀ G₁ m ψ.qdepth pos :=
        DuplicatorWinsN_mono (Nat.le_max_right _ _) hwin
      exact and_congr (ihφ pos env₀ env₁ hmatch hφ) (ihψ pos env₀ env₁ hmatch hψ)
  | ex i φ ih =>
      obtain ⟨f, hf⟩ := hwin.2 (slots i)
      have hstep : ∀ x : V₀,
          φ.eval G₀ (Function.update env₀ i x) ↔ φ.eval G₁ (Function.update env₁ i (f x)) := by
        intro x
        refine ih (Function.update pos (slots i) (some (x, f x)))
          (Function.update env₀ i x) (Function.update env₁ i (f x)) ?_ (hf x)
        intro j
        by_cases hji : j = i
        · subst hji
          simp
        · have hne : slots j ≠ slots i := fun h => hji (hslots h)
          simp [hji, hne, hmatch j]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨f x, (hstep x).1 hx⟩
      · rintro ⟨y, hy⟩
        refine ⟨f.symm y, (hstep (f.symm y)).2 ?_⟩
        simpa using hy

/-- Populate a single pebble slot `s` with `(x₀, y₀)` using one round of the bijective game. -/
lemma populate_slot {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    {m n : ℕ} {pos : Fin m → Option (V₀ × V₁)}
    (hwin : DuplicatorWinsNUncolored G₀ G₁ m (n + 1) pos)
    (s : Fin m) (x₀ : V₀) :
    ∃ y₀ : V₁, DuplicatorWinsNUncolored G₀ G₁ m n (Function.update pos s (some (x₀, y₀))) := by
  obtain ⟨f, hf⟩ := hwin.2 s
  exact ⟨f x₀, hf x₀⟩

/-- Populate a list of pebble slots with `x₀` using `l.length` rounds of the bijective game,
preserving all slots outside `l`. -/
lemma populate_slots {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    {m n : ℕ} (x₀ : V₀) :
    ∀ (l : List (Fin m)) (pos : Fin m → Option (V₀ × V₁)),
      DuplicatorWinsNUncolored G₀ G₁ m (n + l.length) pos →
      ∃ pos' : Fin m → Option (V₀ × V₁),
        DuplicatorWinsNUncolored G₀ G₁ m n pos' ∧
        (∀ s ∉ l, pos' s = pos s) ∧
        (∀ s ∈ l, ∃ y : V₁, pos' s = some (x₀, y))
  | [], pos, hwin => ⟨pos, hwin, fun _ _ => rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | s :: rest, pos, hwin => by
      have hwin' : DuplicatorWinsNUncolored G₀ G₁ m ((n + rest.length) + 1) pos := by
        simpa [List.length_cons, Nat.add_assoc] using hwin
      obtain ⟨y₀, hstep⟩ := populate_slot hwin' s x₀
      obtain ⟨pos', hwin'', hpres, hpop⟩ :=
        populate_slots x₀ rest (Function.update pos s (some (x₀, y₀))) hstep
      refine ⟨pos', hwin'', ?_, ?_⟩
      · intro t ht
        have hts : t ≠ s := fun h => ht (by simp [h])
        have htrest : t ∉ rest := fun h => ht (by simp [h])
        rw [hpres t htrest, Function.update_of_ne hts]
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | htrest
        · by_cases hsrest : t ∈ rest
          · exact hpop t hsrest
          · refine ⟨y₀, ?_⟩
            rw [hpres t hsrest, Function.update_self]
        · exact hpop t htrest

/-- Unary preservation corollary: if Duplicator wins the uncolored bijective `m`-pebble game
(`m ≥ 4`) from `pos` with `pos s = some (x, y)`, then every `FO4` formula whose semantics
depends only on variable `0` has the same truth value at `x` in `G₀` and `y` in `G₁`. -/
theorem fo4_preserved_unary
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    {m : ℕ} (hm : 4 ≤ m) (pos : Fin m → Option (V₀ × V₁))
    (hwin : DuplicatorWinsUncolored G₀ G₁ m pos)
    (s : Fin m) (x : V₀) (y : V₁) (hs : pos s = some (x, y))
    (φ : FO4)
    (hdep₁ : ∀ env env' : Fin 4 → V₁, env 0 = env' 0 → (φ.eval G₁ env ↔ φ.eval G₁ env')) :
    φ.eval G₀ (fun _ => x) ↔ φ.eval G₁ (fun _ => y) := by
  let e : Fin m ≃ Fin m := Equiv.swap (Fin.castLE hm 0) s
  let slots : Fin 4 → Fin m := fun i => e (Fin.castLE hm i)
  have hslots : Function.Injective slots := e.injective.comp (Fin.castLE_injective hm)
  have hslot0 : slots 0 = s := by simp [slots, e]
  let rest : List (Fin m) := [slots 1, slots 2, slots 3]
  have hwin3 : DuplicatorWinsNUncolored G₀ G₁ m (φ.qdepth + rest.length) pos :=
    hwin (φ.qdepth + rest.length)
  obtain ⟨pos', hwin', hpres, hpop⟩ := populate_slots x rest pos hwin3
  have hs0_notin : slots 0 ∉ rest := by
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h) <;> exact absurd (hslots h) (by decide)
  have hpos0 : pos' (slots 0) = some (x, y) := by
    rw [hpres (slots 0) hs0_notin, hslot0, hs]
  obtain ⟨y₁, hy₁⟩ := hpop (slots 1) (by simp [rest])
  obtain ⟨y₂, hy₂⟩ := hpop (slots 2) (by simp [rest])
  obtain ⟨y₃, hy₃⟩ := hpop (slots 3) (by simp [rest])
  let env₁ : Fin 4 → V₁ := fun
    | 0 => y
    | 1 => y₁
    | 2 => y₂
    | 3 => y₃
  have hmatch : ∀ i : Fin 4, pos' (slots i) = some (x, env₁ i) := by
    intro i
    match i with
    | 0 => exact hpos0
    | 1 => exact hy₁
    | 2 => exact hy₂
    | 3 => exact hy₃
  have heq := fo4_preserved_by_bijective_game pos' slots hslots (fun _ => x) env₁ hmatch φ hwin'
  exact heq.trans (hdep₁ env₁ (fun _ => y) rfl)

/-- Binary preservation corollary: if Duplicator wins the uncolored bijective `m`-pebble game
(`m ≥ 4`) from `pos` with `pos s₁ = some (x₁, y₁)` and `pos s₂ = some (x₂, y₂)` (`s₁ ≠ s₂`),
then every `FO4` formula whose semantics depends only on variables `0` and `1` has the same
truth value at `(x₁, x₂)` in `G₀` and `(y₁, y₂)` in `G₁`. -/
theorem fo4_preserved_binary
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    {m : ℕ} (hm : 4 ≤ m) (pos : Fin m → Option (V₀ × V₁))
    (hwin : DuplicatorWinsUncolored G₀ G₁ m pos)
    (s₁ s₂ : Fin m) (hne : s₁ ≠ s₂)
    (x₁ x₂ : V₀) (y₁ y₂ : V₁)
    (hs₁ : pos s₁ = some (x₁, y₁)) (hs₂ : pos s₂ = some (x₂, y₂))
    (φ : FO4)
    (hdep₀ : ∀ env env' : Fin 4 → V₀,
      env 0 = env' 0 → env 1 = env' 1 → (φ.eval G₀ env ↔ φ.eval G₀ env'))
    (hdep₁ : ∀ env env' : Fin 4 → V₁,
      env 0 = env' 0 → env 1 = env' 1 → (φ.eval G₁ env ↔ φ.eval G₁ env'))
    (env₀ : Fin 4 → V₀) (env₁ : Fin 4 → V₁)
    (h0₀ : env₀ 0 = x₁) (h1₀ : env₀ 1 = x₂)
    (h0₁ : env₁ 0 = y₁) (h1₁ : env₁ 1 = y₂) :
    φ.eval G₀ env₀ ↔ φ.eval G₁ env₁ := by
  let e₁ : Fin m ≃ Fin m := Equiv.swap (Fin.castLE hm 0) s₁
  let e₂ : Fin m ≃ Fin m := Equiv.swap (e₁ (Fin.castLE hm 1)) s₂
  let slots : Fin 4 → Fin m := fun i => e₂ (e₁ (Fin.castLE hm i))
  have hslots : Function.Injective slots :=
    e₂.injective.comp (e₁.injective.comp (Fin.castLE_injective hm))
  have he₁0 : e₁ (Fin.castLE hm 0) = s₁ := by simp [e₁]
  have hne1 : s₁ ≠ e₁ (Fin.castLE hm 1) := by
    intro h
    have h' : e₁ (Fin.castLE hm 0) = e₁ (Fin.castLE hm 1) := he₁0.trans h
    have h'' : (0 : Fin 4) = 1 := Fin.castLE_injective hm (e₁.injective h')
    exact absurd h'' (by decide)
  have hslot0 : slots 0 = s₁ := by
    simp [slots, he₁0, e₂, Equiv.swap_apply_of_ne_of_ne hne1 hne]
  have hslot1 : slots 1 = s₂ := by
    simp [slots, e₂]
  let rest : List (Fin m) := [slots 2, slots 3]
  have hwin2 : DuplicatorWinsNUncolored G₀ G₁ m (φ.qdepth + rest.length) pos :=
    hwin (φ.qdepth + rest.length)
  obtain ⟨pos', hwin', hpres, hpop⟩ := populate_slots x₁ rest pos hwin2
  have hs0_notin : slots 0 ∉ rest := by
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h) <;> exact absurd (hslots h) (by decide)
  have hs1_notin : slots 1 ∉ rest := by
    simp only [rest, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h) <;> exact absurd (hslots h) (by decide)
  have hpos0 : pos' (slots 0) = some (x₁, y₁) := by
    rw [hpres (slots 0) hs0_notin, hslot0, hs₁]
  have hpos1 : pos' (slots 1) = some (x₂, y₂) := by
    rw [hpres (slots 1) hs1_notin, hslot1, hs₂]
  obtain ⟨y₃, hy₃⟩ := hpop (slots 2) (by simp [rest])
  obtain ⟨y₄, hy₄⟩ := hpop (slots 3) (by simp [rest])
  let env₀' : Fin 4 → V₀ := fun
    | 0 => x₁
    | 1 => x₂
    | 2 => x₁
    | 3 => x₁
  let env₁' : Fin 4 → V₁ := fun
    | 0 => y₁
    | 1 => y₂
    | 2 => y₃
    | 3 => y₄
  have hmatch : ∀ i : Fin 4, pos' (slots i) = some (env₀' i, env₁' i) := by
    intro i
    match i with
    | 0 => exact hpos0
    | 1 => exact hpos1
    | 2 => exact hy₃
    | 3 => exact hy₄
  have heq := fo4_preserved_by_bijective_game pos' slots hslots env₀' env₁' hmatch φ hwin'
  have h₀ : φ.eval G₀ env₀ ↔ φ.eval G₀ env₀' :=
    hdep₀ env₀ env₀' h0₀ h1₀
  have h₁ : φ.eval G₁ env₁' ↔ φ.eval G₁ env₁ :=
    hdep₁ env₁' env₁ h0₁.symm h1₁.symm
  exact h₀.trans (heq.trans h₁)

end BijectiveGamePreservation

/-! ### Subcubic Degree, Walk, Link, and Composition Formulas -/

namespace FO4

/-- Choose a third variable in `Fin 4` distinct from both `x` and `y`. -/
def thirdVar (x y : Fin 4) : Fin 4 :=
  if x + 1 ≠ y then x + 1 else x + 2

lemma thirdVar_ne_left (x y : Fin 4) : thirdVar x y ≠ x := by
  revert x y; decide

lemma thirdVar_ne_right (x y : Fin 4) : thirdVar x y ≠ y := by
  revert x y; decide

private lemma fin4_add_ne_self_1 (i : Fin 4) : i + 1 ≠ i := by revert i; decide
private lemma fin4_add_ne_self_2 (i : Fin 4) : i + 2 ≠ i := by revert i; decide
private lemma fin4_add_ne_self_3 (i : Fin 4) : i + 3 ≠ i := by revert i; decide
private lemma fin4_add_1_ne_2 (i : Fin 4) : i + 1 ≠ i + 2 := by revert i; decide
private lemma fin4_add_1_ne_3 (i : Fin 4) : i + 1 ≠ i + 3 := by revert i; decide
private lemma fin4_add_2_ne_3 (i : Fin 4) : i + 2 ≠ i + 3 := by revert i; decide

/-! #### Degree Formulas (`degEq1`, `degEq2`, `degEq3`) -/

/-- `FO4` formula expressing that variable `i` has degree exactly `1`. -/
def degEq1 (i : Fin 4) : FO4 :=
  let a := i + 1
  let b := i + 2
  .ex a (.and (.adj i a) (.all b (.imp (.adj i b) (.eq b a))))

/-- `FO4` formula expressing that variable `i` has degree exactly `2`. -/
def degEq2 (i : Fin 4) : FO4 :=
  let a := i + 1
  let b := i + 2
  let c := i + 3
  .ex a (.ex b (.bigAnd [
    .ne a b,
    .adj i a,
    .adj i b,
    .all c (.imp (.adj i c) (.or (.eq c a) (.eq c b)))
  ]))

/-- `FO4` formula expressing that variable `i` has at least `3` distinct neighbors
(hence degree exactly `3` on subcubic graphs). -/
def degEq3 (i : Fin 4) : FO4 :=
  let a := i + 1
  let b := i + 2
  let c := i + 3
  .ex a (.ex b (.ex c (.bigAnd [
    .ne a b,
    .ne a c,
    .ne b c,
    .adj i a,
    .adj i b,
    .adj i c
  ])))

theorem eval_degEq1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin 4) (env : Fin 4 → V) :
    (FO4.degEq1 i).eval G env ↔ G.degree (env i) = 1 := by
  have h1 : i ≠ i + 1 := (fin4_add_ne_self_1 i).symm
  have h2 : i ≠ i + 2 := (fin4_add_ne_self_2 i).symm
  have h12 : i + 1 ≠ i + 2 := fin4_add_1_ne_2 i
  simp only [degEq1, eval_ex, eval_and, eval_adj, eval_all, eval_imp, eval_eq,
    Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h12]
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha, huniq⟩
    refine ⟨a, ?_⟩
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hw => huniq w hw, fun hw => hw ▸ ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, ?_⟩
    · have : a ∈ G.neighborFinset (env i) := by rw [ha]; exact Finset.mem_singleton_self a
      exact (G.mem_neighborFinset _ _).mp this
    · intro w hw
      have : w ∈ G.neighborFinset (env i) := (G.mem_neighborFinset _ _).mpr hw
      rw [ha] at this
      exact Finset.mem_singleton.mp this

theorem eval_degEq2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin 4) (env : Fin 4 → V) :
    (FO4.degEq2 i).eval G env ↔ G.degree (env i) = 2 := by
  have h1 : i ≠ i + 1 := (fin4_add_ne_self_1 i).symm
  have h2 : i ≠ i + 2 := (fin4_add_ne_self_2 i).symm
  have h3 : i ≠ i + 3 := (fin4_add_ne_self_3 i).symm
  have h12 : i + 1 ≠ i + 2 := fin4_add_1_ne_2 i
  have h13 : i + 1 ≠ i + 3 := fin4_add_1_ne_3 i
  have h23 : i + 2 ≠ i + 3 := fin4_add_2_ne_3 i
  simp only [degEq2, eval_ex, eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, eval_ne, eval_adj, eval_all, eval_imp, eval_or, eval_eq,
    Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h3, Function.update_of_ne h12, Function.update_of_ne h13,
    Function.update_of_ne h23]
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_two]
  constructor
  · rintro ⟨a, b, hab, ha, hb, hall⟩
    refine ⟨a, b, hab, ?_⟩
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hw => hall w hw, fun hw => hw.elim (fun h => h ▸ ha) (fun h => h ▸ hb)⟩
  · rintro ⟨a, b, hab, hset⟩
    refine ⟨a, b, hab, ?_, ?_, ?_⟩
    · have : a ∈ G.neighborFinset (env i) := by rw [hset]; simp
      exact (G.mem_neighborFinset _ _).mp this
    · have : b ∈ G.neighborFinset (env i) := by rw [hset]; simp
      exact (G.mem_neighborFinset _ _).mp this
    · intro w hw
      have : w ∈ G.neighborFinset (env i) := (G.mem_neighborFinset _ _).mpr hw
      rw [hset] at this
      simpa using this

theorem eval_degEq3_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin 4) (env : Fin 4 → V) :
    (FO4.degEq3 i).eval G env ↔ 3 ≤ G.degree (env i) := by
  have h1 : i ≠ i + 1 := (fin4_add_ne_self_1 i).symm
  have h2 : i ≠ i + 2 := (fin4_add_ne_self_2 i).symm
  have h3 : i ≠ i + 3 := (fin4_add_ne_self_3 i).symm
  have h12 : i + 1 ≠ i + 2 := fin4_add_1_ne_2 i
  have h13 : i + 1 ≠ i + 3 := fin4_add_1_ne_3 i
  have h23 : i + 2 ≠ i + 3 := fin4_add_2_ne_3 i
  simp only [degEq3, eval_ex, eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, eval_ne, eval_adj,
    Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h3, Function.update_of_ne h12, Function.update_of_ne h13,
    Function.update_of_ne h23]
  rw [← G.card_neighborFinset_eq_degree]
  constructor
  · rintro ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
    have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset (env i) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [G.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hcard : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    exact hcard ▸ Finset.card_le_card hsub
  · intro hcard
    obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hscard
    refine ⟨a, b, c, hab, hac, hbc, ?_, ?_, ?_⟩
    · exact (G.mem_neighborFinset _ _).mp (hs (by simp))
    · exact (G.mem_neighborFinset _ _).mp (hs (by simp))
    · exact (G.mem_neighborFinset _ _).mp (hs (by simp))

theorem eval_degEq3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsub : ∀ v, G.degree v ≤ 3)
    (i : Fin 4) (env : Fin 4 → V) :
    (FO4.degEq3 i).eval G env ↔ G.degree (env i) = 3 := by
  rw [eval_degEq3_ge]
  have hle := hsub (env i)
  omega

/-! #### Degree-2 Internal Walks (`walkDeg2`) and Links (`link`) -/

/-- `FO4` formula expressing the existence of a walk of length `t` from `x` to `y`
whose internal vertices all have degree `2`. -/
def walkDeg2 : ℕ → Fin 4 → Fin 4 → FO4
  | 0, x, y => .eq x y
  | 1, x, y => .adj x y
  | t + 2, x, y =>
      let z := thirdVar x y
      .ex z (.bigAnd [.adj x z, degEq2 z, walkDeg2 (t + 1) z y])

private lemma walk_support_tail_dropLast_cons {V : Type*} {G : SimpleGraph V}
    {u w v : V} (h : G.Adj u w) (q : G.Walk w v) (hq : 0 < q.length) :
    (SimpleGraph.Walk.cons h q).support.tail.dropLast = w :: q.support.tail.dropLast := by
  cases q with
  | nil => simp at hq
  | cons h' q' =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q')

private lemma walk_length_one_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hlen : p.length = 1) : G.Adj u v := by
  cases p with
  | nil => simp at hlen
  | cons h q =>
      have hq : q.length = 0 := by simpa using hlen
      cases SimpleGraph.Walk.eq_of_length_eq_zero hq
      exact h

private lemma walk_length_succ_succ_split {V : Type*} {G : SimpleGraph V} {u v : V} {t : ℕ}
    (p : G.Walk u v) (hlen : p.length = t + 2) :
    ∃ (w : V) (_ : G.Adj u w) (q : G.Walk w v),
      q.length = t + 1 ∧ p.support.tail.dropLast = w :: q.support.tail.dropLast := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hxw q =>
      have hqlen : q.length = t + 1 := by simpa using hlen
      exact ⟨w, hxw, q, hqlen, walk_support_tail_dropLast_cons hxw q (by omega)⟩

theorem eval_walkDeg2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (t : ℕ) (x y : Fin 4), x ≠ y → ∀ (env : Fin 4 → V),
      (FO4.walkDeg2 t x y).eval G env ↔
        ∃ p : G.Walk (env x) (env y),
          p.length = t ∧ ∀ v ∈ p.support.tail.dropLast, G.degree v = 2
  | 0, x, y, _, env => by
      simp only [walkDeg2, eval_eq]
      constructor
      · intro h
        refine ⟨SimpleGraph.Walk.copy SimpleGraph.Walk.nil rfl h, by simp, by simp⟩
      · rintro ⟨p, hlen, _⟩
        exact SimpleGraph.Walk.eq_of_length_eq_zero hlen
  | 1, x, y, _, env => by
      simp only [walkDeg2, eval_adj]
      constructor
      · intro h
        exact ⟨SimpleGraph.Walk.cons h .nil, by simp, by simp⟩
      · rintro ⟨p, hlen, _⟩
        exact walk_length_one_adj p hlen
  | t + 2, x, y, _, env => by
      have hzx : x ≠ thirdVar x y := (thirdVar_ne_left x y).symm
      have hzy : thirdVar x y ≠ y := thirdVar_ne_right x y
      simp only [walkDeg2, eval_ex, eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, eval_adj, eval_degEq2,
        Function.update_self, Function.update_of_ne hzx]
      constructor
      · rintro ⟨w, hxw, hdeg, hrest⟩
        obtain ⟨q', hq'len, hq'deg⟩ :=
          (eval_walkDeg2 G (t + 1) (thirdVar x y) y hzy (Function.update env (thirdVar x y) w)).mp hrest
        let q : G.Walk w (env y) :=
          q'.copy (Function.update_self (thirdVar x y) w env)
            (Function.update_of_ne hzy.symm w env)
        have hqlen : q.length = t + 1 := by simpa [q] using hq'len
        have hqdeg : ∀ v ∈ q.support.tail.dropLast, G.degree v = 2 := by
          simpa [q] using hq'deg
        refine ⟨SimpleGraph.Walk.cons hxw q, by simp [hqlen], ?_⟩
        rw [walk_support_tail_dropLast_cons hxw q (by omega)]
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · rwa [Function.update_self] at hdeg
        · exact hqdeg v hv'
      · rintro ⟨p, hplen, hpdeg⟩
        obtain ⟨w, hxw, q, hqlen, hsupp⟩ := walk_length_succ_succ_split p hplen
        rw [hsupp] at hpdeg
        refine ⟨w, hxw, ?_, ?_⟩
        · rw [Function.update_self]
          exact hpdeg w List.mem_cons_self
        refine (eval_walkDeg2 G (t + 1) (thirdVar x y) y hzy
          (Function.update env (thirdVar x y) w)).mpr ?_
        let q' : G.Walk (Function.update env (thirdVar x y) w (thirdVar x y))
            (Function.update env (thirdVar x y) w y) :=
          q.copy (Function.update_self (thirdVar x y) w env).symm
            (Function.update_of_ne hzy.symm w env).symm
        exact ⟨q', by simpa [q'] using hqlen, by
          simpa [q'] using fun v hv => hpdeg v (List.mem_cons_of_mem _ hv)⟩

/-- `FO4` formula expressing that `x` and `y` are distinct, connected by a degree-2 internal
walk of length `t`, and have no shorter degree-2 internal walk of length `1 ≤ s < t`. -/
def link (t : ℕ) (x y : Fin 4) : FO4 :=
  .bigAnd [
    .ne x y,
    walkDeg2 t x y,
    .bigAnd (((List.range (t - 1)).map (· + 1)).map fun s => .not (walkDeg2 s x y))
  ]

private lemma mem_tail_dropLast_of_mem_ne {α : Type*} :
    ∀ (l : List α) {u v w : α},
      l.head? = some u → l.getLast? = some v → w ∈ l → w ≠ u → w ≠ v →
      w ∈ l.tail.dropLast
  | [], _, _, _, hhead, _, _, _, _ => by simp at hhead
  | [a], u, _, w, hhead, _, hmem, hwu, _ => by
      simp at hhead hmem
      exact absurd (hmem.trans hhead) hwu
  | a :: b :: rest, u, v, w, hhead, hlast, hmem, hwu, hwv => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hw' : w ∈ b :: rest := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hwu
        · exact h
      have hlast' : (b :: rest).getLast (List.cons_ne_nil b rest) = v := by
        have : (a :: b :: rest).getLast? = some ((b :: rest).getLast (List.cons_ne_nil b rest)) := by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a (b :: rest))]
          rfl
        rw [this] at hlast
        exact Option.some.inj hlast
      have hsplit : (b :: rest).dropLast ++ [(b :: rest).getLast (List.cons_ne_nil b rest)] =
          b :: rest := List.dropLast_append_getLast (List.cons_ne_nil b rest)
      rw [← hsplit, List.mem_append, List.mem_singleton, hlast'] at hw'
      rcases hw' with h | h
      · simpa using h
      · exact absurd h hwv

private lemma walk_support_head? {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.head? = some u := by
  cases p <;> rfl

private lemma walk_support_getLast? {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.getLast? = some v := by
  rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil p),
    SimpleGraph.Walk.getLast_support]

private lemma isPath_internal_ne_endpoints {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {w : V} (hw : w ∈ p.support.tail.dropLast) :
    w ≠ u ∧ w ≠ v := by
  have hnodup : p.support.Nodup := hp.support_nodup
  cases p with
  | nil => simp at hw
  | @cons _ b _ h q =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hw hnodup
      have hw_q : w ∈ q.support := List.mem_of_mem_dropLast hw
      have hwu : w ≠ u := fun h => by
        subst h
        exact (List.nodup_cons.mp hnodup).1 hw_q
      have hqnodup : q.support.Nodup := (List.nodup_cons.mp hnodup).2
      have hsplit : q.support.dropLast ++ [q.support.getLast (SimpleGraph.Walk.support_ne_nil q)] =
          q.support := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil q)
      rw [← hsplit, SimpleGraph.Walk.getLast_support] at hqnodup
      have hwv : w ≠ v := fun h => by
        subst h
        have hdisj := (List.nodup_append.mp hqnodup).2.2
        exact hdisj w hw w (List.mem_singleton_self w) rfl
      exact ⟨hwu, hwv⟩

theorem eval_link {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (ht : 1 ≤ t) (x y : Fin 4) (hxy : x ≠ y) (env : Fin 4 → V) :
    (FO4.link t x y).eval G env ↔
      env x ≠ env y ∧
      (∃ p : G.Walk (env x) (env y),
        p.IsPath ∧ p.length = t ∧ ∀ v ∈ p.support.tail.dropLast, G.degree v = 2) ∧
      (∀ s : ℕ, 1 ≤ s → s < t →
        ¬ ∃ q : G.Walk (env x) (env y),
          q.length = s ∧ ∀ v ∈ q.support.tail.dropLast, G.degree v = 2) := by
  simp only [link, eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, eval_ne, eval_walkDeg2 G t x y hxy,
    List.mem_map, List.mem_range, forall_exists_index, and_imp]
  have hshort :
      (∀ (φ : FO4) (s k : ℕ), k < t - 1 → k + 1 = s → (walkDeg2 s x y).not = φ → φ.eval G env) ↔
      (∀ s : ℕ, 1 ≤ s → s < t →
        ¬ ∃ q : G.Walk (env x) (env y),
          q.length = s ∧ ∀ v ∈ q.support.tail.dropLast, G.degree v = 2) := by
    constructor
    · intro h s hs1 hst
      have hmem : (walkDeg2 s x y).not.eval G env :=
        h _ s (s - 1) (by omega) (by omega) rfl
      simpa [eval_not, eval_walkDeg2 G s x y hxy] using hmem
    · rintro h _ _ k hk rfl rfl
      rw [eval_not, eval_walkDeg2 G (k + 1) x y hxy]
      exact h (k + 1) (by omega) (by omega)
  rw [hshort]
  constructor
  · rintro ⟨hne, ⟨p, hplen, hpdeg⟩, hmin⟩
    refine ⟨hne, ?_, hmin⟩
    let q := p.bypass
    have hqpath : q.IsPath := p.bypass_isPath
    have hqle : q.length ≤ t := hplen ▸ p.length_bypass_le_length
    have hqpos : 1 ≤ q.length := by
      by_contra h0
      have hq0 : q.length = 0 := by omega
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero hq0)
    have hqdeg : ∀ v ∈ q.support.tail.dropLast, G.degree v = 2 := by
      intro v hv
      have ⟨hvx, hvy⟩ := isPath_internal_ne_endpoints q hqpath hv
      have hv_in_q : v ∈ q.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
      have hv_in_p : v ∈ p.support := p.support_bypass_subset_support hv_in_q
      have hv_int : v ∈ p.support.tail.dropLast :=
        mem_tail_dropLast_of_mem_ne p.support
          (walk_support_head? p) (walk_support_getLast? p) hv_in_p hvx hvy
      exact hpdeg v hv_int
    have hqlen : q.length = t := by
      by_contra hne_t
      have hlt : q.length < t := by omega
      exact hmin q.length hqpos hlt ⟨q, rfl, hqdeg⟩
    exact ⟨q, hqpath, hqlen, hqdeg⟩
  · rintro ⟨hne, ⟨p, _, hplen, hpdeg⟩, hmin⟩
    exact ⟨hne, ⟨p, hplen, hpdeg⟩, hmin⟩

/-! #### Binary Relation Composition (`compBin`) -/

/-- Binary relation composition `∃ z, R₁ x z ∧ R₂ z y` using `z = thirdVar x y`. -/
def compBin (R₁ R₂ : Fin 4 → Fin 4 → FO4) (x y : Fin 4) : FO4 :=
  let z := thirdVar x y
  .ex z (.and (R₁ x z) (R₂ z y))

lemma eval_compBin {V : Type*} (G : SimpleGraph V)
    (R₁ R₂ : Fin 4 → Fin 4 → FO4) (x y : Fin 4) (env : Fin 4 → V) :
    (FO4.compBin R₁ R₂ x y).eval G env ↔
      ∃ v : V,
        (R₁ x (thirdVar x y)).eval G (Function.update env (thirdVar x y) v) ∧
        (R₂ (thirdVar x y) y).eval G (Function.update env (thirdVar x y) v) := by
  simp [compBin]

theorem eval_compBin_rel {V : Type*} (G : SimpleGraph V)
    (R₁ R₂ : Fin 4 → Fin 4 → FO4) (P₁ P₂ : V → V → Prop)
    (h₁ : ∀ a b : Fin 4, a ≠ b → ∀ env : Fin 4 → V, (R₁ a b).eval G env ↔ P₁ (env a) (env b))
    (h₂ : ∀ a b : Fin 4, a ≠ b → ∀ env : Fin 4 → V, (R₂ a b).eval G env ↔ P₂ (env a) (env b))
    (x y : Fin 4) (env : Fin 4 → V) :
    (FO4.compBin R₁ R₂ x y).eval G env ↔ ∃ v : V, P₁ (env x) v ∧ P₂ v (env y) := by
  have hzx : x ≠ thirdVar x y := (thirdVar_ne_left x y).symm
  have hzy : thirdVar x y ≠ y := thirdVar_ne_right x y
  rw [eval_compBin]
  refine exists_congr fun v => and_congr ?_ ?_
  · rw [h₁ x (thirdVar x y) hzx, Function.update_of_ne hzx, Function.update_self]
  · rw [h₂ (thirdVar x y) y hzy, Function.update_self, Function.update_of_ne hzy.symm]

end FO4

end WlTransfer
