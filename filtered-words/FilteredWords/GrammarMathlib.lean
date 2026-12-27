module

public import FilteredWords.Grammar

@[expose] public section

/-! # CNF grammars as Mathlib context-free grammars

The derivation-tree language `CNFGrammar.Generates` used in `Grammar.lean` agrees with Mathlib's
`ContextFreeGrammar.language` (rewriting of sentential forms) of the same grammar
(`mem_language_toCFG_iff`), under the standard Chomsky-normal-form condition that the start symbol
occurs on no right-hand side when `S → ε` is present (`StartFree`). Hence the target `Zgram` is the
weight of the words of the Mathlib language passing the test (`Zgram_eq_language`). -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset

namespace CNFGrammar

variable {N : Type} {T : Type*} [DecidableEq N] [DecidableEq T] (Γ : CNFGrammar N T)

/-- The rules `A → B C`, `A → a` and (if present) `S → ε` as Mathlib rules. -/
def cfgRules : Finset (ContextFreeRule T N) :=
  Γ.binR.image (fun r => ⟨r.1, [Symbol.nonterminal r.2.1, Symbol.nonterminal r.2.2]⟩) ∪
    Γ.termR.image (fun r => ⟨r.1, [Symbol.terminal r.2]⟩) ∪
    (if Γ.epsStart then {⟨Γ.start, []⟩} else ∅)

/-- The grammar as a Mathlib context-free grammar. -/
abbrev toCFG : ContextFreeGrammar T := ⟨N, Γ.start, Γ.cfgRules⟩

/-- The Chomsky-normal-form condition on `S → ε`: then `S` occurs on no right-hand side. -/
def StartFree : Prop := Γ.epsStart = true → ∀ r ∈ Γ.binR, r.2.1 ≠ Γ.start ∧ r.2.2 ≠ Γ.start

/-- Possibly empty derivations: a derivation tree, or the rule `S → ε`. -/
def DerivesE (A : N) (x : List T) : Prop :=
  Γ.Derives A x ∨ (A = Γ.start ∧ x = [] ∧ Γ.epsStart = true)

/-- A sentential form yields a word symbol by symbol. -/
inductive SeqD : List (Symbol T N) → List T → Prop
  | nil : SeqD [] []
  | term (a : T) {s : List (Symbol T N)} {x : List T} : SeqD s x → SeqD (Symbol.terminal a :: s) (a :: x)
  | nonterm {A : N} {s : List (Symbol T N)} {u x : List T} :
      Γ.DerivesE A u → SeqD s x → SeqD (Symbol.nonterminal A :: s) (u ++ x)

variable {Γ}

theorem derives_toCFG {A : N} {x : List T} (h : Γ.Derives A x) :
    Γ.toCFG.Derives [Symbol.nonterminal A] (x.map Symbol.terminal) := by
  induction h with
  | @term A a hm =>
    apply ContextFreeGrammar.Produces.single
    refine ⟨(⟨A, [Symbol.terminal a]⟩ : ContextFreeRule T N), ?_, ?_⟩
    · simp only [cfgRules, mem_union, mem_image]
      exact Or.inl (Or.inr ⟨(A, a), hm, rfl⟩)
    · exact ContextFreeRule.Rewrites.input_output
  | @bin A B C u v hm _ _ ihB ihC =>
    have step : Γ.toCFG.Produces [Symbol.nonterminal A]
        [Symbol.nonterminal B, Symbol.nonterminal C] := by
      refine ⟨(⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ : ContextFreeRule T N), ?_, ?_⟩
      · simp only [cfgRules, mem_union, mem_image]
        exact Or.inl (Or.inl ⟨(A, B, C), hm, rfl⟩)
      · exact ContextFreeRule.Rewrites.input_output
    refine step.trans_derives ?_
    rw [List.map_append]
    have h1 := ihB.append_right [Symbol.nonterminal C]
    have h2 := ihC.append_left (u.map Symbol.terminal)
    exact h1.trans h2

theorem seqD_map : ∀ x : List T, Γ.SeqD (x.map Symbol.terminal) x
  | [] => .nil
  | a :: x => .term a (seqD_map x)

theorem seqD_append_iff : ∀ {p q : List (Symbol T N)} {x : List T},
    Γ.SeqD (p ++ q) x ↔ ∃ x₁ x₂, x = x₁ ++ x₂ ∧ Γ.SeqD p x₁ ∧ Γ.SeqD q x₂
  | [], q, x => ⟨fun h => ⟨[], x, rfl, .nil, h⟩, by
      rintro ⟨x₁, x₂, rfl, h1, h2⟩
      cases h1
      exact h2⟩
  | Symbol.terminal a :: p, q, x => by
      constructor
      · intro h
        cases h with
        | term _ h =>
          obtain ⟨x₁, x₂, rfl, h1, h2⟩ := seqD_append_iff.mp h
          exact ⟨a :: x₁, x₂, rfl, .term a h1, h2⟩
      · rintro ⟨x₁, x₂, rfl, h1, h2⟩
        cases h1 with
        | term _ h1 => exact .term a (seqD_append_iff.mpr ⟨_, _, rfl, h1, h2⟩)
  | Symbol.nonterminal A :: p, q, x => by
      constructor
      · intro h
        cases h with
        | nonterm hA h =>
          obtain ⟨x₁, x₂, rfl, h1, h2⟩ := seqD_append_iff.mp h
          exact ⟨_ ++ x₁, x₂, (List.append_assoc _ _ _).symm, .nonterm hA h1, h2⟩
      · rintro ⟨x₁, x₂, rfl, h1, h2⟩
        cases h1 with
        | nonterm hA h1 =>
          rw [List.append_assoc]
          exact .nonterm hA (seqD_append_iff.mpr ⟨_, _, rfl, h1, h2⟩)

theorem seqD_single {A : N} {x : List T} :
    Γ.SeqD [Symbol.nonterminal A] x ↔ Γ.DerivesE A x := by
  constructor
  · intro h
    cases h with
    | nonterm hA h => cases h; simpa using hA
  · intro h
    simpa using SeqD.nonterm h SeqD.nil

theorem derivesE_of_rule (hS : Γ.StartFree) {r : ContextFreeRule T N} (hr : r ∈ Γ.toCFG.rules)
    {x : List T} (h : Γ.SeqD r.output x) : Γ.DerivesE r.input x := by
  change r ∈ Γ.cfgRules at hr
  simp only [cfgRules, mem_union, mem_image] at hr
  rcases hr with (⟨⟨A, B, C⟩, hm, rfl⟩ | ⟨⟨A, a⟩, hm, rfl⟩) | hr
  · cases h with
    | nonterm hB h =>
      cases h with
      | nonterm hC h =>
        cases h
        have nB : Γ.Derives B _ := hB.resolve_right (fun ⟨e, _, he⟩ => (hS he _ hm).1 e)
        have nC : Γ.Derives C _ := hC.resolve_right (fun ⟨e, _, he⟩ => (hS he _ hm).2 e)
        left
        simpa using Derives.bin hm nB nC
  · cases h with
    | term _ h => cases h; exact Or.inl (Derives.term hm)
  · by_cases he : Γ.epsStart = true
    · simp only [he, ite_true, mem_singleton] at hr
      subst hr
      cases h
      exact Or.inr ⟨rfl, rfl, he⟩
    · simp [he] at hr

theorem seqD_of_derives (hS : Γ.StartFree) {s : List (Symbol T N)} {x : List T}
    (h : Γ.toCFG.Derives s (x.map Symbol.terminal)) : Γ.SeqD s x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact seqD_map x
  | head hp _ ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    obtain ⟨x₁, x₂, rfl, h1, h2⟩ := seqD_append_iff.mp ih
    obtain ⟨y₁, y₂, rfl, h11, h12⟩ := seqD_append_iff.mp h1
    exact seqD_append_iff.mpr ⟨y₁ ++ y₂, x₂, rfl,
      seqD_append_iff.mpr ⟨y₁, y₂, rfl, h11, seqD_single.mpr (derivesE_of_rule hS hr h12)⟩, h2⟩

/-- **The derivation-tree language is Mathlib's context-free language** (standard CNF). -/
theorem mem_language_toCFG_iff (hS : Γ.StartFree) (x : List T) :
    x ∈ Γ.toCFG.language ↔ Γ.Generates x := by
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    have := seqD_single.mp (seqD_of_derives hS h)
    rcases this with h | ⟨_, rfl, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, he⟩
  · rintro (h | ⟨rfl, he⟩)
    · exact derives_toCFG h
    · apply ContextFreeGrammar.Produces.single
      refine ⟨(⟨Γ.start, []⟩ : ContextFreeRule T N), ?_, ?_⟩
      · simp [cfgRules, he]
      · exact ContextFreeRule.Rewrites.input_output

end CNFGrammar

open Classical in
/-- The target of note §1 with the language taken as Mathlib's `ContextFreeGrammar.language`. -/
theorem Zgram_eq_language {N : Type} [Fintype N] [DecidableEq N] {T : Type*} [Fintype T]
    [DecidableEq T] (Γ : CNFGrammar N T) (hS : Γ.StartFree) {F : Type*} [Field F] {n d : ℕ}
    (Mat : Fin n → T → Matrix (Fin d) (Fin d) F) {W : Type*} [AddCommGroup W] [Module F W]
    (ℓ : Matrix (Fin d) (Fin d) F →ₗ[F] W) (wt : Fin n → T → ℝ) :
    Zgram Γ Mat ℓ wt =
      ∑ w ∈ univ.filter (fun w : Fin n → T => List.ofFn w ∈ Γ.toCFG.language ∧
          ℓ (List.ofFn fun i => Mat i (w i)).prod ≠ 0),
        ∏ i, wt i (w i) := by
  unfold Zgram
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, CNFGrammar.mem_language_toCFG_iff hS]

end FilteredWords
