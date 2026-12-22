import Mathlib

/-!
# Patterns, the cost predicate, protocol trees and multi-way messages

Inputs are finite families `X Y : Finset (Finset α)` of finite subsets of a type `α` with
decidable equality (no bound on the size of `α`). Alice holds `x ∈ X`, Bob holds `y ∈ Y`, and both
must learn `x ∩ y`.

* `patterns X Y` is the set `P = {x ∩ y : x ∈ X, y ∈ Y}` of possible answers; `d = |P|`.
* `Solvable c X Y`: the rectangle `X × Y` can be solved with `c` bits. Either at most one answer
  is possible, or one player (Alice for `alice`, Bob for `bob`) covers his family by two parts,
  each solvable with `c - 1` bits against the other family (one bit is sent).
* `Protocol α`: ordinary deterministic protocol trees (Alice's nodes read only `x`, Bob's only
  `y`), with `eval` and `depth`. `solvable_iff_protocol`: `Solvable c X Y` holds iff some tree of
  depth at most `c` outputs `x ∩ y` on every pair of `X × Y`, so `Solvable` is the usual
  deterministic communication cost of the task.
* `Solvable.card_le_pow`: the lower bound `|P| ≤ 2 ^ c`.
* `Solvable.multiway`, `Solvable.multiway_bob`: a message with at most `2 ^ b` values costs `b`
  bits (stated with covers indexed by a finite set of messages).
* `solvable_two_mul`: the trivial protocol with `2 d` bits (each player reports which members of
  `P` are contained in his input).
-/

namespace IntersectionProtocol

open Finset

variable {α : Type*} [DecidableEq α]

/-- The possible answers `{x ∩ y : x ∈ X, y ∈ Y}`. -/
def patterns (X Y : Finset (Finset α)) : Finset (Finset α) :=
  (X ×ˢ Y).image (fun p => p.1 ∩ p.2)

lemma mem_patterns {X Y : Finset (Finset α)} {S : Finset α} :
    S ∈ patterns X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x ∩ y = S := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 h
    rw [Finset.mem_product] at hxy
    exact ⟨x, hxy.1, y, hxy.2, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩

lemma inter_mem_patterns {X Y : Finset (Finset α)} {x y : Finset α} (hx : x ∈ X) (hy : y ∈ Y) :
    x ∩ y ∈ patterns X Y :=
  mem_patterns.2 ⟨x, hx, y, hy, rfl⟩

lemma patterns_mono {X X' Y Y' : Finset (Finset α)} (hX : X' ⊆ X) (hY : Y' ⊆ Y) :
    patterns X' Y' ⊆ patterns X Y := by
  intro S hS
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_patterns.1 hS
  exact inter_mem_patterns (hX hx) (hY hy)

lemma patterns_comm (X Y : Finset (Finset α)) : patterns Y X = patterns X Y := by
  ext S
  simp only [mem_patterns]
  constructor
  · rintro ⟨y, hy, x, hx, rfl⟩
    exact ⟨x, hx, y, hy, Finset.inter_comm _ _⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, Finset.inter_comm _ _⟩

lemma patterns_empty_left (Y : Finset (Finset α)) : patterns ∅ Y = ∅ := by
  ext S
  simp [mem_patterns]

lemma patterns_union_left (X₁ X₂ Y : Finset (Finset α)) :
    patterns (X₁ ∪ X₂) Y ⊆ patterns X₁ Y ∪ patterns X₂ Y := by
  intro S hS
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_patterns.1 hS
  rcases Finset.mem_union.1 hx with h | h
  · exact Finset.mem_union_left _ (inter_mem_patterns h hy)
  · exact Finset.mem_union_right _ (inter_mem_patterns h hy)

/-- `Solvable c X Y`: both players can learn `x ∩ y` on `X × Y` with `c` bits. -/
inductive Solvable : ℕ → Finset (Finset α) → Finset (Finset α) → Prop
  | leaf {c : ℕ} {X Y : Finset (Finset α)} : (patterns X Y).card ≤ 1 → Solvable c X Y
  | alice {c : ℕ} {X Y : Finset (Finset α)} (X₁ X₂ : Finset (Finset α)) : X ⊆ X₁ ∪ X₂ →
      Solvable c X₁ Y → Solvable c X₂ Y → Solvable (c + 1) X Y
  | bob {c : ℕ} {X Y : Finset (Finset α)} (Y₁ Y₂ : Finset (Finset α)) : Y ⊆ Y₁ ∪ Y₂ →
      Solvable c X Y₁ → Solvable c X Y₂ → Solvable (c + 1) X Y

namespace Solvable

lemma mono_cost {c c' : ℕ} {X Y : Finset (Finset α)} (h : Solvable c X Y) (hc : c ≤ c') :
    Solvable c' X Y := by
  induction h generalizing c' with
  | leaf h => exact .leaf h
  | alice X₁ X₂ hcov _ _ ih₁ ih₂ =>
    obtain ⟨c'', rfl⟩ : ∃ c'', c' = c'' + 1 := ⟨c' - 1, by omega⟩
    exact .alice X₁ X₂ hcov (ih₁ (by omega)) (ih₂ (by omega))
  | bob Y₁ Y₂ hcov _ _ ih₁ ih₂ =>
    obtain ⟨c'', rfl⟩ : ∃ c'', c' = c'' + 1 := ⟨c' - 1, by omega⟩
    exact .bob Y₁ Y₂ hcov (ih₁ (by omega)) (ih₂ (by omega))

lemma mono {c : ℕ} {X Y X' Y' : Finset (Finset α)} (h : Solvable c X Y) (hX : X' ⊆ X)
    (hY : Y' ⊆ Y) : Solvable c X' Y' := by
  induction h generalizing X' Y' with
  | leaf h => exact .leaf ((Finset.card_le_card (patterns_mono hX hY)).trans h)
  | alice X₁ X₂ hcov _ _ ih₁ ih₂ =>
    exact .alice X₁ X₂ (hX.trans hcov) (ih₁ subset_rfl hY) (ih₂ subset_rfl hY)
  | bob Y₁ Y₂ hcov _ _ ih₁ ih₂ =>
    exact .bob Y₁ Y₂ (hY.trans hcov) (ih₁ hX subset_rfl) (ih₂ hX subset_rfl)

lemma swap {c : ℕ} {X Y : Finset (Finset α)} (h : Solvable c X Y) : Solvable c Y X := by
  induction h with
  | leaf h => exact .leaf (by rwa [patterns_comm])
  | alice X₁ X₂ hcov _ _ ih₁ ih₂ => exact .bob X₁ X₂ hcov ih₁ ih₂
  | bob Y₁ Y₂ hcov _ _ ih₁ ih₂ => exact .alice Y₁ Y₂ hcov ih₁ ih₂

/-- The counting lower bound: `c` bits distinguish at most `2 ^ c` answers. -/
theorem card_le_pow {c : ℕ} {X Y : Finset (Finset α)} (h : Solvable c X Y) :
    (patterns X Y).card ≤ 2 ^ c := by
  induction h with
  | leaf h => exact h.trans (Nat.one_le_two_pow)
  | @alice c X Y X₁ X₂ hcov _ _ ih₁ ih₂ =>
    calc (patterns X Y).card ≤ (patterns X₁ Y ∪ patterns X₂ Y).card :=
          Finset.card_le_card ((patterns_mono hcov subset_rfl).trans (patterns_union_left _ _ _))
      _ ≤ (patterns X₁ Y).card + (patterns X₂ Y).card := Finset.card_union_le _ _
      _ ≤ 2 ^ (c + 1) := by rw [pow_succ]; omega
  | @bob c X Y Y₁ Y₂ hcov _ _ ih₁ ih₂ =>
    rw [← patterns_comm] at ih₁ ih₂ ⊢
    calc (patterns Y X).card ≤ (patterns Y₁ X ∪ patterns Y₂ X).card :=
          Finset.card_le_card ((patterns_mono hcov subset_rfl).trans (patterns_union_left _ _ _))
      _ ≤ (patterns Y₁ X).card + (patterns Y₂ X).card := Finset.card_union_le _ _
      _ ≤ 2 ^ (c + 1) := by rw [pow_succ]; omega

/-- A multi-way message of Alice with at most `2 ^ b` values costs `b` bits: if `X` is covered by
the families `F m`, `m ∈ M`, each solvable with `c` bits, then `X` is solvable with `c + b`. -/
theorem multiway {ι : Type*} [DecidableEq ι] (b : ℕ) :
    ∀ (M : Finset ι) (F : ι → Finset (Finset α)) (X Y : Finset (Finset α)) (c : ℕ),
      M.card ≤ 2 ^ b → X ⊆ M.biUnion F → (∀ m ∈ M, Solvable c (F m) Y) →
      Solvable (c + b) X Y := by
  induction b with
  | zero =>
    intro M F X Y c hM hX hF
    rcases M.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
    · have : X = ∅ := by simpa using hX
      subst this
      exact .leaf (by simp [patterns_empty_left])
    · have hsub : X ⊆ F m := by
        intro x hx
        obtain ⟨m', hm', hx'⟩ := Finset.mem_biUnion.1 (hX hx)
        have : m' = m := Finset.card_le_one.1 (by simpa using hM) _ hm' _ hm
        exact this ▸ hx'
      exact (hF m hm).mono hsub subset_rfl
  | succ b ih =>
    intro M F X Y c hM hX hF
    by_cases hM' : M.card ≤ 2 ^ b
    · exact (ih M F X Y c hM' hX hF).mono_cost (by omega)
    · obtain ⟨M₁, hM₁, hcard₁⟩ := Finset.exists_subset_card_eq (show 2 ^ b ≤ M.card by omega)
      have hcard₂ : (M \ M₁).card ≤ 2 ^ b := by
        have := Finset.card_sdiff_add_card_eq_card hM₁
        rw [pow_succ] at hM
        omega
      refine .alice (M₁.biUnion F) ((M \ M₁).biUnion F) ?_
        (ih M₁ F _ Y c (le_of_eq hcard₁) subset_rfl (fun m hm => hF m (hM₁ hm)))
        (ih (M \ M₁) F _ Y c hcard₂ subset_rfl
          (fun m hm => hF m (Finset.mem_sdiff.1 hm).1))
      intro x hx
      obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.1 (hX hx)
      by_cases h1 : m ∈ M₁
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨m, h1, hxm⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨m, Finset.mem_sdiff.2 ⟨hm, h1⟩, hxm⟩)

/-- Bob's multi-way message. -/
theorem multiway_bob {ι : Type*} [DecidableEq ι] (b : ℕ) (M : Finset ι)
    (F : ι → Finset (Finset α)) (X Y : Finset (Finset α)) (c : ℕ) (hM : M.card ≤ 2 ^ b)
    (hY : Y ⊆ M.biUnion F) (hF : ∀ m ∈ M, Solvable c X (F m)) : Solvable (c + b) X Y :=
  (multiway b M F Y X c hM hY (fun m hm => (hF m hm).swap)).swap

end Solvable

lemma subset_of_trace_eq {P : Finset (Finset α)} {x x' S : Finset α}
    (h : P.filter (· ⊆ x) = P.filter (· ⊆ x')) (hS : S ∈ P) (hSx : S ⊆ x) : S ⊆ x' := by
  have : S ∈ P.filter (· ⊆ x) := Finset.mem_filter.2 ⟨hS, hSx⟩
  rw [h] at this
  exact (Finset.mem_filter.1 this).2

/-- The trivial protocol: each player reports, for every possible answer, whether it is contained
in his input (`d` bits each). -/
theorem solvable_two_mul (X Y : Finset (Finset α)) :
    Solvable (2 * (patterns X Y).card) X Y := by
  set P := patterns X Y with hP
  have key : ∀ A ∈ P.powerset, ∀ B ∈ P.powerset,
      Solvable 0 (X.filter (fun x => P.filter (· ⊆ x) = A))
        (Y.filter (fun y => P.filter (· ⊆ y) = B)) := by
    intro A _ B _
    refine .leaf (Finset.card_le_one.2 ?_)
    have half : ∀ S ∈ patterns (X.filter (fun x => P.filter (· ⊆ x) = A))
        (Y.filter (fun y => P.filter (· ⊆ y) = B)),
        ∀ T ∈ patterns (X.filter (fun x => P.filter (· ⊆ x) = A))
          (Y.filter (fun y => P.filter (· ⊆ y) = B)), S ⊆ T := by
      intro S hS T hT
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_patterns.1 hS
      obtain ⟨x', hx', y', hy', rfl⟩ := mem_patterns.1 hT
      rw [Finset.mem_filter] at hx hy hx' hy'
      have hmem : x ∩ y ∈ P := inter_mem_patterns hx.1 hy.1
      exact Finset.subset_inter
        (subset_of_trace_eq (hx.2.trans hx'.2.symm) hmem Finset.inter_subset_left)
        (subset_of_trace_eq (hy.2.trans hy'.2.symm) hmem Finset.inter_subset_right)
    intro S hS T hT
    exact Finset.Subset.antisymm (half S hS T hT) (half T hT S hS)
  have hcard : P.powerset.card ≤ 2 ^ P.card := by rw [Finset.card_powerset]
  have hA : ∀ A ∈ P.powerset, Solvable (0 + P.card)
      (X.filter (fun x => P.filter (· ⊆ x) = A)) Y := by
    intro A hA
    refine Solvable.multiway_bob P.card P.powerset
      (fun B => Y.filter (fun y => P.filter (· ⊆ y) = B)) _ Y 0 hcard ?_ (key A hA)
    intro y hy
    exact Finset.mem_biUnion.2 ⟨P.filter (· ⊆ y), Finset.mem_powerset.2 (Finset.filter_subset _ _),
      Finset.mem_filter.2 ⟨hy, rfl⟩⟩
  have := Solvable.multiway P.card P.powerset
    (fun A => X.filter (fun x => P.filter (· ⊆ x) = A)) X Y (0 + P.card) hcard ?_ hA
  · exact this.mono_cost (by omega)
  · intro x hx
    exact Finset.mem_biUnion.2 ⟨P.filter (· ⊆ x), Finset.mem_powerset.2 (Finset.filter_subset _ _),
      Finset.mem_filter.2 ⟨hx, rfl⟩⟩

/-! ## Protocol trees -/

/-- Deterministic two-party protocol trees: Alice's nodes branch on a function of `x`, Bob's on a
function of `y`; leaves are labelled by an output set. -/
inductive Protocol (α : Type*)
  | leaf (out : Finset α)
  | alice (f : Finset α → Bool) (t₀ t₁ : Protocol α)
  | bob (g : Finset α → Bool) (t₀ t₁ : Protocol α)

namespace Protocol

/-- The output at the leaf reached on inputs `x, y` (known to both players). -/
def eval : Protocol α → Finset α → Finset α → Finset α
  | leaf o, _, _ => o
  | alice f t₀ t₁, x, y => if f x then t₁.eval x y else t₀.eval x y
  | bob g t₀ t₁, x, y => if g y then t₁.eval x y else t₀.eval x y

/-- The number of bits sent in the worst case. -/
def depth : Protocol α → ℕ
  | leaf _ => 0
  | alice _ t₀ t₁ => max t₀.depth t₁.depth + 1
  | bob _ t₀ t₁ => max t₀.depth t₁.depth + 1

end Protocol

/-- `Solvable` is the usual deterministic communication cost of learning `x ∩ y`. -/
theorem solvable_iff_protocol (c : ℕ) (X Y : Finset (Finset α)) :
    Solvable c X Y ↔ ∃ t : Protocol α, t.depth ≤ c ∧ ∀ x ∈ X, ∀ y ∈ Y, t.eval x y = x ∩ y := by
  constructor
  · intro h
    induction h with
    | @leaf c X Y hcard =>
      by_cases hne : (patterns X Y).Nonempty
      · obtain ⟨o, ho⟩ := hne
        refine ⟨.leaf o, Nat.zero_le _, fun x hx y hy => ?_⟩
        show o = x ∩ y
        exact Finset.card_le_one.1 hcard _ ho _ (inter_mem_patterns hx hy)
      · exact ⟨.leaf ∅, Nat.zero_le _,
          fun x hx y hy => absurd ⟨_, inter_mem_patterns hx hy⟩ hne⟩
    | @alice c X Y X₁ X₂ hcov _ _ ih₁ ih₂ =>
      obtain ⟨t₁, hd₁, ht₁⟩ := ih₁
      obtain ⟨t₂, hd₂, ht₂⟩ := ih₂
      refine ⟨.alice (fun x => decide (x ∈ X₁)) t₂ t₁, ?_, fun x hx y hy => ?_⟩
      · show max t₂.depth t₁.depth + 1 ≤ c + 1
        have := max_le hd₂ hd₁
        omega
      · show (if decide (x ∈ X₁) then t₁.eval x y else t₂.eval x y) = x ∩ y
        by_cases h1 : x ∈ X₁
        · simp only [h1, decide_true, ite_true]
          exact ht₁ x h1 y hy
        · have h2 : x ∈ X₂ := by
            rcases Finset.mem_union.1 (hcov hx) with h | h
            · exact absurd h h1
            · exact h
          simp only [h1, decide_false, Bool.false_eq_true, ite_false]
          exact ht₂ x h2 y hy
    | @bob c X Y Y₁ Y₂ hcov _ _ ih₁ ih₂ =>
      obtain ⟨t₁, hd₁, ht₁⟩ := ih₁
      obtain ⟨t₂, hd₂, ht₂⟩ := ih₂
      refine ⟨.bob (fun y => decide (y ∈ Y₁)) t₂ t₁, ?_, fun x hx y hy => ?_⟩
      · show max t₂.depth t₁.depth + 1 ≤ c + 1
        have := max_le hd₂ hd₁
        omega
      · show (if decide (y ∈ Y₁) then t₁.eval x y else t₂.eval x y) = x ∩ y
        by_cases h1 : y ∈ Y₁
        · simp only [h1, decide_true, ite_true]
          exact ht₁ x hx y h1
        · have h2 : y ∈ Y₂ := by
            rcases Finset.mem_union.1 (hcov hy) with h | h
            · exact absurd h h1
            · exact h
          simp only [h1, decide_false, Bool.false_eq_true, ite_false]
          exact ht₂ x hx y h2
  · rintro ⟨t, hd, ht⟩
    induction t generalizing c X Y with
    | leaf o =>
      refine .leaf (Finset.card_le_one.2 fun S hS T hT => ?_)
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_patterns.1 hS
      obtain ⟨x', hx', y', hy', rfl⟩ := mem_patterns.1 hT
      have e1 : o = x ∩ y := ht x hx y hy
      have e2 : o = x' ∩ y' := ht x' hx' y' hy'
      rw [← e1, ← e2]
    | alice f t₀ t₁ ih₀ ih₁ =>
      have hd' : max t₀.depth t₁.depth + 1 ≤ c := hd
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      refine .alice (X.filter (fun x => f x = true)) (X.filter (fun x => f x = false)) ?_
        (ih₁ c' _ Y (by omega) fun x hx y hy => ?_) (ih₀ c' _ Y (by omega) fun x hx y hy => ?_)
      · intro x hx
        cases hfx : f x
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hfx⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, hfx⟩)
      · rw [Finset.mem_filter] at hx
        have := ht x hx.1 y hy
        simpa [Protocol.eval, hx.2] using this
      · rw [Finset.mem_filter] at hx
        have := ht x hx.1 y hy
        simpa [Protocol.eval, hx.2] using this
    | bob g t₀ t₁ ih₀ ih₁ =>
      have hd' : max t₀.depth t₁.depth + 1 ≤ c := hd
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      refine .bob (Y.filter (fun y => g y = true)) (Y.filter (fun y => g y = false)) ?_
        (ih₁ c' X _ (by omega) fun x hx y hy => ?_) (ih₀ c' X _ (by omega) fun x hx y hy => ?_)
      · intro y hy
        cases hgy : g y
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hy, hgy⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hy, hgy⟩)
      · rw [Finset.mem_filter] at hy
        have := ht x hx y hy.1
        simpa [Protocol.eval, hy.2] using this
      · rw [Finset.mem_filter] at hy
        have := ht x hx y hy.1
        simpa [Protocol.eval, hy.2] using this

end IntersectionProtocol
