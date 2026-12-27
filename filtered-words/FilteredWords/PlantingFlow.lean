module

public import FilteredWords.PlantingTree

@[expose] public section

/-! # Flows of the parses of a word sum to one (note §1)

`flow_sum`: for a word `y` of gate `g`, the flows `Φ_y(t)` of the parses `t` of `y` at `g` sum to
one ("flows sum to one by the local uniform choices"). -/

namespace FilteredWords

open Finset

namespace Program

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (P : Program F V Pos Sym G Pc)

section Flow

variable [Fintype Pc] [DecidableEq Pos]

/-- Piece `π` contains the word `y` (it is the top piece of a valid parse of `y`). -/
def pl_contains (π : Pc) (y : Pos → Option Sym) : Prop :=
  ∃ t, P.Valid t ∧ t.top = π ∧ P.word t = y

omit [DecidableEq Pos] in
open Classical in
lemma pl_mult_eq (g : G) (y : Pos → Option Sym) :
    P.mult g y = (univ.filter (fun π => P.owner π = g ∧ P.pl_contains π y)).card := by
  unfold mult pl_contains
  rfl

omit [DecidableEq Pos] in
lemma pl_mult_pos {t : Tree Pc} (hv : P.Valid t) : 0 < P.mult (P.gate t) (P.word t) := by
  classical
  rw [pl_mult_eq]
  exact Finset.card_pos.2 ⟨t.top, Finset.mem_filter.2 ⟨mem_univ _, rfl, t, hv, rfl, rfl⟩⟩

omit [Fintype Pc] in
lemma pl_word_eq_none (hP : P.WF) {t : Tree Pc} (hv : P.Valid t) {i : Pos}
    (hi : i ∉ P.scope (P.gate t)) : P.word t i = none :=
  Option.not_isSome_iff_eq_none.mp fun h => hi ((P.pl_word_dom hP hv i).mp h)

/-- Restriction of a partial word to a set of positions. -/
def pl_restr (y : Pos → Option Sym) (S : Finset Pos) : Pos → Option Sym :=
  fun i => if i ∈ S then y i else none

omit [Fintype Pc] in
lemma pl_word_bin_eq_iff (hP : P.WF) {π : Pc} {t₁ t₂ : Tree Pc} (hv : P.Valid (.bin π t₁ t₂))
    (y : Pos → Option Sym) :
    P.word (.bin π t₁ t₂) = y ↔
      (P.word t₁ = pl_restr y (P.scope (P.child1 π)) ∧ P.word t₂ = pl_restr y (P.scope (P.child2 π))) ∧
      ∀ i, (y i).isSome → i ∈ P.scope (P.child1 π) ∨ i ∈ P.scope (P.child2 π) := by
  have hv' := hv
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv'
  have hd := hP.bin_disj π h1
  have d1 := P.pl_word_dom hP h4
  have d2 := P.pl_word_dom hP h5
  rw [h2] at d1; rw [h3] at d2
  have n1 : ∀ i, i ∉ P.scope (P.child1 π) → P.word t₁ i = none := fun i hi =>
    Option.not_isSome_iff_eq_none.mp fun h => hi ((d1 i).mp h)
  have n2 : ∀ i, i ∉ P.scope (P.child2 π) → P.word t₂ i = none := fun i hi =>
    Option.not_isSome_iff_eq_none.mp fun h => hi ((d2 i).mp h)
  rw [pl_word_bin]
  constructor
  · rintro rfl
    refine ⟨⟨funext fun i => ?_, funext fun i => ?_⟩, fun i hi => ?_⟩
    · unfold pl_restr
      by_cases hi : i ∈ P.scope (P.child1 π)
      · have : P.word t₂ i = none := n2 i (Finset.disjoint_left.mp hd hi)
        simp [hi, this]
      · simp [hi, n1 i hi]
    · unfold pl_restr
      by_cases hi : i ∈ P.scope (P.child2 π)
      · have : P.word t₁ i = none := n1 i (Finset.disjoint_right.mp hd hi)
        simp [hi, this]
      · simp [hi, n2 i hi]
    · by_cases hi1 : i ∈ P.scope (P.child1 π)
      · exact Or.inl hi1
      · right
        beta_reduce at hi
        rw [n1 i hi1, Option.none_or] at hi
        exact (d2 i).mp hi
  · rintro ⟨⟨e1, e2⟩, hD⟩
    funext i
    rw [e1, e2]
    unfold pl_restr
    by_cases hi1 : i ∈ P.scope (P.child1 π)
    · have hi2 : i ∉ P.scope (P.child2 π) := Finset.disjoint_left.mp hd hi1
      cases y i <;> simp [hi1, hi2]
    · by_cases hi2 : i ∈ P.scope (P.child2 π)
      · simp [hi1, hi2]
      · simp only [hi1, hi2, ite_false, Option.none_or]
        symm
        exact Option.not_isSome_iff_eq_none.mp fun h => (hD i h).elim hi1 hi2

variable [DecidableEq (Pos → Option Sym)]

lemma pl_mem_lang_iff (hP : P.WF) {g : G} {y : Pos → Option Sym} :
    y ∈ P.lang hP g ↔ ∃ π, P.owner π = g ∧ P.pl_contains π y := by
  simp only [lang, mem_image, mem_parses]
  constructor
  · rintro ⟨t, ⟨hv, hg⟩, hw⟩
    exact ⟨t.top, hg, t, hv, rfl, hw⟩
  · rintro ⟨π, hπ, t, hv, ht, hw⟩
    exact ⟨t, ⟨hv, by rw [gate, ht, hπ]⟩, hw⟩

/-- Flows of the parses of a word sum to one (zero for words outside the language). -/
theorem flow_sum_ite (hP : P.WF) : ∀ (n : ℕ) (g : G), P.rank g = n → ∀ y : Pos → Option Sym,
    ∑ t ∈ (P.parses hP g).filter (fun t => P.word t = y), P.flow t =
      if y ∈ P.lang hP g then 1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hgn y
  classical
  have key : ∀ π, P.owner π = g →
      ∑ t ∈ ((P.parses hP g).filter (fun t => P.word t = y)).filter (fun t => t.top = π),
        P.flow t = if P.pl_contains π y then ((P.mult g y : ℕ) : ℝ)⁻¹ else 0 := by
    intro π hπ
    have har := hP.arity_le π
    rcases (show P.arity π = 0 ∨ P.arity π = 1 ∨ P.arity π = 2 by omega) with h0 | h0 | h0
    · -- leaf piece
      by_cases hy : P.leafWord π = y
      · have hs : ((P.parses hP g).filter (fun t => P.word t = y)).filter (fun t => t.top = π) =
            {Tree.leaf π} := by
          ext t
          simp only [mem_filter, mem_parses, mem_singleton]
          constructor
          · rintro ⟨⟨⟨hv, _⟩, _⟩, ht⟩
            cases t with
            | leaf π' => simp only [Tree.top] at ht; rw [ht]
            | un π' t' =>
              simp only [Tree.top] at ht; subst ht
              have := (P.pl_valid_un.1 hv).1; omega
            | bin π' t₁ t₂ =>
              simp only [Tree.top] at ht; subst ht
              have := (P.pl_valid_bin.1 hv).1; omega
          · rintro rfl
            exact ⟨⟨⟨h0, hπ⟩, hy⟩, rfl⟩
        rw [hs, sum_singleton, ite_eq_left ⟨.leaf π, h0, rfl, hy⟩, flow, hπ, hy]
      · have hs : ((P.parses hP g).filter (fun t => P.word t = y)).filter (fun t => t.top = π) =
            ∅ := by
          ext t
          simp only [mem_filter, mem_parses, Finset.notMem_empty, iff_false]
          rintro ⟨⟨⟨hv, _⟩, hw⟩, ht⟩
          cases t with
          | leaf π' => simp only [Tree.top] at ht; subst ht; exact hy hw
          | un π' t' =>
            simp only [Tree.top] at ht; subst ht
            have := (P.pl_valid_un.1 hv).1; omega
          | bin π' t₁ t₂ =>
            simp only [Tree.top] at ht; subst ht
            have := (P.pl_valid_bin.1 hv).1; omega
        rw [hs, sum_empty, ite_eq_right]
        rintro ⟨t, hv, ht, hw⟩
        cases t with
        | leaf π' => simp only [Tree.top] at ht; subst ht; exact hy hw
        | un π' t' =>
          simp only [Tree.top] at ht; subst ht
          have := (P.pl_valid_un.1 hv).1; omega
        | bin π' t₁ t₂ =>
          simp only [Tree.top] at ht; subst ht
          have := (P.pl_valid_bin.1 hv).1; omega
    · -- unary piece
      have hrk : P.rank (P.child1 π) < n := by
        rw [← hgn, ← hπ]; exact hP.rank1 π (by omega)
      have hs : ((P.parses hP g).filter (fun t => P.word t = y)).filter (fun t => t.top = π) =
          ((P.parses hP (P.child1 π)).filter (fun t => P.word t = y)).image (Tree.un π) := by
        ext t
        simp only [mem_filter, mem_parses, mem_image]
        constructor
        · rintro ⟨⟨⟨hv, _⟩, hw⟩, ht⟩
          cases t with
          | leaf π' =>
            simp only [Tree.top] at ht; subst ht
            have : P.arity π' = 0 := hv; omega
          | un π' t' =>
            simp only [Tree.top] at ht; subst ht
            obtain ⟨_, e2, e3⟩ := P.pl_valid_un.1 hv
            exact ⟨t', ⟨⟨e3, e2⟩, hw⟩, rfl⟩
          | bin π' t₁ t₂ =>
            simp only [Tree.top] at ht; subst ht
            have := (P.pl_valid_bin.1 hv).1; omega
        · rintro ⟨t', ⟨⟨hv, hg⟩, hw⟩, rfl⟩
          exact ⟨⟨⟨⟨h0, hg, hv⟩, hπ⟩, hw⟩, rfl⟩
      rw [hs, sum_image (fun a _ b _ h => (Tree.un.inj h).2)]
      have e : ∀ t ∈ (P.parses hP (P.child1 π)).filter (fun t => P.word t = y),
          P.flow (.un π t) = ((P.mult g y : ℕ) : ℝ)⁻¹ * P.flow t := by
        intro t ht
        rw [flow, pl_word_un, (mem_filter.1 ht).2, hπ]
      rw [sum_congr rfl e, ← mul_sum, ih _ hrk _ rfl y]
      have hc : P.pl_contains π y ↔ y ∈ P.lang hP (P.child1 π) := by
        rw [pl_mem_lang_iff]
        constructor
        · rintro ⟨t, hv, ht, hw⟩
          cases t with
          | leaf π' =>
            simp only [Tree.top] at ht; subst ht
            have : P.arity π' = 0 := hv; omega
          | un π' t' =>
            simp only [Tree.top] at ht; subst ht
            obtain ⟨_, e2, e3⟩ := P.pl_valid_un.1 hv
            exact ⟨t'.top, e2, t', e3, rfl, hw⟩
          | bin π' t₁ t₂ =>
            simp only [Tree.top] at ht; subst ht
            have := (P.pl_valid_bin.1 hv).1; omega
        · rintro ⟨π', hπ', t', hv, ht, hw⟩
          refine ⟨.un π t', ⟨h0, by rw [gate, ht, hπ'], hv⟩, rfl, hw⟩
      by_cases h : y ∈ P.lang hP (P.child1 π)
      · rw [ite_eq_left h, ite_eq_left (hc.2 h), mul_one]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hc.1 h')), mul_zero]
    · -- binary piece
      have hrk1 : P.rank (P.child1 π) < n := by
        rw [← hgn, ← hπ]; exact hP.rank1 π (by omega)
      have hrk2 : P.rank (P.child2 π) < n := by
        rw [← hgn, ← hπ]; exact hP.rank2 π h0
      set S₁ := P.scope (P.child1 π)
      set S₂ := P.scope (P.child2 π)
      set A₁ := (P.parses hP (P.child1 π)).filter (fun t => P.word t = pl_restr y S₁)
      set A₂ := (P.parses hP (P.child2 π)).filter (fun t => P.word t = pl_restr y S₂)
      have hc : P.pl_contains π y ↔ (∀ i, (y i).isSome → i ∈ S₁ ∨ i ∈ S₂) ∧
          pl_restr y S₁ ∈ P.lang hP (P.child1 π) ∧ pl_restr y S₂ ∈ P.lang hP (P.child2 π) := by
        constructor
        · rintro ⟨t, hv, ht, hw⟩
          cases t with
          | leaf π' =>
            simp only [Tree.top] at ht; subst ht
            have : P.arity π' = 0 := hv; omega
          | un π' t' =>
            simp only [Tree.top] at ht; subst ht
            have := (P.pl_valid_un.1 hv).1; omega
          | bin π' t₁ t₂ =>
            simp only [Tree.top] at ht; subst ht
            obtain ⟨⟨w1, w2⟩, hD⟩ := (P.pl_word_bin_eq_iff hP hv y).1 hw
            obtain ⟨_, e2, e3, e4, e5⟩ := P.pl_valid_bin.1 hv
            refine ⟨hD, ?_, ?_⟩
            · simp only [lang, mem_image, mem_parses]; exact ⟨t₁, ⟨e4, e2⟩, w1⟩
            · simp only [lang, mem_image, mem_parses]; exact ⟨t₂, ⟨e5, e3⟩, w2⟩
        · rintro ⟨hD, l1, l2⟩
          simp only [lang, mem_image, mem_parses] at l1 l2
          obtain ⟨t₁, ⟨v1, g1⟩, w1⟩ := l1
          obtain ⟨t₂, ⟨v2, g2⟩, w2⟩ := l2
          have hv : P.Valid (.bin π t₁ t₂) := ⟨h0, g1, g2, v1, v2⟩
          exact ⟨_, hv, rfl, (P.pl_word_bin_eq_iff hP hv y).2 ⟨⟨w1, w2⟩, hD⟩⟩
      by_cases hD : ∀ i, (y i).isSome → i ∈ S₁ ∨ i ∈ S₂
      · have hs : ((P.parses hP g).filter (fun t => P.word t = y)).filter (fun t => t.top = π) =
            (A₁ ×ˢ A₂).image (fun p => Tree.bin π p.1 p.2) := by
          ext t
          simp only [mem_filter, mem_parses, mem_image, mem_product, A₁, A₂]
          constructor
          · rintro ⟨⟨⟨hv, _⟩, hw⟩, ht⟩
            cases t with
            | leaf π' =>
              simp only [Tree.top] at ht; subst ht
              have : P.arity π' = 0 := hv; omega
            | un π' t' =>
              simp only [Tree.top] at ht; subst ht
              have := (P.pl_valid_un.1 hv).1; omega
            | bin π' t₁ t₂ =>
              simp only [Tree.top] at ht; subst ht
              obtain ⟨⟨w1, w2⟩, _⟩ := (P.pl_word_bin_eq_iff hP hv y).1 hw
              obtain ⟨_, e2, e3, e4, e5⟩ := P.pl_valid_bin.1 hv
              exact ⟨(t₁, t₂), ⟨⟨⟨e4, e2⟩, w1⟩, ⟨⟨e5, e3⟩, w2⟩⟩, rfl⟩
          · rintro ⟨⟨t₁, t₂⟩, ⟨⟨⟨v1, g1⟩, w1⟩, ⟨⟨v2, g2⟩, w2⟩⟩, rfl⟩
            have hv : P.Valid (.bin π t₁ t₂) := ⟨h0, g1, g2, v1, v2⟩
            exact ⟨⟨⟨hv, hπ⟩, (P.pl_word_bin_eq_iff hP hv y).2 ⟨⟨w1, w2⟩, hD⟩⟩, rfl⟩
        have hinj : Set.InjOn (fun p : Tree Pc × Tree Pc => Tree.bin π p.1 p.2) ↑(A₁ ×ˢ A₂) := by
          intro a _ b _ h
          simp only [Tree.bin.injEq] at h
          exact Prod.ext h.2.1 h.2.2
        rw [hs, sum_image hinj, sum_product]
        have e : ∀ t₁ ∈ A₁, ∀ t₂ ∈ A₂,
            P.flow (.bin π t₁ t₂) = ((P.mult g y : ℕ) : ℝ)⁻¹ * P.flow t₁ * P.flow t₂ := by
          intro t₁ h₁ t₂ h₂
          simp only [A₁, A₂, mem_filter, mem_parses] at h₁ h₂
          have hv : P.Valid (.bin π t₁ t₂) := ⟨h0, h₁.1.2, h₂.1.2, h₁.1.1, h₂.1.1⟩
          rw [flow, (P.pl_word_bin_eq_iff hP hv y).2 ⟨⟨h₁.2, h₂.2⟩, hD⟩, hπ]
        calc ∑ x ∈ A₁, ∑ z ∈ A₂, P.flow (Tree.bin π (x, z).1 (x, z).2)
            = ∑ x ∈ A₁, ((P.mult g y : ℕ) : ℝ)⁻¹ * P.flow x * ∑ z ∈ A₂, P.flow z := by
              refine sum_congr rfl fun x hx => ?_
              rw [mul_sum]
              exact sum_congr rfl fun z hz => e x hx z hz
          _ = ((P.mult g y : ℕ) : ℝ)⁻¹ * (∑ x ∈ A₁, P.flow x) * ∑ z ∈ A₂, P.flow z := by
              rw [← sum_mul, ← mul_sum]
          _ = _ := by
              rw [ih _ hrk1 _ rfl, ih _ hrk2 _ rfl]
              by_cases l1 : pl_restr y S₁ ∈ P.lang hP (P.child1 π)
              · by_cases l2 : pl_restr y S₂ ∈ P.lang hP (P.child2 π)
                · rw [ite_eq_left l1, ite_eq_left l2, ite_eq_left (hc.2 ⟨hD, l1, l2⟩)]; ring
                · rw [ite_eq_right l2, ite_eq_right (fun h => l2 (hc.1 h).2.2)]; ring
              · rw [ite_eq_right l1, ite_eq_right (fun h => l1 (hc.1 h).2.1)]; ring
      · have hs : ((P.parses hP g).filter (fun t => P.word t = y)).filter (fun t => t.top = π) =
            ∅ := by
          ext t
          simp only [mem_filter, mem_parses, Finset.notMem_empty, iff_false]
          rintro ⟨⟨⟨hv, _⟩, hw⟩, ht⟩
          exact hD ((hc.1 ⟨t, hv, ht, hw⟩).1)
        rw [hs, sum_empty, ite_eq_right (fun h => hD (hc.1 h).1)]
  have hmaps : ∀ t ∈ (P.parses hP g).filter (fun t => P.word t = y),
      t.top ∈ univ.filter (fun π => P.owner π = g) := by
    intro t ht
    simp only [mem_filter, mem_parses] at ht
    simp only [mem_filter, mem_univ, true_and]
    exact ht.1.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  rw [sum_congr rfl (fun π hπ => key π (mem_filter.1 hπ).2)]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, filter_filter]
  have hm : (univ.filter (fun π => P.owner π = g ∧ P.pl_contains π y)).card = P.mult g y := by
    rw [pl_mult_eq]
  rw [hm]
  by_cases hy : y ∈ P.lang hP g
  · rw [ite_eq_left hy]
    have : P.mult g y ≠ 0 := by
      rw [← hm]
      obtain ⟨π, hπ, hc⟩ := (P.pl_mem_lang_iff hP).1 hy
      exact (Finset.card_pos.2 ⟨π, by simp [hπ, hc]⟩).ne'
    field_simp
  · rw [ite_eq_right hy]
    have : P.mult g y = 0 := by
      rw [← hm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro π - ⟨hπ, hc⟩
      exact hy ((P.pl_mem_lang_iff hP).2 ⟨π, hπ, hc⟩)
    rw [this]; simp

/-- Flows of the parses of a word of gate `g` sum to one. -/
theorem flow_sum (hP : P.WF) {g : G} {y : Pos → Option Sym} (hy : y ∈ P.lang hP g) :
    ∑ t ∈ (P.parses hP g).filter (fun t => P.word t = y), P.flow t = 1 := by
  rw [P.flow_sum_ite hP _ g rfl y, ite_eq_left hy]

end Flow

end Program

end FilteredWords
