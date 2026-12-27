module

public import FilteredWords.FirstExtrasFlow

@[expose] public section

/-! # First extras in an ambiguous program (note §4, the main step)

Under the planted law of §3, with `M` the expected thinned measure, `Gop wt M` the expected candidate
measure and the extras `a_g` of display (3) (hypotheses `H1`, `H2`), the live thinned mass of every
gate `h` for every linear test `ℓ` is at most `(1+1/K)^d Z_h(ℓ)`, `d` the number of planted gates
reachable from `h` (`first_extras`).

Proof (as in the note): the B-statement (strictly reachable planted gates, `bstat`) by induction on
the rank. Expand the recursion until the first extras (`Gop_le_expansion'`); for a fixed set `A` of
first extras group the parses by their word, bound the context flows by the outside weight
(`Gc_flow`), replace the extras one at a time by live candidate mass and that by distinct words
(`replacement`), and sum over the antichains `A` (`antichain_sum_le`). The M-statement follows from
display (3) (`H1`, `H2`). The promise `ParseInv` is not needed for this bound. -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset

namespace Program

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {P : Program F V Pos Sym G Pc}
variable [Fintype G] [DecidableEq G] [Fintype Pos] [DecidableEq Pos] [Fintype Pc]
  [DecidableEq (Pos → Option Sym)]
variable {W : Type*} [AddCommGroup W] [Module F W]

open Classical in
/-- Planted gates strictly reachable from `g`. -/
noncomputable def plantsBelow (P : Program F V Pos Sym G Pc) (τ : Tree Pc) (g : G) : Finset G :=
  (P.gates τ).filter (fun d => Relation.TransGen P.Edge g d)

theorem mem_plantsBelow {τ : Tree Pc} {g d : G} :
    d ∈ P.plantsBelow τ g ↔ d ∈ P.gates τ ∧ Relation.TransGen P.Edge g d := by
  classical
  unfold plantsBelow; simp

open Classical in
/-- The B-statement at `h`: live candidate mass is at most `(1+1/K)^{#strict plants} Z_h(ℓ)`. -/
def BStat (P : Program F V Pos Sym G Pc) (hP : P.WF) (wt : Pos → Sym → ℝ) (M : Tree Pc → ℝ)
    (τ : Tree Pc) (K : ℝ) (W : Type*) [AddCommGroup W] [Module F W] (h : G) : Prop :=
  ∀ ℓ : V →ₗ[F] W, ∑ t ∈ P.parses hP h, (if ℓ (P.vec t) ≠ 0 then P.Gop wt M t else 0) ≤
    (1 + 1 / K) ^ (P.plantsBelow τ h).card * P.Zlive hP wt h ℓ

theorem Zlive_nonneg (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (h : G)
    (ℓ : V →ₗ[F] W) : 0 ≤ P.Zlive hP wt h ℓ := by
  classical
  unfold Zlive
  exact sum_nonneg fun _ _ => ite_nonneg (wordWeight_nonneg hwt _) le_rfl

theorem word_none_of_parses (hP : P.WF) {g : G} {t : Tree Pc} (ht : t ∈ P.parses hP g) :
    ∀ i ∉ P.scope g, P.word t i = none := by
  intro i hi
  have ht' := (P.mem_parses hP).1 ht
  exact word_eq_none_of_not_mem hP ht'.1 (by rw [ht'.2]; exact hi)

/-- Weight bookkeeping for one replacement. -/
theorem wOut_insert_repl (hP : P.WF) (wt : Pos → Sym → ℝ) {t : Tree Pc} (ht : P.Valid t) {g : G}
    (hg : g ∈ P.gates t) {A : Finset G} (hdis : ∀ g' ∈ A, Disjoint (P.scope g) (P.scope g'))
    {s : Tree Pc} (hs : P.Valid s) (hsg : P.gate s = g) :
    P.wOut wt (insert g A) (P.word t) * wordWeight wt (P.word s) =
      P.wOut wt A (P.word (P.repl t g s)) := by
  unfold wOut wordWeight
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [word_repl hP ht hg hs hsg i]
  have hU : P.scopeU (insert g A) = P.scope g ∪ P.scopeU A := by
    simp [scopeU, biUnion_insert]
  by_cases hi : i ∈ P.scope g
  · have hiA : i ∉ P.scopeU A := by
      intro h
      obtain ⟨g', hg', hi'⟩ := mem_scopeU.1 h
      exact disjoint_left.1 (hdis g' hg') hi hi'
    simp [hU, hi, hiA]
  · have hs0 : P.word s i = none := word_eq_none_of_not_mem hP hs (by rw [hsg]; exact hi)
    simp [hU, hi, hs0]

open Classical in
/-- The replacement lemma: the extras of a fixed live context, replaced one at a time by live
candidate mass (display (3)) and then by distinct live words (B-statement below). -/
theorem replacement (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) {K : ℝ}
    (hK : 0 < K) {τ : Tree Pc} {a : G → ℝ} (ha : ∀ g, 0 ≤ a g) {M : Tree Pc → ℝ}
    (H2 : ∀ g ∈ P.gates τ, ∀ ℓ : V →ₗ[F] W, ℓ (P.vec (P.subAt τ g)) ≠ 0 →
      a g ≤ (∑ t ∈ P.parses hP g, if ℓ (P.vec t) ≠ 0 then P.Gop wt M t else 0) / K)
    {h : G} (IH : ∀ g, P.rank g < P.rank h → P.BStat hP wt M τ K W g)
    (ℓ : V →ₗ[F] W) (A : Finset G) :
    ∀ t ∈ P.parses hP h, ℓ (P.vec t) ≠ 0 → P.Good τ t A → (∀ g ∈ A, P.rank g < P.rank h) →
      P.wOut wt A (P.word t) * ∏ g ∈ A, a g ≤
        (1 / K) ^ A.card * (∏ g ∈ A, (1 + 1 / K) ^ (P.plantsBelow τ g).card) *
          ∑ y ∈ P.lang hP h, (if (∃ t' ∈ P.parses hP h, P.word t' = y ∧ ℓ (P.vec t') ≠ 0) ∧
            (∀ i ∉ P.scopeU A, y i = P.word t i) then wordWeight wt y else 0) := by
  have hr : 0 ≤ 1 / K := by positivity
  induction A using Finset.induction_on with
  | empty =>
    intro t ht hl _ _
    simp only [wOut_empty, prod_empty, mul_one, card_empty, pow_zero, one_mul]
    have hmem : P.word t ∈ P.lang hP h := mem_image_of_mem _ ht
    refine le_trans ?_ (single_le_sum (f := fun y => if (∃ t' ∈ P.parses hP h, P.word t' = y ∧
      ℓ (P.vec t') ≠ 0) ∧ (∀ i ∉ P.scopeU (∅ : Finset G), y i = P.word t i)
        then wordWeight wt y else 0)
      (fun y _ => ite_nonneg (wordWeight_nonneg hwt _) le_rfl) hmem)
    rw [ite_eq_left (⟨⟨t, ht, rfl, hl⟩, fun _ _ => rfl⟩ : _ ∧ _)]
  | insert g A' hgA' ih =>
    intro t ht hl hgood hrank
    have ht' := (P.mem_parses hP).1 ht
    obtain ⟨hgt, hgτ, hsub⟩ := hgood.1 g (mem_insert_self g A')
    have hgood' : P.Good τ t A' := Good_mono hgood (subset_insert g A')
    have hdis : ∀ g' ∈ A', Disjoint (P.scope g) (P.scope g') := fun g' hg' =>
      hgood.2 g (mem_insert_self g A') g' (mem_insert_of_mem hg') (fun e => hgA' (e ▸ hg'))
    set ℓg : V →ₗ[F] W := ℓ ∘ₗ P.ctxMap t g with hℓg
    have hvec : ∀ s, ℓg (P.vec s) = ℓ (P.vec (P.repl t g s)) := by
      intro s; rw [vec_repl hgt]; rfl
    have hlg : ℓg (P.vec (P.subAt τ g)) ≠ 0 := by
      rw [← hsub, hvec, repl_subAt hgt]; exact hl
    -- the extra at `g`
    have hrg := hrank g (mem_insert_self g A')
    have hag : a g ≤ 1 / K * ((1 + 1 / K) ^ (P.plantsBelow τ g).card * P.Zlive hP wt g ℓg) := by
      have := H2 g hgτ ℓg hlg
      have hB := IH g hrg ℓg
      calc a g ≤ _ := this
        _ = 1 / K * ∑ t ∈ P.parses hP g, if ℓg (P.vec t) ≠ 0 then P.Gop wt M t else 0 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hB hr
    set C' := (1 / K) ^ A'.card * ∏ g' ∈ A', (1 + 1 / K) ^ (P.plantsBelow τ g').card with hC'
    have hC'nn : 0 ≤ C' := mul_nonneg (pow_nonneg hr _)
      (prod_nonneg fun _ _ => pow_nonneg (by linarith) _)
    set c := P.wOut wt (insert g A') (P.word t) with hc
    have hcnn : 0 ≤ c := wOut_nonneg hwt _ _
    set Pa := ∏ g' ∈ A', a g' with hPa
    have hPann : 0 ≤ Pa := prod_nonneg fun _ _ => ha _
    -- the target sum for a fixed word at the hole
    set L : (Pos → Option Sym) → Prop := fun y =>
      ∃ t' ∈ P.parses hP h, P.word t' = y ∧ ℓ (P.vec t') ≠ 0 with hL
    set E : (Pos → Option Sym) → Prop := fun y =>
      ∀ i ∉ P.scopeU (insert g A'), y i = P.word t i with hE
    set Y : (Pos → Option Sym) → ℝ := fun yg => ∑ y ∈ P.lang hP h,
      (if L y ∧ E y ∧ (∀ i ∈ P.scope g, y i = yg i) then wordWeight wt y else 0) with hY
    have hYnn : ∀ yg, 0 ≤ Y yg := fun yg =>
      sum_nonneg fun _ _ => ite_nonneg (wordWeight_nonneg hwt _) le_rfl
    -- one replaced word
    have step : ∀ yg ∈ P.lang hP g, (∃ s ∈ P.parses hP g, P.word s = yg ∧ ℓg (P.vec s) ≠ 0) →
        c * wordWeight wt yg * Pa ≤ C' * Y yg := by
      intro yg _ ⟨s, hs, hsw, hsl⟩
      have hs' := (P.mem_parses hP).1 hs
      obtain ⟨hv', hg'⟩ := repl_valid ht'.1 hgt hs'.1 hs'.2
      have ht'' : P.repl t g s ∈ P.parses hP h := (P.mem_parses hP).2 ⟨hv', hg'.trans ht'.2⟩
      have hl'' : ℓ (P.vec (P.repl t g s)) ≠ 0 := by rw [← hvec]; exact hsl
      have hgood'' : P.Good τ (P.repl t g s) A' := by
        refine ⟨fun g' hg' => ?_, hgood'.2⟩
        obtain ⟨b1, b2, b3⟩ := hgood'.1 g' hg'
        obtain ⟨m, e⟩ := subAt_repl_of_disjoint hP ht'.1 hgt b1 (hdis g' hg') hs'.1 hs'.2
        exact ⟨m, b2, e.trans b3⟩
      have key := ih (P.repl t g s) ht'' hl'' hgood''
        (fun g' hg' => hrank g' (mem_insert_of_mem hg'))
      have hw := wOut_insert_repl hP wt ht'.1 hgt hdis hs'.1 hs'.2
      rw [hsw] at hw
      rw [hc, hw]
      refine key.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) hC'nn)
      by_cases hy : (∃ t' ∈ P.parses hP h, P.word t' = y ∧ ℓ (P.vec t') ≠ 0) ∧
          (∀ i ∉ P.scopeU A', y i = P.word (P.repl t g s) i)
      · rw [ite_eq_left hy]
        have hU : P.scopeU (insert g A') = P.scope g ∪ P.scopeU A' := by
          simp [scopeU, biUnion_insert]
        have hcond : L y ∧ E y ∧ (∀ i ∈ P.scope g, y i = yg i) := by
          refine ⟨hy.1, fun i hi => ?_, fun i hi => ?_⟩
          · rw [hU, mem_union, not_or] at hi
            rw [hy.2 i hi.2, word_repl hP ht'.1 hgt hs'.1 hs'.2 i, ite_eq_right hi.1]
          · have hiA : i ∉ P.scopeU A' := by
              intro h'
              obtain ⟨g', hg', hi'⟩ := mem_scopeU.1 h'
              exact disjoint_left.1 (hdis g' hg') hi hi'
            rw [hy.2 i hiA, word_repl hP ht'.1 hgt hs'.1 hs'.2 i, ite_eq_left hi, hsw]
        rw [ite_eq_left hcond]
      · rw [ite_eq_right hy]; exact ite_nonneg (wordWeight_nonneg hwt _) le_rfl
    -- distinct words at the hole give distinct words at `h`
    have hcount : ∑ yg ∈ P.lang hP g, Y yg ≤ ∑ y ∈ P.lang hP h,
        (if L y ∧ E y then wordWeight wt y else 0) := by
      simp only [hY]
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      by_cases hLE : L y ∧ E y
      · rw [ite_eq_left hLE]
        have : ∀ yg : Pos → Option Sym, (if L y ∧ E y ∧ (∀ i ∈ P.scope g, y i = yg i) then wordWeight wt y else 0) =
            if (∀ i ∈ P.scope g, y i = yg i) then wordWeight wt y else 0 := by
          intro yg
          by_cases hS : ∀ i ∈ P.scope g, y i = yg i
          · rw [ite_eq_left (⟨hLE.1, hLE.2, hS⟩ : _ ∧ _ ∧ _), ite_eq_left hS]
          · rw [ite_eq_right (fun hh => hS hh.2.2), ite_eq_right hS]
        simp only [this]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hcard : ((P.lang hP g).filter (fun yg => ∀ i ∈ P.scope g, y i = yg i)).card ≤ 1 := by
          refine card_le_one.2 fun y₁ h₁ y₂ h₂ => ?_
          rw [mem_filter] at h₁ h₂
          obtain ⟨s₁, hs₁, rfl⟩ := mem_image.1 h₁.1
          obtain ⟨s₂, hs₂, rfl⟩ := mem_image.1 h₂.1
          funext i
          by_cases hi : i ∈ P.scope g
          · rw [← h₁.2 i hi, ← h₂.2 i hi]
          · rw [word_none_of_parses hP hs₁ i hi, word_none_of_parses hP hs₂ i hi]
        have hw := wordWeight_nonneg hwt y
        calc _ ≤ (1 : ℝ) * wordWeight wt y :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hw
          _ = _ := one_mul _
      · rw [ite_eq_right hLE]
        refine le_of_eq (sum_eq_zero fun yg _ => ite_eq_right fun hh => hLE ⟨hh.1, hh.2.1⟩)
    -- assemble
    have hZ : P.Zlive hP wt g ℓg = ∑ yg ∈ P.lang hP g,
        (if (∃ s ∈ P.parses hP g, P.word s = yg ∧ ℓg (P.vec s) ≠ 0) then wordWeight wt yg
          else 0) := by
      unfold Zlive; rfl
    rw [prod_insert hgA', card_insert_of_notMem hgA', prod_insert hgA']
    calc c * (a g * Pa)
        ≤ c * ((1 / K * ((1 + 1 / K) ^ (P.plantsBelow τ g).card * P.Zlive hP wt g ℓg)) * Pa) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hag hPann) hcnn
      _ = 1 / K * (1 + 1 / K) ^ (P.plantsBelow τ g).card * ∑ yg ∈ P.lang hP g,
            (if (∃ s ∈ P.parses hP g, P.word s = yg ∧ ℓg (P.vec s) ≠ 0) then
              c * wordWeight wt yg * Pa else 0) := by
          rw [hZ, mul_sum, mul_sum, mul_sum, sum_mul, mul_sum]
          refine sum_congr rfl fun yg _ => ?_
          split_ifs <;> ring
      _ ≤ 1 / K * (1 + 1 / K) ^ (P.plantsBelow τ g).card * ∑ yg ∈ P.lang hP g, C' * Y yg := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun yg hyg => ?_)
            (mul_nonneg hr (pow_nonneg (by linarith) _))
          by_cases hex : ∃ s ∈ P.parses hP g, P.word s = yg ∧ ℓg (P.vec s) ≠ 0
          · rw [ite_eq_left hex]; exact step yg hyg hex
          · rw [ite_eq_right hex]; exact mul_nonneg hC'nn (hYnn yg)
      _ ≤ 1 / K * (1 + 1 / K) ^ (P.plantsBelow τ g).card * (C' * ∑ y ∈ P.lang hP h,
            (if L y ∧ E y then wordWeight wt y else 0)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount hC'nn)
            (mul_nonneg hr (pow_nonneg (by linarith) _))
      _ = _ := by
          simp only [hC', hL, hE, pow_succ]
          ring

open Classical in
/-- The contribution of one set `A` of first extras. -/
theorem perA (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) {K : ℝ}
    (hK : 0 < K) {τ : Tree Pc} {a : G → ℝ} (ha : ∀ g, 0 ≤ a g) {M : Tree Pc → ℝ}
    (H2 : ∀ g ∈ P.gates τ, ∀ ℓ : V →ₗ[F] W, ℓ (P.vec (P.subAt τ g)) ≠ 0 →
      a g ≤ (∑ t ∈ P.parses hP g, if ℓ (P.vec t) ≠ 0 then P.Gop wt M t else 0) / K)
    {h : G} (IH : ∀ g, P.rank g < P.rank h → P.BStat hP wt M τ K W g)
    (ℓ : V →ₗ[F] W) (A : Finset G) :
    (∑ t ∈ P.parses hP h, (if ℓ (P.vec t) ≠ 0 then P.Gc wt τ A t else 0)) * ∏ g ∈ A, a g ≤
      (if A ⊆ P.plantsBelow τ h then antiWt (P.plantsBelow τ) (1 / K) A else 0) *
        P.Zlive hP wt h ℓ := by
  have hr : 0 ≤ 1 / K := by positivity
  by_cases hex : ∃ t ∈ P.parses hP h, ℓ (P.vec t) ≠ 0 ∧ P.Gc wt τ A t ≠ 0
  swap
  · have : ∑ t ∈ P.parses hP h, (if ℓ (P.vec t) ≠ 0 then P.Gc wt τ A t else 0) = 0 := by
      refine sum_eq_zero fun t ht => ?_
      by_cases hl : ℓ (P.vec t) ≠ 0
      · rw [ite_eq_left hl]; by_contra hne; exact hex ⟨t, ht, hl, hne⟩
      · rw [ite_eq_right hl]
    rw [this, zero_mul]
    exact mul_nonneg (ite_nonneg (antiWt_nonneg _ hr _) le_rfl) (Zlive_nonneg hP hwt h ℓ)
  obtain ⟨t₀, ht₀, _, hG₀⟩ := hex
  have ht₀' := (P.mem_parses hP).1 ht₀
  obtain ⟨hgood₀, hnot₀⟩ := Gc_support hP ht₀'.1 hG₀
  have hTG : ∀ g ∈ A, Relation.TransGen P.Edge h g := by
    intro g hg
    have hre := gates_reach ht₀'.1 g (hgood₀.1 g hg).1
    rw [ht₀'.2] at hre
    rcases reach_iff_eq_or_transGen.1 hre with e | e
    · exact absurd (by rw [ht₀'.2, e]; exact hg) hnot₀
    · exact e
  have hsub : A ⊆ P.plantsBelow τ h := fun g hg =>
    mem_plantsBelow.2 ⟨(hgood₀.1 g hg).2.1, hTG g hg⟩
  have hanti : IsAnti (P.plantsBelow τ) A := by
    intro g hg g' hg' hmem
    have htg := (mem_plantsBelow.1 hmem).2
    by_cases e : g = g'
    · subst e; exact lt_irrefl _ (transGen_rank hP htg)
    · exact not_disjoint_of_reach hP htg.to_reflTransGen (hgood₀.2 g' hg' g hg (Ne.symm e))
  have hrank : ∀ g ∈ A, P.rank g < P.rank h := fun g hg => transGen_rank hP (hTG g hg)
  rw [ite_eq_left hsub]
  unfold antiWt
  rw [ite_eq_left hanti]
  set CA := (1 / K) ^ A.card * ∏ g ∈ A, (1 + 1 / K) ^ (P.plantsBelow τ g).card with hCA
  have hCAnn : 0 ≤ CA := mul_nonneg (pow_nonneg hr _)
    (prod_nonneg fun _ _ => pow_nonneg (by linarith) _)
  set Pa := ∏ g ∈ A, a g with hPa
  have hPann : 0 ≤ Pa := prod_nonneg fun _ _ => ha _
  set good : (Pos → Option Sym) → Prop := fun y =>
    ∃ t ∈ P.parses hP h, P.word t = y ∧ ℓ (P.vec t) ≠ 0 ∧ P.Gc wt τ A t ≠ 0 with hgood
  set L : (Pos → Option Sym) → Prop := fun y =>
    ∃ t' ∈ P.parses hP h, P.word t' = y ∧ ℓ (P.vec t') ≠ 0 with hL
  set R : (Pos → Option Sym) → ℝ := fun y => ∑ y' ∈ P.lang hP h,
    (if L y' ∧ (∀ i ∉ P.scopeU A, y' i = y i) then wordWeight wt y' else 0) with hR
  -- group by words
  have hgroup : ∑ t ∈ P.parses hP h, (if ℓ (P.vec t) ≠ 0 then P.Gc wt τ A t else 0) =
      ∑ y ∈ P.lang hP h, ∑ t ∈ P.parses hP h,
        (if P.word t = y then (if ℓ (P.vec t) ≠ 0 then P.Gc wt τ A t else 0) else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_ite_eq, ite_eq_left (show P.word t ∈ P.lang hP h from mem_image_of_mem _ ht)]
  -- each word
  have hword : ∀ y ∈ P.lang hP h, (∑ t ∈ P.parses hP h,
      (if P.word t = y then (if ℓ (P.vec t) ≠ 0 then P.Gc wt τ A t else 0) else 0)) * Pa ≤
        if good y then CA * R y else 0 := by
    intro y _
    by_cases hg : good y
    · rw [ite_eq_left hg]
      obtain ⟨t₁, ht₁, hw₁, hl₁, hG₁⟩ := hg
      have hy : ∀ i ∉ P.scope h, y i = none := by
        rw [← hw₁]; exact word_none_of_parses hP ht₁
      have h1 : ∑ t ∈ P.parses hP h,
          (if P.word t = y then (if ℓ (P.vec t) ≠ 0 then P.Gc wt τ A t else 0) else 0) ≤
            P.wOut wt A y := by
        refine le_trans (sum_le_sum fun t _ => ?_) (Gc_flow hP hwt τ h A y hy)
        by_cases hw : P.word t = y
        · rw [ite_eq_left hw, ite_eq_left hw]
          by_cases hl : ℓ (P.vec t) ≠ 0
          · rw [ite_eq_left hl]
          · rw [ite_eq_right hl]; exact Gc_nonneg hwt τ A t
        · rw [ite_eq_right hw, ite_eq_right hw]
      have h2 := replacement hP hwt hK ha H2 IH ℓ A t₁ ht₁ hl₁ (Gc_support hP
        ((P.mem_parses hP).1 ht₁).1 hG₁).1 hrank
      rw [hw₁] at h2
      calc _ ≤ P.wOut wt A y * Pa := mul_le_mul_of_nonneg_right h1 hPann
        _ ≤ _ := h2
    · rw [ite_eq_right hg]
      refine le_of_eq ?_
      rw [sum_eq_zero, zero_mul]
      intro t ht
      by_cases hw : P.word t = y
      · rw [ite_eq_left hw]
        by_cases hl : ℓ (P.vec t) ≠ 0
        · rw [ite_eq_left hl]; by_contra hne; exact hg ⟨t, ht, hw, hl, hne⟩
        · rw [ite_eq_right hl]
      · rw [ite_eq_right hw]
  -- distinct templates give disjoint word sets
  have hcount : ∑ y ∈ P.lang hP h, (if good y then R y else 0) ≤ P.Zlive hP wt h ℓ := by
    have e : ∀ y, (if good y then R y else 0) = ∑ y' ∈ P.lang hP h,
        (if good y ∧ L y' ∧ (∀ i ∉ P.scopeU A, y' i = y i) then wordWeight wt y' else 0) := by
      intro y
      by_cases hg : good y
      · rw [ite_eq_left hg]
        refine sum_congr rfl fun y' _ => ?_
        by_cases hc : L y' ∧ (∀ i ∉ P.scopeU A, y' i = y i)
        · rw [ite_eq_left hc, ite_eq_left (⟨hg, hc⟩ : _ ∧ _)]
        · rw [ite_eq_right hc, ite_eq_right (fun hh => hc hh.2)]
      · rw [ite_eq_right hg]
        exact (sum_eq_zero fun y' _ => ite_eq_right fun hh => hg hh.1).symm
    simp only [e]
    rw [sum_comm]
    unfold Zlive
    refine sum_le_sum fun y' _ => ?_
    by_cases hL' : L y'
    · rw [ite_eq_left hL']
      have : ∀ y : Pos → Option Sym,
          (if good y ∧ L y' ∧ (∀ i ∉ P.scopeU A, y' i = y i) then wordWeight wt y' else 0) =
            if good y ∧ (∀ i ∉ P.scopeU A, y' i = y i) then wordWeight wt y' else 0 := by
        intro y
        by_cases hc : good y ∧ (∀ i ∉ P.scopeU A, y' i = y i)
        · rw [ite_eq_left hc, ite_eq_left (⟨hc.1, hL', hc.2⟩ : _ ∧ _ ∧ _)]
        · rw [ite_eq_right hc, ite_eq_right (fun hh => hc ⟨hh.1, hh.2.2⟩)]
      simp only [this]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard : ((P.lang hP h).filter
          (fun y => good y ∧ ∀ i ∉ P.scopeU A, y' i = y i)).card ≤ 1 := by
        refine card_le_one.2 fun y₁ h₁ y₂ h₂ => ?_
        rw [mem_filter] at h₁ h₂
        obtain ⟨⟨s₁, hs₁, hw₁, -, hG₁⟩, e₁⟩ := h₁.2
        obtain ⟨⟨s₂, hs₂, hw₂, -, hG₂⟩, e₂⟩ := h₂.2
        funext i
        by_cases hi : i ∈ P.scopeU A
        · obtain ⟨g, hg, hig⟩ := mem_scopeU.1 hi
          have v₁ := ((P.mem_parses hP).1 hs₁).1
          have v₂ := ((P.mem_parses hP).1 hs₂).1
          obtain ⟨a₁, -, b₁⟩ := (Gc_support hP v₁ hG₁).1.1 g hg
          obtain ⟨a₂, -, b₂⟩ := (Gc_support hP v₂ hG₂).1.1 g hg
          rw [← hw₁, ← hw₂, ← word_subAt hP v₁ a₁ hig, ← word_subAt hP v₂ a₂ hig, b₁, b₂]
        · rw [← e₁ i hi, ← e₂ i hi]
      have hw := wordWeight_nonneg hwt y'
      calc _ ≤ (1 : ℝ) * wordWeight wt y' :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hw
        _ = _ := one_mul _
    · rw [ite_eq_right hL']
      exact le_of_eq (sum_eq_zero fun y _ => ite_eq_right fun hh => hL' hh.2.1)
  rw [hgroup, sum_mul]
  calc _ ≤ ∑ y ∈ P.lang hP h, (if good y then CA * R y else 0) := sum_le_sum hword
    _ = CA * ∑ y ∈ P.lang hP h, (if good y then R y else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
    _ ≤ CA * P.Zlive hP wt h ℓ := mul_le_mul_of_nonneg_left hcount hCAnn

open Classical in
/-- The B-statement for every gate (strictly reachable planted gates in the exponent). -/
theorem bstat (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) {K : ℝ}
    (hK : 0 < K) {τ : Tree Pc} (hτ : P.Valid τ) {a : G → ℝ} (ha : ∀ g, 0 ≤ a g)
    {M : Tree Pc → ℝ} (hM : ∀ t, 0 ≤ M t)
    (H1 : ∀ t, P.Valid t → M t ≤ P.Gop wt M t + P.extra τ a t)
    (H2 : ∀ g ∈ P.gates τ, ∀ ℓ : V →ₗ[F] W, ℓ (P.vec (P.subAt τ g)) ≠ 0 →
      a g ≤ (∑ t ∈ P.parses hP g, if ℓ (P.vec t) ≠ 0 then P.Gop wt M t else 0) / K) :
    ∀ h, P.BStat hP wt M τ K W h := by
  have hr : 0 ≤ 1 / K := by positivity
  -- the order of planted gates
  have hirr : ∀ g, g ∉ P.plantsBelow τ g := fun g hg =>
    lt_irrefl _ (transGen_rank hP (mem_plantsBelow.1 hg).2)
  have htr : ∀ g d, d ∈ P.plantsBelow τ g → P.plantsBelow τ d ⊆ P.plantsBelow τ g :=
    fun g d hd x hx => mem_plantsBelow.2 ⟨(mem_plantsBelow.1 hx).1,
      (mem_plantsBelow.1 hd).2.trans (mem_plantsBelow.1 hx).2⟩
  have hdis : ∀ g ∈ P.gates τ, ∀ g' ∈ P.gates τ, g ≠ g' → g ∉ P.plantsBelow τ g' →
      g' ∉ P.plantsBelow τ g → Disjoint (P.plantsBelow τ g) (P.plantsBelow τ g') := by
    intro g hg g' hg' hne h1 h2
    rw [disjoint_left]
    intro x hx hx'
    have s1 := transGen_scope hP (mem_plantsBelow.1 hx).2
    have s2 := transGen_scope hP (mem_plantsBelow.1 hx').2
    have hnd : ¬ Disjoint (P.scope g) (P.scope g') := by
      intro hd
      obtain ⟨i, hi⟩ := hP.scope_ne x
      exact disjoint_left.1 hd (s1 hi) (s2 hi)
    rcases reach_of_not_disjoint hP hτ hg hg' hnd with hre | hre
    · rcases reach_iff_eq_or_transGen.1 hre with e | e
      · exact hne e
      · exact h2 (mem_plantsBelow.2 ⟨hg', e⟩)
    · rcases reach_iff_eq_or_transGen.1 hre with e | e
      · exact hne e.symm
      · exact h1 (mem_plantsBelow.2 ⟨hg, e⟩)
  intro h
  induction hrk : P.rank h using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  intro ℓ
  have IH : ∀ g, P.rank g < P.rank h → P.BStat hP wt M τ K W g :=
    fun g hg => ih _ (hrk ▸ hg) g rfl
  calc ∑ t ∈ P.parses hP h, (if ℓ (P.vec t) ≠ 0 then P.Gop wt M t else 0)
      ≤ ∑ t ∈ P.parses hP h, ∑ A, (if ℓ (P.vec t) ≠ 0 then P.Gc wt τ A t else 0) *
          ∏ g ∈ A, a g := by
        refine sum_le_sum fun t ht => ?_
        by_cases hl : ℓ (P.vec t) ≠ 0
        · rw [ite_eq_left hl, sum_congr rfl (fun A _ => by rw [ite_eq_left hl])]
          exact Gop_le_expansion' hP τ hM H1 ((P.mem_parses hP).1 ht).1
        · rw [ite_eq_right hl, sum_congr rfl (fun A _ => by rw [ite_eq_right hl])]
          simp
    _ = ∑ A, (∑ t ∈ P.parses hP h, (if ℓ (P.vec t) ≠ 0 then P.Gc wt τ A t else 0)) *
          ∏ g ∈ A, a g := by
        rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ A, (if A ⊆ P.plantsBelow τ h then antiWt (P.plantsBelow τ) (1 / K) A else 0) *
          P.Zlive hP wt h ℓ := sum_le_sum fun A _ => perA hP hwt hK ha H2 IH ℓ A
    _ = (∑ A ∈ (P.plantsBelow τ h).powerset, antiWt (P.plantsBelow τ) (1 / K) A) *
          P.Zlive hP wt h ℓ := by
        rw [← sum_mul, ← sum_filter]
        congr 2
        ext A; simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Zlive_nonneg hP hwt h ℓ)
        exact antichain_sum_le (P.plantsBelow τ) hr hirr htr (P.gates τ) hdis
          (P.plantsBelow τ h) (filter_subset _ _) (fun g hg => htr h g hg)

open Classical in
/-- **First extras (note §4).** The live thinned mass at `h` for a test `ℓ` is at most
`(1+1/K)^d Z_h(ℓ)`, `d` the number of planted gates reachable from `h` (including `h`). The
promise `ParseInv` is not needed. -/
theorem first_extras_gen {F V Pos Sym G Pc W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype G] [DecidableEq G] [Fintype Pos] [DecidableEq Pos]
    [Fintype Pc] [DecidableEq (Pos → Option Sym)]
    (P : Program F V Pos Sym G Pc) (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a)
    {K : ℝ} (hK : 0 < K) {τ : Tree Pc} (hτ : P.Valid τ)
    (a : G → ℝ) (ha : ∀ g, 0 ≤ a g) (M : Tree Pc → ℝ) (hM : ∀ t, 0 ≤ M t)
    (H1 : ∀ t, P.Valid t → M t ≤ P.Gop wt M t + P.extra τ a t)
    (H2 : ∀ g ∈ P.gates τ, ∀ ℓ : V →ₗ[F] W, ℓ (P.vec (P.subAt τ g)) ≠ 0 →
      a g ≤ (∑ t ∈ P.parses hP g, if ℓ (P.vec t) ≠ 0 then P.Gop wt M t else 0) / K)
    (h : G) (ℓ : V →ₗ[F] W) :
    ∑ t ∈ P.parses hP h, (if ℓ (P.vec t) ≠ 0 then M t else 0) ≤
      (1 + 1 / K) ^ ((P.gates τ).filter (fun g => P.Reach h g)).card * P.Zlive hP wt h ℓ := by
  have hr : 0 ≤ 1 / K := by positivity
  have hB := bstat hP hwt hK hτ ha hM H1 H2 h ℓ
  set SB := ∑ t ∈ P.parses hP h, (if ℓ (P.vec t) ≠ 0 then P.Gop wt M t else 0) with hSB
  have hZ := Zlive_nonneg hP hwt h ℓ
  have hsubD : P.plantsBelow τ h ⊆ (P.gates τ).filter (fun g => P.Reach h g) := by
    intro g hg
    rw [mem_filter]
    exact ⟨(mem_plantsBelow.1 hg).1, (mem_plantsBelow.1 hg).2.to_reflTransGen⟩
  set cond : Prop := h ∈ P.gates τ ∧ ℓ (P.vec (P.subAt τ h)) ≠ 0 with hcond
  have hext : ∑ t ∈ P.parses hP h, (if ℓ (P.vec t) ≠ 0 then P.extra τ a t else 0) ≤
      if cond then a h else 0 := by
    calc _ ≤ ∑ t ∈ P.parses hP h, (if t = P.subAt τ h then (if cond then a h else 0) else 0) := by
          refine sum_le_sum fun t ht => ?_
          have ht' := (P.mem_parses hP).1 ht
          by_cases hl : ℓ (P.vec t) ≠ 0
          · rw [ite_eq_left hl]
            unfold extra
            by_cases hc : P.gate t ∈ P.gates τ ∧ t = P.subAt τ (P.gate t)
            · rw [ite_eq_left hc]
              rw [ht'.2] at hc
              rw [ite_eq_left hc.2, ht'.2]
              have hcd : cond := ⟨hc.1, by rw [← hc.2]; exact hl⟩
              rw [ite_eq_left hcd]
            · rw [ite_eq_right hc]
              exact ite_nonneg (ite_nonneg (ha h) le_rfl) le_rfl
          · rw [ite_eq_right hl]
            exact ite_nonneg (ite_nonneg (ha h) le_rfl) le_rfl
      _ ≤ _ := by
          rw [sum_ite_eq']
          split_ifs <;> first | exact le_rfl | exact ha h
  have hMB : ∑ t ∈ P.parses hP h, (if ℓ (P.vec t) ≠ 0 then M t else 0) ≤
      SB + ∑ t ∈ P.parses hP h, (if ℓ (P.vec t) ≠ 0 then P.extra τ a t else 0) := by
    rw [hSB, ← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    by_cases hl : ℓ (P.vec t) ≠ 0
    · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left hl]
      exact H1 t ((P.mem_parses hP).1 ht).1
    · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right hl, add_zero]
  by_cases hc : cond
  · rw [ite_eq_left hc] at hext
    have hah : a h ≤ SB / K := H2 h hc.1 ℓ hc.2
    have hcard : (P.plantsBelow τ h).card + 1 ≤
        ((P.gates τ).filter (fun g => P.Reach h g)).card := by
      rw [← card_insert_of_notMem (fun hh => lt_irrefl _ (transGen_rank hP
        (mem_plantsBelow.1 hh).2))]
      refine card_le_card fun g hg => ?_
      rcases mem_insert.1 hg with rfl | hg
      · rw [mem_filter]; exact ⟨hc.1, Relation.ReflTransGen.refl⟩
      · exact hsubD hg
    calc _ ≤ SB + SB / K := by linarith
      _ = (1 + 1 / K) * SB := by ring
      _ ≤ (1 + 1 / K) * ((1 + 1 / K) ^ (P.plantsBelow τ h).card * P.Zlive hP wt h ℓ) :=
          mul_le_mul_of_nonneg_left hB (by linarith)
      _ = (1 + 1 / K) ^ ((P.plantsBelow τ h).card + 1) * P.Zlive hP wt h ℓ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hcard) hZ
  · rw [ite_eq_right hc] at hext
    calc _ ≤ SB := by linarith
      _ ≤ _ := hB
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith) (card_le_card hsubD)) hZ

open Classical in
/-- **First extras (note §4)**, in the form of the task specification (the parse-invariance
hypothesis is not needed; see `first_extras_gen`). -/
theorem first_extras {F V Pos Sym G Pc W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype G] [DecidableEq G] [Fintype Pos] [DecidableEq Pos]
    [Fintype Pc] [DecidableEq (Pos → Option Sym)]
    (P : Program F V Pos Sym G Pc) (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a)
    {K : ℝ} (hK : 0 < K) {τ : Tree Pc} (hτ : P.Valid τ)
    (a : G → ℝ) (ha : ∀ g, 0 ≤ a g) (M : Tree Pc → ℝ) (hM : ∀ t, 0 ≤ M t)
    (H1 : ∀ t, P.Valid t → M t ≤ P.Gop wt M t + P.extra τ a t)
    (H2 : ∀ g ∈ P.gates τ, ∀ ℓ : V →ₗ[F] W, ℓ (P.vec (P.subAt τ g)) ≠ 0 →
      a g ≤ (∑ t ∈ P.parses hP g, if ℓ (P.vec t) ≠ 0 then P.Gop wt M t else 0) / K)
    (h : G) (ℓ : V →ₗ[F] W) (_hinv : P.ParseInv hP h ℓ) :
    ∑ t ∈ P.parses hP h, (if ℓ (P.vec t) ≠ 0 then M t else 0) ≤
      (1 + 1 / K) ^ ((P.gates τ).filter (fun g => P.Reach h g)).card * P.Zlive hP wt h ℓ :=
  first_extras_gen P hP hwt hK hτ a ha M hM H1 H2 h ℓ

end Program

end FilteredWords
