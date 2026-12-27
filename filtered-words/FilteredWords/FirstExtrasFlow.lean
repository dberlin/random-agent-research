module

public import FilteredWords.FirstExtrasCoef

@[expose] public section

/-! # Template flow bound (note §4)

"For this fixed template, the sum of context flows through the specified holes is at most one":
for a word `y` on the scope of `g`, the coefficients `cF t A` (resp. `Gc A t`) of all parses `t` of
`g` with word `y` sum to at most `wOut A y`, the position weight of `y` outside the holes. -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset

namespace Program

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {P : Program F V Pos Sym G Pc}
variable [Fintype G] [DecidableEq G] [Fintype Pos] [DecidableEq Pos] [Fintype Pc]
  [DecidableEq (Pos → Option Sym)]

/-- Sum over the parses of a piece. -/
noncomputable def pieceSum (P : Program F V Pos Sym G Pc) (hP : P.WF) (f : Tree Pc → ℝ) (π : Pc) :
    ℝ :=
  if P.arity π = 0 then f (.leaf π)
  else if P.arity π = 1 then ∑ t₁ ∈ P.parses hP (P.child1 π), f (.un π t₁)
  else ∑ t₁ ∈ P.parses hP (P.child1 π), ∑ t₂ ∈ P.parses hP (P.child2 π), f (.bin π t₁ t₂)

/-- Decomposition of the parses of a gate by their top piece. -/
theorem sum_parses_decomp (hP : P.WF) (g : G) (f : Tree Pc → ℝ) :
    ∑ t ∈ P.parses hP g, f t = ∑ π ∈ univ.filter (fun π => P.owner π = g), P.pieceSum hP f π := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Tree.top) (t := univ.filter (fun π => P.owner π = g))]
  swap
  · intro t ht
    rw [P.mem_parses] at ht
    simp only [mem_filter, mem_univ, true_and]
    exact ht.2
  refine sum_congr rfl fun π hπ => ?_
  simp only [mem_filter, mem_univ, true_and] at hπ
  unfold pieceSum
  have hle := hP.arity_le π
  by_cases h0 : P.arity π = 0
  · simp only [h0, ite_true]
    have : (P.parses hP g).filter (fun t => t.top = π) = {Tree.leaf π} := by
      ext t
      simp only [mem_filter, P.mem_parses, mem_singleton]
      constructor
      · rintro ⟨⟨hv, _⟩, htop⟩
        cases t with
        | leaf π' => simp only [Tree.top] at htop; rw [htop]
        | un π' t₁ =>
          simp only [Tree.top] at htop; subst htop; exact absurd hv.1 (by omega)
        | bin π' t₁ t₂ =>
          simp only [Tree.top] at htop; subst htop; exact absurd hv.1 (by omega)
      · rintro rfl
        exact ⟨⟨h0, hπ⟩, rfl⟩
    rw [this, sum_singleton]
  by_cases h1 : P.arity π = 1
  · rw [ite_eq_right h0, ite_eq_left h1]
    have : (P.parses hP g).filter (fun t => t.top = π) =
        (P.parses hP (P.child1 π)).image (Tree.un π) := by
      ext t
      simp only [mem_filter, P.mem_parses, mem_image]
      constructor
      · rintro ⟨⟨hv, _⟩, htop⟩
        cases t with
        | leaf π' =>
          simp only [Tree.top] at htop; rw [htop] at hv
          have hv' : P.arity π = 0 := hv
          omega
        | un π' t₁ =>
          simp only [Tree.top] at htop; subst htop
          exact ⟨t₁, ⟨hv.2.2, hv.2.1⟩, rfl⟩
        | bin π' t₁ t₂ =>
          simp only [Tree.top] at htop; subst htop; exact absurd hv.1 (by omega)
      · rintro ⟨t₁, ⟨hv, hg⟩, rfl⟩
        exact ⟨⟨⟨h1, hg, hv⟩, hπ⟩, rfl⟩
    rw [this, sum_image (fun x _ y _ h => Tree.un.inj h |>.2)]
  · have h2 : P.arity π = 2 := by omega
    simp only [h0, h1, ite_false]
    have : (P.parses hP g).filter (fun t => t.top = π) =
        (P.parses hP (P.child1 π) ×ˢ P.parses hP (P.child2 π)).image
          (fun p => Tree.bin π p.1 p.2) := by
      ext t
      simp only [mem_filter, P.mem_parses, mem_image, mem_product, Prod.exists]
      constructor
      · rintro ⟨⟨hv, _⟩, htop⟩
        cases t with
        | leaf π' =>
          simp only [Tree.top] at htop; rw [htop] at hv
          have hv' : P.arity π = 0 := hv
          omega
        | un π' t₁ =>
          simp only [Tree.top] at htop; subst htop; exact absurd hv.1 (by omega)
        | bin π' t₁ t₂ =>
          simp only [Tree.top] at htop; subst htop
          exact ⟨t₁, t₂, ⟨⟨hv.2.2.2.1, hv.2.1⟩, ⟨hv.2.2.2.2, hv.2.2.1⟩⟩, rfl⟩
      · rintro ⟨t₁, t₂, ⟨⟨hv1, hg1⟩, ⟨hv2, hg2⟩⟩, rfl⟩
        exact ⟨⟨⟨h2, hg1, hg2, hv1, hv2⟩, hπ⟩, rfl⟩
    rw [this, sum_image (fun x _ y _ h => by
      obtain ⟨-, h1, h2⟩ := Tree.bin.inj h; exact Prod.ext h1 h2), sum_product]

/-- Restriction of a word to a set of positions. -/
def restr (S : Finset Pos) (y : Pos → Option Sym) : Pos → Option Sym :=
  fun i => if i ∈ S then y i else none

theorem word_bin_eq (hP : P.WF) {π : Pc} {t₁ t₂ : Tree Pc} (ht : P.Valid (.bin π t₁ t₂))
    {y : Pos → Option Sym} (hy : P.word (.bin π t₁ t₂) = y) :
    P.word t₁ = restr (P.scope (P.child1 π)) y ∧ P.word t₂ = restr (P.scope (P.child2 π)) y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  subst hy
  have hd := hP.bin_disj π h1
  constructor
  · funext i
    simp only [restr, word]
    by_cases hi : i ∈ P.scope (P.child1 π)
    · have : i ∉ P.scope (P.gate t₂) := by rw [h3]; exact disjoint_left.1 hd hi
      simp [hi, word_eq_none_of_not_mem hP h5 this]
    · have : i ∉ P.scope (P.gate t₁) := by rw [h2]; exact hi
      simp [hi, word_eq_none_of_not_mem hP h4 this]
  · funext i
    simp only [restr, word]
    by_cases hi : i ∈ P.scope (P.child2 π)
    · have : i ∉ P.scope (P.gate t₁) := by rw [h2]; exact disjoint_right.1 hd hi
      simp [hi, word_eq_none_of_not_mem hP h4 this]
    · have : i ∉ P.scope (P.gate t₂) := by rw [h3]; exact hi
      simp [hi, word_eq_none_of_not_mem hP h5 this]

theorem mem_scopeU {A : Finset G} {i : Pos} : i ∈ P.scopeU A ↔ ∃ g ∈ A, i ∈ P.scope g := by
  simp [scopeU]

theorem wOut_bin (hP : P.WF) (wt : Pos → Sym → ℝ) {π : Pc} (h2 : P.arity π = 2) {A : Finset G}
    (hA : A ⊆ P.reachSet (P.child1 π) ∪ P.reachSet (P.child2 π)) {y : Pos → Option Sym}
    (hy : ∀ i ∉ P.scope (P.owner π), y i = none) :
    P.wOut wt (A ∩ P.reachSet (P.child1 π)) (restr (P.scope (P.child1 π)) y) *
      P.wOut wt (A ∩ P.reachSet (P.child2 π)) (restr (P.scope (P.child2 π)) y) =
      P.wOut wt A y := by
  unfold wOut
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hd := hP.bin_disj π h2
  have hu := hP.bin_union π h2
  have U1 : ∀ {j}, j ∈ P.scopeU (A ∩ P.reachSet (P.child1 π)) → j ∈ P.scope (P.child1 π) := by
    intro j hj
    obtain ⟨g, hg, hj⟩ := mem_scopeU.1 hj
    exact reachSet_scope hP (mem_inter.1 hg).2 hj
  have U2 : ∀ {j}, j ∈ P.scopeU (A ∩ P.reachSet (P.child2 π)) → j ∈ P.scope (P.child2 π) := by
    intro j hj
    obtain ⟨g, hg, hj⟩ := mem_scopeU.1 hj
    exact reachSet_scope hP (mem_inter.1 hg).2 hj
  have UU : i ∈ P.scopeU A ↔ i ∈ P.scopeU (A ∩ P.reachSet (P.child1 π)) ∨
      i ∈ P.scopeU (A ∩ P.reachSet (P.child2 π)) := by
    simp only [mem_scopeU, mem_inter]
    constructor
    · rintro ⟨g, hg, hi⟩
      rcases mem_union.1 (hA hg) with h | h
      · exact Or.inl ⟨g, ⟨hg, h⟩, hi⟩
      · exact Or.inr ⟨g, ⟨hg, h⟩, hi⟩
    · rintro (⟨g, ⟨hg, _⟩, hi⟩ | ⟨g, ⟨hg, _⟩, hi⟩)
      · exact ⟨g, hg, hi⟩
      · exact ⟨g, hg, hi⟩
  by_cases h1 : i ∈ P.scope (P.child1 π)
  · have h2' : i ∉ P.scope (P.child2 π) := disjoint_left.1 hd h1
    have n2 : i ∉ P.scopeU (A ∩ P.reachSet (P.child2 π)) := fun h => h2' (U2 h)
    simp only [restr, h1, h2', ite_true, ite_false, Option.elim_none, ite_self, mul_one, UU, n2,
      or_false]
  · by_cases h2' : i ∈ P.scope (P.child2 π)
    · have n1 : i ∉ P.scopeU (A ∩ P.reachSet (P.child1 π)) := fun h => h1 (U1 h)
      simp only [restr, h1, h2', ite_true, ite_false, Option.elim_none, ite_self, one_mul, UU, n1,
        false_or]
    · have hyi : y i = none := hy i (by rw [← hu, mem_union]; tauto)
      simp [restr, h1, h2', hyi]

/-- The template flow statement at gate `g`. -/
def FlowAt (P : Program F V Pos Sym G Pc) (hP : P.WF) (wt : Pos → Sym → ℝ) (τ : Tree Pc) (g : G) :
    Prop :=
  ∀ (A : Finset G) (y : Pos → Option Sym), (∀ i ∉ P.scope g, y i = none) →
    ∑ t ∈ P.parses hP g, (if P.word t = y then P.cF wt τ t A else 0) ≤ P.wOut wt A y

theorem piece_bound (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (τ : Tree Pc)
    {h : G} (IH : ∀ c, P.rank c < P.rank h → P.FlowAt hP wt τ c) {A : Finset G}
    {y : Pos → Option Sym} (hy : ∀ i ∉ P.scope h, y i = none) {π : Pc} (hπ : P.owner π = h) :
    P.pieceSum hP (fun t => if P.word t = y then P.gbody wt τ A t else 0) π ≤
      (by classical exact
        if ∃ t, P.Valid t ∧ t.top = π ∧ P.word t = y then P.wOut wt A y else 0) := by
  classical
  have hle := hP.arity_le π
  by_cases hex : ∃ t, P.Valid t ∧ t.top = π ∧ P.word t = y
  · simp only [hex, ite_true]
    unfold pieceSum
    by_cases h0 : P.arity π = 0
    · rw [ite_eq_left h0]
      simp only [gbody]
      split_ifs with hw hA
      · subst hA; rw [wOut_empty, hw]
      · exact wOut_nonneg hwt A y
      · exact wOut_nonneg hwt A y
    rw [ite_eq_right h0]
    by_cases h1 : P.arity π = 1
    · rw [ite_eq_left h1]
      simp only [gbody, word]
      have hr : P.rank (P.child1 π) < P.rank h := hπ ▸ hP.rank1 π (by omega)
      refine IH _ hr A y ?_
      intro i hi; apply hy; rwa [← hπ, ← hP.un_scope π h1]
    rw [ite_eq_right h1]
    have h2 : P.arity π = 2 := by omega
    simp only [gbody]
    by_cases hA : A ⊆ P.reachSet (P.child1 π) ∪ P.reachSet (P.child2 π)
    · have hr1 : P.rank (P.child1 π) < P.rank h := hπ ▸ hP.rank1 π (by omega)
      have hr2 : P.rank (P.child2 π) < P.rank h := hπ ▸ hP.rank2 π h2
      set A₁ := A ∩ P.reachSet (P.child1 π)
      set A₂ := A ∩ P.reachSet (P.child2 π)
      set y₁ := restr (P.scope (P.child1 π)) y
      set y₂ := restr (P.scope (P.child2 π)) y
      calc _ ≤ ∑ t₁ ∈ P.parses hP (P.child1 π), ∑ t₂ ∈ P.parses hP (P.child2 π),
              (if P.word t₁ = y₁ then P.cF wt τ t₁ A₁ else 0) *
                (if P.word t₂ = y₂ then P.cF wt τ t₂ A₂ else 0) := by
            refine sum_le_sum fun t₁ ht₁ => sum_le_sum fun t₂ ht₂ => ?_
            have v1 := (P.mem_parses hP).1 ht₁
            have v2 := (P.mem_parses hP).1 ht₂
            have hv : P.Valid (.bin π t₁ t₂) := ⟨h2, v1.2, v2.2, v1.1, v2.1⟩
            by_cases hw : P.word (.bin π t₁ t₂) = y
            · obtain ⟨w1, w2⟩ := word_bin_eq hP hv hw
              rw [ite_eq_left hw, ite_eq_left hA, ite_eq_left w1, ite_eq_left w2]
            · rw [ite_eq_right hw]
              exact mul_nonneg (ite_nonneg (cF_nonneg hwt τ _ _) le_rfl)
                (ite_nonneg (cF_nonneg hwt τ _ _) le_rfl)
        _ = (∑ t₁ ∈ P.parses hP (P.child1 π), if P.word t₁ = y₁ then P.cF wt τ t₁ A₁ else 0) *
              (∑ t₂ ∈ P.parses hP (P.child2 π), if P.word t₂ = y₂ then P.cF wt τ t₂ A₂ else 0) :=
            (sum_mul_sum _ _ _ _).symm
        _ ≤ P.wOut wt A₁ y₁ * P.wOut wt A₂ y₂ := by
            refine mul_le_mul (IH _ hr1 A₁ y₁ ?_) (IH _ hr2 A₂ y₂ ?_)
              (sum_nonneg fun _ _ => ite_nonneg (cF_nonneg hwt τ _ _) le_rfl)
              (wOut_nonneg hwt _ _)
            · intro i hi; simp [y₁, restr, hi]
            · intro i hi; simp [y₂, restr, hi]
        _ = P.wOut wt A y := wOut_bin hP wt h2 hA (hπ ▸ hy)
    · simp only [hA, ite_false, ite_self, sum_const_zero]
      exact wOut_nonneg hwt A y
  · simp only [hex, ite_false]
    refine le_of_eq ?_
    unfold pieceSum
    split_ifs with h0 h1
    · exact ite_eq_right (fun hw => hex ⟨.leaf π, h0, rfl, hw⟩)
    · refine sum_eq_zero fun t₁ ht₁ => ite_eq_right (fun hw => hex ⟨.un π t₁, ?_, rfl, hw⟩)
      have v1 := (P.mem_parses hP).1 ht₁
      exact ⟨h1, v1.2, v1.1⟩
    · refine sum_eq_zero fun t₁ ht₁ => sum_eq_zero fun t₂ ht₂ =>
        ite_eq_right (fun hw => hex ⟨.bin π t₁ t₂, ?_, rfl, hw⟩)
      have v1 := (P.mem_parses hP).1 ht₁
      have v2 := (P.mem_parses hP).1 ht₂
      exact ⟨by omega, v1.2, v2.2, v1.1, v2.1⟩

theorem Gc_flow_of (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (τ : Tree Pc)
    (h : G) (IH : ∀ c, P.rank c < P.rank h → P.FlowAt hP wt τ c) (A : Finset G)
    (y : Pos → Option Sym) (hy : ∀ i ∉ P.scope h, y i = none) :
    ∑ t ∈ P.parses hP h, (if P.word t = y then P.Gc wt τ A t else 0) ≤ P.wOut wt A y := by
  classical
  set m : ℝ := ((P.mult h y : ℕ) : ℝ) with hm
  have e1 : ∀ t ∈ P.parses hP h, (if P.word t = y then P.Gc wt τ A t else 0) =
      m⁻¹ * (if P.word t = y then P.gbody wt τ A t else 0) := by
    intro t ht
    rw [P.mem_parses] at ht
    by_cases hw : P.word t = y
    · rw [ite_eq_left hw, ite_eq_left hw, Gc, ht.2, hw]
    · rw [ite_eq_right hw, ite_eq_right hw, mul_zero]
  rw [sum_congr rfl e1, ← mul_sum]
  have key : ∑ t ∈ P.parses hP h, (if P.word t = y then P.gbody wt τ A t else 0) ≤
      m * P.wOut wt A y := by
    rw [sum_parses_decomp]
    calc _ ≤ ∑ π ∈ univ.filter (fun π => P.owner π = h),
          (if ∃ t, P.Valid t ∧ t.top = π ∧ P.word t = y then P.wOut wt A y else 0) := by
          refine sum_le_sum fun π hπ => ?_
          simp only [mem_filter, mem_univ, true_and] at hπ
          convert piece_bound hP hwt τ IH hy hπ
      _ = m * P.wOut wt A y := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, hm]
          congr 2
          unfold mult
          congr 1
          ext x
          simp only [mem_filter]
  have hw : 0 ≤ P.wOut wt A y := wOut_nonneg hwt A y
  rcases eq_or_ne m 0 with h0 | h0
  · rw [h0, inv_zero, zero_mul]; exact hw
  · calc m⁻¹ * _ ≤ m⁻¹ * (m * P.wOut wt A y) :=
          mul_le_mul_of_nonneg_left key (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = P.wOut wt A y := by field_simp

theorem cF_flow (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (τ : Tree Pc) :
    ∀ g, P.FlowAt hP wt τ g := by
  classical
  intro g
  induction hr : P.rank g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
  intro A y hy
  have IH : ∀ c, P.rank c < P.rank g → P.FlowAt hP wt τ c := fun c hc => ih _ (hr ▸ hc) c rfl
  have hsplit : ∑ t ∈ P.parses hP g, (if P.word t = y then P.cF wt τ t A else 0) =
      ∑ t ∈ P.parses hP g, (if P.word t = y then P.Gc wt τ A t else 0) +
        ∑ t ∈ P.parses hP g, (if P.word t = y then P.ext τ A t else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases hw : P.word t = y
    · rw [ite_eq_left hw, ite_eq_left hw, ite_eq_left hw, cF_eq]
    · rw [ite_eq_right hw, ite_eq_right hw, ite_eq_right hw, add_zero]
  rw [hsplit]
  by_cases hAg : A = {g}
  · have z : ∑ t ∈ P.parses hP g, (if P.word t = y then P.Gc wt τ A t else 0) = 0 := by
      refine sum_eq_zero fun t ht => ?_
      have ht' := (P.mem_parses hP).1 ht
      by_cases hw : P.word t = y
      · rw [ite_eq_left hw]
        by_contra hne
        have := (Gc_support hP ht'.1 hne).2
        rw [hAg, ht'.2] at this
        exact this (mem_singleton_self g)
      · rw [ite_eq_right hw]
    have e1 : ∑ t ∈ P.parses hP g, (if P.word t = y then P.ext τ A t else 0) ≤ 1 := by
      calc _ ≤ ∑ t ∈ P.parses hP g, (if t = P.subAt τ g then (1 : ℝ) else 0) := by
            refine sum_le_sum fun t ht => ?_
            have ht' := (P.mem_parses hP).1 ht
            by_cases hw : P.word t = y
            · rw [ite_eq_left hw]
              unfold ext
              by_cases hc : A = {P.gate t} ∧ P.gate t ∈ P.gates τ ∧ t = P.subAt τ (P.gate t)
              · have : t = P.subAt τ g := by rw [← ht'.2]; exact hc.2.2
                rw [ite_eq_left hc, ite_eq_left this]
              · rw [ite_eq_right hc]; exact ite_nonneg zero_le_one le_rfl
            · rw [ite_eq_right hw]; exact ite_nonneg zero_le_one le_rfl
        _ ≤ 1 := by
            rw [sum_ite_eq']
            split_ifs <;> norm_num
    have w1 : P.wOut wt A y = 1 := by
      rw [hAg]
      unfold wOut
      refine prod_eq_one fun i _ => ?_
      by_cases hi : i ∈ P.scopeU {g}
      · rw [ite_eq_left hi]
      · rw [ite_eq_right hi, hy i (by simpa [scopeU] using hi)]
        rfl
    rw [z, zero_add, w1]
    exact e1
  · have z : ∑ t ∈ P.parses hP g, (if P.word t = y then P.ext τ A t else 0) = 0 := by
      refine sum_eq_zero fun t ht => ?_
      by_cases hw : P.word t = y
      · rw [ite_eq_left hw]
        by_contra hne
        have := (ext_ne_zero hne).1
        rw [((P.mem_parses hP).1 ht).2] at this
        exact hAg this
      · rw [ite_eq_right hw]
    rw [z, add_zero]
    exact Gc_flow_of hP hwt τ g IH A y hy

theorem Gc_flow (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (τ : Tree Pc)
    (h : G) (A : Finset G) (y : Pos → Option Sym) (hy : ∀ i ∉ P.scope h, y i = none) :
    ∑ t ∈ P.parses hP h, (if P.word t = y then P.Gc wt τ A t else 0) ≤ P.wOut wt A y :=
  Gc_flow_of hP hwt τ h (fun c _ => cF_flow hP hwt τ c) A y hy

end Program

end FilteredWords
