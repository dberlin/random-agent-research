module

public import FilteredWords.FirstExtrasTree
public import FilteredWords.FirstExtrasComb

@[expose] public section

/-! # Expansion coefficients of note §4

Expanding the expected-measure recursion `M ≤ Gop M + extra` until the first extras gives
`M t ≤ ∑_A cF t A ∏_{g∈A} a g` where `A` is the set of first extras (holes). `cF t A` is the
product of reciprocal multiplicities and position weights of `t` outside the holes; `Gc A t` is the
same with the extra at the top disabled. We prove

* support: a nonzero coefficient forces every hole `g ∈ A` to occur in `t` with the planted subparse,
  and distinct holes to have disjoint scopes (`Good`);
* the expansion inequality (`M_le_expansion`, `Gop_le_expansion`);
* the template flow bound: for a fixed word `y` the coefficients of all parses with word `y` sum to
  at most the position weight of `y` outside the holes (`cF_flow`, `Gc_flow`). -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset

namespace Program

variable {F V Pos Sym G Pc : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (P : Program F V Pos Sym G Pc)
variable [Fintype G] [DecidableEq G] [Fintype Pos] [DecidableEq Pos] [Fintype Pc]
  [DecidableEq (Pos → Option Sym)]

open Classical in
/-- Gates reachable from `c`. -/
noncomputable def reachSet (c : G) : Finset G := univ.filter (P.Reach c)

theorem mem_reachSet {c g : G} : g ∈ P.reachSet c ↔ P.Reach c g := by
  classical
  unfold reachSet; simp

/-- Union of the scopes of the holes. -/
def scopeU (A : Finset G) : Finset Pos := A.biUnion P.scope

/-- Position weight of a word outside the scopes of the holes `A`. -/
noncomputable def wOut (wt : Pos → Sym → ℝ) (A : Finset G) (y : Pos → Option Sym) : ℝ :=
  ∏ i, if i ∈ P.scopeU A then 1 else (y i).elim 1 (wt i)

open Classical in
/-- The extra at the top of `t` as a monomial `a_{gate t}`. -/
noncomputable def ext (τ : Tree Pc) (A : Finset G) (t : Tree Pc) : ℝ :=
  if A = {P.gate t} ∧ P.gate t ∈ P.gates τ ∧ t = P.subAt τ (P.gate t) then 1 else 0

/-- Expansion coefficients (with the extra at the top enabled). -/
noncomputable def cF (wt : Pos → Sym → ℝ) (τ : Tree Pc) : Tree Pc → Finset G → ℝ
  | .leaf π, A => ((P.mult (P.gate (.leaf π)) (P.word (.leaf π)) : ℕ) : ℝ)⁻¹ *
      (if A = ∅ then wordWeight wt (P.word (.leaf π)) else 0) + P.ext τ A (.leaf π)
  | .un π t₁, A => ((P.mult (P.gate (.un π t₁)) (P.word (.un π t₁)) : ℕ) : ℝ)⁻¹ *
      cF wt τ t₁ A + P.ext τ A (.un π t₁)
  | .bin π t₁ t₂, A => ((P.mult (P.gate (.bin π t₁ t₂)) (P.word (.bin π t₁ t₂)) : ℕ) : ℝ)⁻¹ *
      (if A ⊆ P.reachSet (P.child1 π) ∪ P.reachSet (P.child2 π) then
        cF wt τ t₁ (A ∩ P.reachSet (P.child1 π)) * cF wt τ t₂ (A ∩ P.reachSet (P.child2 π))
      else 0) + P.ext τ A (.bin π t₁ t₂)

/-- The body of the coefficient without the top multiplicity and extra. -/
noncomputable def gbody (wt : Pos → Sym → ℝ) (τ : Tree Pc) (A : Finset G) (t : Tree Pc) : ℝ :=
  match t with
  | .leaf _ => if A = ∅ then wordWeight wt (P.word t) else 0
  | .un _ t₁ => P.cF wt τ t₁ A
  | .bin π t₁ t₂ => if A ⊆ P.reachSet (P.child1 π) ∪ P.reachSet (P.child2 π) then
        P.cF wt τ t₁ (A ∩ P.reachSet (P.child1 π)) * P.cF wt τ t₂ (A ∩ P.reachSet (P.child2 π))
      else 0

/-- Expansion coefficients with the extra at the top disabled. -/
noncomputable def Gc (wt : Pos → Sym → ℝ) (τ : Tree Pc) (A : Finset G) (t : Tree Pc) : ℝ :=
  ((P.mult (P.gate t) (P.word t) : ℕ) : ℝ)⁻¹ * P.gbody wt τ A t

theorem cF_eq (wt : Pos → Sym → ℝ) (τ : Tree Pc) (t : Tree Pc) (A : Finset G) :
    P.cF wt τ t A = P.Gc wt τ A t + P.ext τ A t := by
  cases t <;> rfl

variable {P}

theorem wordWeight_nonneg {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a)
    (y : Pos → Option Sym) : 0 ≤ wordWeight wt y := by
  unfold wordWeight
  refine prod_nonneg fun i _ => ?_
  cases y i with
  | none => simp
  | some a => simpa using hwt i a

theorem elim_nonneg {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (o : Option Sym) (i : Pos) :
    0 ≤ o.elim 1 (wt i) := by
  cases o with
  | none => simp
  | some a => simpa using hwt i a

theorem wOut_nonneg {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (A : Finset G)
    (y : Pos → Option Sym) : 0 ≤ P.wOut wt A y := by
  unfold wOut
  refine prod_nonneg fun i _ => ?_
  split_ifs
  · exact zero_le_one
  · exact elim_nonneg hwt _ i

theorem wOut_empty (wt : Pos → Sym → ℝ) (y : Pos → Option Sym) :
    P.wOut wt ∅ y = wordWeight wt y := by
  simp [wOut, scopeU, wordWeight]

theorem ext_nonneg (τ : Tree Pc) (A : Finset G) (t : Tree Pc) : 0 ≤ P.ext τ A t := by
  unfold ext; split_ifs <;> norm_num

theorem cF_nonneg {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (τ : Tree Pc) (t : Tree Pc) :
    ∀ A, 0 ≤ P.cF wt τ t A := by
  induction t with
  | leaf π =>
    intro A
    simp only [cF]
    refine add_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) ?_) (ext_nonneg _ _ _)
    split_ifs
    · exact wordWeight_nonneg hwt _
    · exact le_rfl
  | un π t ih =>
    intro A
    simp only [cF]
    exact add_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (ih A)) (ext_nonneg _ _ _)
  | bin π t₁ t₂ ih₁ ih₂ =>
    intro A
    simp only [cF]
    refine add_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) ?_) (ext_nonneg _ _ _)
    split_ifs
    · exact mul_nonneg (ih₁ _) (ih₂ _)
    · exact le_rfl

theorem gbody_nonneg {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (τ : Tree Pc) (A : Finset G)
    (t : Tree Pc) : 0 ≤ P.gbody wt τ A t := by
  cases t with
  | leaf π =>
    simp only [gbody]; split_ifs
    · exact wordWeight_nonneg hwt _
    · exact le_rfl
  | un π t => exact cF_nonneg hwt τ t A
  | bin π t₁ t₂ =>
    simp only [gbody]; split_ifs
    · exact mul_nonneg (cF_nonneg hwt τ t₁ _) (cF_nonneg hwt τ t₂ _)
    · exact le_rfl

theorem Gc_nonneg {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) (τ : Tree Pc) (A : Finset G)
    (t : Tree Pc) : 0 ≤ P.Gc wt τ A t :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (gbody_nonneg hwt τ A t)

/-! ### Support of the coefficients -/

/-- Every hole occurs in `t` with the planted subparse, and distinct holes have disjoint scopes. -/
def Good (P : Program F V Pos Sym G Pc) (τ t : Tree Pc) (A : Finset G) : Prop :=
  (∀ g ∈ A, g ∈ P.gates t ∧ g ∈ P.gates τ ∧ P.subAt t g = P.subAt τ g) ∧
  (∀ g ∈ A, ∀ g' ∈ A, g ≠ g' → Disjoint (P.scope g) (P.scope g'))

theorem gates_subset_reachSet {t : Tree Pc} (ht : P.Valid t) : P.gates t ⊆ P.reachSet (P.gate t) :=
  fun g hg => P.mem_reachSet.2 (gates_reach ht g hg)

theorem reachSet_scope (hP : P.WF) {c g : G} (hg : g ∈ P.reachSet c) : P.scope g ⊆ P.scope c :=
  reach_scope hP (P.mem_reachSet.1 hg)

theorem reachSet_disjoint (hP : P.WF) {π : Pc} (h2 : P.arity π = 2) :
    Disjoint (P.reachSet (P.child1 π)) (P.reachSet (P.child2 π)) := by
  rw [disjoint_left]
  intro g h1 h2'
  obtain ⟨i, hi⟩ := hP.scope_ne g
  exact disjoint_left.1 (hP.bin_disj π h2) (reachSet_scope hP h1 hi) (reachSet_scope hP h2' hi)

theorem ext_ne_zero {τ : Tree Pc} {A : Finset G} {t : Tree Pc} (h : P.ext τ A t ≠ 0) :
    A = {P.gate t} ∧ P.gate t ∈ P.gates τ ∧ t = P.subAt τ (P.gate t) := by
  unfold ext at h
  by_contra hc
  exact h (by simp [hc])

theorem Good_ext {τ : Tree Pc} {t : Tree Pc}
    (h : P.gate t ∈ P.gates τ ∧ t = P.subAt τ (P.gate t)) : P.Good τ t {P.gate t} := by
  refine ⟨fun g hg => ?_, fun g hg g' hg' hne => ?_⟩
  · rw [mem_singleton] at hg; subst hg
    exact ⟨gate_mem_gates t, h.1, by rw [subAt_self]; exact h.2⟩
  · rw [mem_singleton] at hg hg'; exact absurd (hg.trans hg'.symm) hne

theorem Good_mono {τ t : Tree Pc} {A B : Finset G} (h : P.Good τ t A) (hBA : B ⊆ A) :
    P.Good τ t B :=
  ⟨fun g hg => h.1 g (hBA hg), fun g hg g' hg' hne => h.2 g (hBA hg) g' (hBA hg') hne⟩

/-- Support of the coefficients without the top extra (holes strictly below the top). -/
theorem gbody_support (hP : P.WF) {wt : Pos → Sym → ℝ} {τ : Tree Pc}
    {t : Tree Pc}
    (IH : ∀ s : Tree Pc, s.size < t.size → P.Valid s → ∀ A, P.cF wt τ s A ≠ 0 → P.Good τ s A)
    (ht : P.Valid t) {A : Finset G} (h : P.gbody wt τ A t ≠ 0) :
    P.Good τ t A ∧ P.gate t ∉ A := by
  cases t with
  | leaf π =>
    simp only [gbody] at h
    have hA : A = ∅ := by by_contra hA; exact h (by simp [hA])
    subst hA
    exact ⟨⟨fun g hg => absurd hg (notMem_empty g), fun g hg => absurd hg (notMem_empty g)⟩,
      notMem_empty _⟩
  | un π t₁ =>
    have ht' := ht
    obtain ⟨h1, h2, h3⟩ := ht
    simp only [gbody] at h
    have hg := IH t₁ (by simp [Tree.size]) h3 A h
    have hno := owner_not_mem_un hP ht'
    refine ⟨⟨fun g hgA => ?_, hg.2⟩, fun hm => hno ((hg.1 _ hm).1)⟩
    obtain ⟨a1, a2, a3⟩ := hg.1 g hgA
    have hne : P.owner π ≠ g := fun e => hno (e ▸ a1)
    refine ⟨by simp [a1], a2, ?_⟩
    rw [subAt_un]; simp [hne, a3]
  | bin π t₁ t₂ =>
    have ht' := ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    simp only [gbody] at h
    by_cases hA : A ⊆ P.reachSet (P.child1 π) ∪ P.reachSet (P.child2 π)
    · simp only [hA, ite_true] at h
      have hc1 := IH t₁ (by simp [Tree.size]) h4 _ (left_ne_zero_of_mul h)
      have hc2 := IH t₂ (by simp [Tree.size]) h5 _ (right_ne_zero_of_mul h)
      have hR := reachSet_disjoint hP h1
      have hdg := gates_disjoint_bin hP ht'
      have hs1 : P.gates t₁ ⊆ P.reachSet (P.child1 π) := h2 ▸ gates_subset_reachSet h4
      have hs2 : P.gates t₂ ⊆ P.reachSet (P.child2 π) := h3 ▸ gates_subset_reachSet h5
      have hno1 := owner_not_mem_bin₁ hP ht'
      have hno2 := owner_not_mem_bin₂ hP ht'
      refine ⟨⟨fun g hgA => ?_, fun g hg g' hg' hne => ?_⟩, fun hm => ?_⟩
      · rcases mem_union.1 (hA hgA) with hg1 | hg2
        · obtain ⟨a1, a2, a3⟩ := hc1.1 g (mem_inter.2 ⟨hgA, hg1⟩)
          have hne : P.owner π ≠ g := fun e => hno1 (e ▸ a1)
          refine ⟨by simp [a1], a2, ?_⟩
          rw [subAt_bin]; simp [hne, a1, a3]
        · obtain ⟨a1, a2, a3⟩ := hc2.1 g (mem_inter.2 ⟨hgA, hg2⟩)
          have hne : P.owner π ≠ g := fun e => hno2 (e ▸ a1)
          have hn1 : g ∉ P.gates t₁ := fun hh => disjoint_left.1 hdg hh a1
          refine ⟨by simp [a1], a2, ?_⟩
          rw [subAt_bin]; simp [hne, hn1, a3]
      · have sc : ∀ {x c : G}, x ∈ P.reachSet c → P.scope x ⊆ P.scope c :=
          fun hx => reachSet_scope hP hx
        have hd := hP.bin_disj π h1
        rcases mem_union.1 (hA hg) with a | a <;> rcases mem_union.1 (hA hg') with b | b
        · exact hc1.2 g (mem_inter.2 ⟨hg, a⟩) g' (mem_inter.2 ⟨hg', b⟩) hne
        · exact hd.mono (sc a) (sc b)
        · exact (hd.mono (sc b) (sc a)).symm
        · exact hc2.2 g (mem_inter.2 ⟨hg, a⟩) g' (mem_inter.2 ⟨hg', b⟩) hne
      · rcases mem_union.1 (hA hm) with a | a
        · have r1 := reach_rank hP (P.mem_reachSet.1 a)
          have r2 := hP.rank1 π (by omega)
          simp only [gate_bin] at r1
          omega
        · have r1 := reach_rank hP (P.mem_reachSet.1 a)
          have r2 := hP.rank2 π h1
          simp only [gate_bin] at r1
          omega
    · simp [hA] at h

theorem cF_support (hP : P.WF) {wt : Pos → Sym → ℝ} {τ : Tree Pc} :
    ∀ s : Tree Pc, P.Valid s → ∀ A, P.cF wt τ s A ≠ 0 → P.Good τ s A := by
  intro s
  induction hn : s.size using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  intro hs A h
  rw [cF_eq] at h
  by_cases he : P.ext τ A s = 0
  · rw [he, add_zero] at h
    exact (gbody_support hP (fun s' hs' => ih _ (hn ▸ hs') s' rfl) hs
      (right_ne_zero_of_mul h)).1
  · obtain ⟨rfl, h2⟩ := ext_ne_zero he
    exact Good_ext h2

theorem Gc_support (hP : P.WF) {wt : Pos → Sym → ℝ} {τ : Tree Pc} {t : Tree Pc}
    (ht : P.Valid t) {A : Finset G} (h : P.Gc wt τ A t ≠ 0) : P.Good τ t A ∧ P.gate t ∉ A :=
  gbody_support hP (fun s _ => cF_support hP s) ht (right_ne_zero_of_mul h)

/-! ### The expansion inequality -/

/-- Product of two expansions whose holes live in disjoint gate sets. -/
theorem sum_mul_sum_split (R₁ R₂ : Finset G) (hR : Disjoint R₁ R₂) (f₁ f₂ : Finset G → ℝ)
    (a : G → ℝ) (h₁ : ∀ A, f₁ A ≠ 0 → A ⊆ R₁) (h₂ : ∀ A, f₂ A ≠ 0 → A ⊆ R₂) :
    (∑ A, f₁ A * ∏ g ∈ A, a g) * (∑ A, f₂ A * ∏ g ∈ A, a g) =
      ∑ A, (if A ⊆ R₁ ∪ R₂ then f₁ (A ∩ R₁) * f₂ (A ∩ R₂) else 0) * ∏ g ∈ A, a g := by
  have e1 : ∑ A, f₁ A * ∏ g ∈ A, a g = ∑ A ∈ R₁.powerset, f₁ A * ∏ g ∈ A, a g := by
    symm; apply sum_subset (subset_univ _)
    intro A _ hA
    have : f₁ A = 0 := by by_contra h; exact hA (mem_powerset.2 (h₁ A h))
    simp [this]
  have e2 : ∑ A, f₂ A * ∏ g ∈ A, a g = ∑ A ∈ R₂.powerset, f₂ A * ∏ g ∈ A, a g := by
    symm; apply sum_subset (subset_univ _)
    intro A _ hA
    have : f₂ A = 0 := by by_contra h; exact hA (mem_powerset.2 (h₂ A h))
    simp [this]
  have e3 : ∑ A, (if A ⊆ R₁ ∪ R₂ then f₁ (A ∩ R₁) * f₂ (A ∩ R₂) else 0) * ∏ g ∈ A, a g =
      ∑ A ∈ (R₁ ∪ R₂).powerset, f₁ (A ∩ R₁) * f₂ (A ∩ R₂) * ∏ g ∈ A, a g := by
    rw [← sum_subset (subset_univ ((R₁ ∪ R₂).powerset))]
    · refine sum_congr rfl fun A hA => ?_
      simp [mem_powerset.1 hA]
    · intro A _ hA
      rw [mem_powerset] at hA
      simp [hA]
  rw [e1, e2, e3, sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun p => p.1 ∪ p.2) (fun A => (A ∩ R₁, A ∩ R₂)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_powerset] at hp ⊢
    exact union_subset_union hp.1 hp.2
  · intro A _
    simp only [mem_product, mem_powerset]
    exact ⟨inter_subset_right, inter_subset_right⟩
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    have d1 : p.2 ∩ R₁ = ∅ := disjoint_iff_inter_eq_empty.1 (hR.symm.mono_left hp.2)
    have d2 : p.1 ∩ R₂ = ∅ := disjoint_iff_inter_eq_empty.1 (hR.mono_left hp.1)
    simp only [union_inter_distrib_right, inter_eq_left.2 hp.1, inter_eq_left.2 hp.2, d1, d2,
      union_empty, empty_union]
  · intro A hA
    simp only [mem_powerset] at hA
    simp only [← inter_union_distrib_left, inter_eq_left.2 hA]
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    have d1 : p.2 ∩ R₁ = ∅ := disjoint_iff_inter_eq_empty.1 (hR.symm.mono_left hp.2)
    have d2 : p.1 ∩ R₂ = ∅ := disjoint_iff_inter_eq_empty.1 (hR.mono_left hp.1)
    have dp : Disjoint p.1 p.2 := hR.mono hp.1 hp.2
    simp only [union_inter_distrib_right, inter_eq_left.2 hp.1, inter_eq_left.2 hp.2, d1, d2,
      union_empty, empty_union, prod_union dp]
    ring

theorem extra_eq_sum (τ : Tree Pc) (a : G → ℝ) (t : Tree Pc) :
    P.extra τ a t = ∑ A, P.ext τ A t * ∏ g ∈ A, a g := by
  classical
  rw [sum_eq_single {P.gate t}]
  · unfold extra ext
    by_cases hc : P.gate t ∈ P.gates τ ∧ t = P.subAt τ (P.gate t)
    · rw [ite_eq_left hc, ite_eq_left (⟨rfl, hc⟩ : _ ∧ _)]; simp
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2)]; simp
  · intro A _ hA
    unfold ext
    rw [ite_eq_right (fun h => hA h.1)]; simp
  · intro h; exact absurd (mem_univ _) h

theorem Gop_le_expansion (hP : P.WF) {wt : Pos → Sym → ℝ}
    (τ : Tree Pc) {a : G → ℝ} {M : Tree Pc → ℝ} (hM : ∀ t, 0 ≤ M t) {t : Tree Pc}
    (ht : P.Valid t)
    (IH : ∀ s : Tree Pc, s.size < t.size → P.Valid s →
      M s ≤ ∑ A, P.cF wt τ s A * ∏ g ∈ A, a g) :
    P.Gop wt M t ≤ ∑ A, P.Gc wt τ A t * ∏ g ∈ A, a g := by
  cases t with
  | leaf π =>
    simp [Gop, Gc, gbody]
  | un π t₁ =>
    obtain ⟨h1, h2, h3⟩ := ht
    simp only [Gop, Gc, gbody, mul_assoc, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (IH t₁ (by simp [Tree.size]) h3)
      (inv_nonneg.2 (Nat.cast_nonneg _))
  | bin π t₁ t₂ =>
    have ht' : P.Valid (.bin π t₁ t₂) := ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht
    simp only [Gop, Gc, gbody, mul_assoc, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
    have i1 := IH t₁ (by simp [Tree.size]) h4
    have i2 := IH t₂ (by simp [Tree.size]) h5
    have hs1 : ∀ A, P.cF wt τ t₁ A ≠ 0 → A ⊆ P.reachSet (P.child1 π) := fun A hA =>
      fun g hg => h2 ▸ gates_subset_reachSet h4 ((cF_support hP t₁ h4 A hA).1 g hg).1
    have hs2 : ∀ A, P.cF wt τ t₂ A ≠ 0 → A ⊆ P.reachSet (P.child2 π) := fun A hA =>
      fun g hg => h3 ▸ gates_subset_reachSet h5 ((cF_support hP t₂ h5 A hA).1 g hg).1
    have e := sum_mul_sum_split _ _ (reachSet_disjoint hP h1) (P.cF wt τ t₁) (P.cF wt τ t₂) a
      hs1 hs2
    rw [← e]
    exact mul_le_mul i1 i2 (hM _) ((hM _).trans i1)

theorem M_le_expansion (hP : P.WF) {wt : Pos → Sym → ℝ}
    (τ : Tree Pc) {a : G → ℝ} {M : Tree Pc → ℝ} (hM : ∀ t, 0 ≤ M t)
    (H1 : ∀ t, P.Valid t → M t ≤ P.Gop wt M t + P.extra τ a t) :
    ∀ t, P.Valid t → M t ≤ ∑ A, P.cF wt τ t A * ∏ g ∈ A, a g := by
  intro t
  induction hn : t.size using Nat.strong_induction_on generalizing t with
  | _ n ih =>
  intro ht
  have hG := Gop_le_expansion hP τ hM ht (fun s hs => ih _ (hn ▸ hs) s rfl)
  calc M t ≤ P.Gop wt M t + P.extra τ a t := H1 t ht
    _ ≤ ∑ A, P.Gc wt τ A t * ∏ g ∈ A, a g + ∑ A, P.ext τ A t * ∏ g ∈ A, a g := by
        rw [extra_eq_sum]; linarith
    _ = ∑ A, P.cF wt τ t A * ∏ g ∈ A, a g := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun A _ => ?_
        rw [cF_eq]; ring

theorem Gop_le_expansion' (hP : P.WF) {wt : Pos → Sym → ℝ}
    (τ : Tree Pc) {a : G → ℝ} {M : Tree Pc → ℝ} (hM : ∀ t, 0 ≤ M t)
    (H1 : ∀ t, P.Valid t → M t ≤ P.Gop wt M t + P.extra τ a t) {t : Tree Pc} (ht : P.Valid t) :
    P.Gop wt M t ≤ ∑ A, P.Gc wt τ A t * ∏ g ∈ A, a g :=
  Gop_le_expansion hP τ hM ht (fun s _ hs => M_le_expansion hP τ hM H1 s hs)

end Program

end FilteredWords
