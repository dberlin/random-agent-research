module

public import FilteredWords.PlantingReduce

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Estimator facts of note §2 and the planting step of note §3

Setting: a well-formed program `P`, nonnegative position weights `wt`, a thinning `thin` with the
properties `ThinProps F V W P.vec K thin` (`K > 0`), a root gate `r` and a root test `ℓ` with parse
invariance `P.ParseInv hP r ℓ`. The tape is uniform over `P.Tape hP` (one coin per gate).

* `procX_eq`, `procX_good` (in `PlantingEst`): unfolding of the estimator lists; the lists are good
  lists of distinct parses at their gate, of length at most `nPar g`.
* `flow_sum` (in `PlantingFlow`): flows of the parses of a word sum to one.
* `Ex_meas_procX`: `E[meas (X g) t] = w(word t) Φ(t) [vec t ≠ 0]` for every parse `t` at `g`
  (`vec t ≠ 0` iff all states along `t` are nonzero, `vec_ne_zero_iff_subAt`).
* `Ex_Xw`: unbiasedness `E X_x = w(x)` for accepted `x`.
* `Zhat_eq_sum`, `Xw_nonneg`: `Ẑ = ∑_{x accepted} X_x`, `X_x ≥ 0`.
* `Zhat_eq_zero_iff`: exact zero on every tape.
* `planting`: display (2) (here as an equality turned into the stated inequality) together with
  planted measures `M_τ` and excesses `a_τ` satisfying display (3) in the form `H1`, `H2` used by
  the first-extras theorem of §4. -/

namespace FilteredWords

open Finset

namespace Program

variable {F V Pos Sym G Pc W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
variable (P : Program F V Pos Sym G Pc)
variable [Fintype G] [DecidableEq G] [Fintype Pos] [DecidableEq Pos] [Fintype Pc] [DecidableEq Pc]
  [DecidableEq (Pos → Option Sym)]

/-- The state of a tree is nonzero iff all states along it are nonzero (linearity in each
argument). -/
theorem vec_ne_zero_iff_subAt (t : Tree Pc) :
    P.vec t ≠ 0 ↔ ∀ g ∈ P.gates t, P.vec (P.subAt t g) ≠ 0 :=
  ⟨fun h => P.pl_vec_subAt_ne h, fun h => by
    have := h (P.gate t) (P.pl_gate_mem_gates t); rwa [P.pl_subAt_gate] at this⟩

variable (hP : P.WF) {wt : Pos → Sym → ℝ} (hwt : ∀ i a, 0 ≤ wt i a) {K : ℝ}
  {thin : (n : ℕ) → List (Tree Pc × ℝ) → Coin n → List (Tree Pc × ℝ)}
  (hthin : ThinProps F V W P.vec K thin)

include hwt hthin

open Classical in
lemma pl_M_empty (e : G → Tree Pc) :
    ∀ {s : Tree Pc}, P.Valid s →
      P.pl_M hP wt ∅ e s (thin := thin) =
        wordWeight wt (P.word s) * P.flow s * (if P.vec s ≠ 0 then 1 else 0) := by
  intro s hv
  have hok : P.pl_PlantOK wt ∅ e := ⟨by simp, by simp, by simp, by simp, by simp⟩
  rw [P.pl_EX_notin hP wt hthin hwt hok (Finset.notMem_empty _)]
  by_cases hvs : P.vec s = 0
  · rw [P.pl_EC_zero hP wt hthin hvs]; simp [hvs]
  rw [P.pl_EC_ne hP wt hthin hwt hok hv hvs, ite_eq_left hvs, mul_one]
  cases s with
  | leaf π =>
    rw [pl_Gop_leaf, flow, pl_word_leaf]; ring
  | un π s₁ =>
    have hv1 := (P.pl_valid_un.1 hv).2.2
    have hvs1 : P.vec s₁ ≠ 0 := fun h => hvs (by rw [pl_vec_un, h, map_zero])
    rw [pl_Gop_un, pl_M_empty e hv1, ite_eq_left hvs1, flow, pl_word_un]; ring
  | bin π s₁ s₂ =>
    obtain ⟨-, -, -, hv1, hv2⟩ := P.pl_valid_bin.1 hv
    have hvs1 : P.vec s₁ ≠ 0 := fun h => hvs (by rw [pl_vec_bin, h, map_zero, LinearMap.zero_apply])
    have hvs2 : P.vec s₂ ≠ 0 := fun h => hvs (by rw [pl_vec_bin, h, map_zero])
    rw [pl_Gop_bin, pl_M_empty e hv1, pl_M_empty e hv2, ite_eq_left hvs1, ite_eq_left hvs2, flow,
      P.pl_wordWeight_bin hP wt hv]
    ring

open Classical in
/-- Expected thinned mass of a parse: `E[meas (X g) t] = w(word t) Φ(t) [all states along t
nonzero]`. -/
theorem Ex_meas_procX {g : G} {t : Tree Pc} (ht : t ∈ P.parses hP g) :
    Ex (fun ω : P.Tape hP => meas (P.procX hP wt thin ω g) t) =
      wordWeight wt (P.word t) * P.flow t * (if P.vec t ≠ 0 then 1 else 0) := by
  obtain ⟨hv, hg⟩ := (P.mem_parses hP).1 ht
  subst hg
  rw [← P.pl_M_empty hP hwt hthin (fun _ => t) hv]
  simp [pl_M, pl_D, pl_mu]

omit hwt hthin in
lemma Xw_eq_sum (r : G) (x : Pos → Option Sym) (ω : P.Tape hP)
    (hL : ∀ p ∈ P.procX hP wt thin ω r, p.1 ∈ P.parses hP r) :
    P.Xw hP wt thin r x ω =
      ∑ t ∈ P.parses hP r, if P.word t = x then meas (P.procX hP wt thin ω r) t else 0 := by
  unfold Xw
  have := pl_sum_filter_eq (P.parses hP r) (fun t => decide (P.word t = x)) _ hL
  simp only [decide_eq_true_eq] at this
  convert this using 2

omit hwt in
lemma pl_Xw_eq_sum' (r : G) (x : Pos → Option Sym) (ω : P.Tape hP) :
    P.Xw hP wt thin r x ω =
      ∑ t ∈ (P.parses hP r).filter (fun t => P.word t = x), P.pl_mu hP wt thin ω t := by
  rw [P.Xw_eq_sum hP r x ω (P.procX_good hP wt hthin ω r).1.2.1, sum_filter]
  refine sum_congr rfl fun t ht => ?_
  have hg : P.gate t = r := ((P.mem_parses hP).1 ht).2
  unfold pl_mu; rw [hg]

omit hwt in
open Classical in
lemma pl_Zhat_eq_sum' (r : G) (ℓ : V →ₗ[F] W) (ω : P.Tape hP) :
    P.Zhat hP wt thin r ℓ ω =
      ∑ t ∈ P.parses hP r, if ℓ (P.vec t) ≠ 0 then P.pl_mu hP wt thin ω t else 0 := by
  unfold Zhat
  rw [P.pl_liveMass_eq hP ℓ r (P.procX_good hP wt hthin ω r).1.2.1]
  refine sum_congr rfl fun t ht => ?_
  have hg : P.gate t = r := ((P.mem_parses hP).1 ht).2
  unfold pl_mu; rw [hg]

omit hwt hthin in
lemma pl_acc_live {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ) {t : Tree Pc}
    (ht : t ∈ P.parses hP r) : P.word t ∈ P.acc hP r ℓ ↔ ℓ (P.vec t) ≠ 0 := by
  classical
  unfold acc
  rw [mem_filter]
  constructor
  · rintro ⟨-, t', ht', hw, hl⟩
    exact (hinv t' ht' t ht hw).1 hl
  · intro hl
    exact ⟨mem_image.2 ⟨t, ht, rfl⟩, t, ht, rfl, hl⟩

omit hwt hthin in
lemma pl_acc_parse {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ) {x : Pos → Option Sym}
    (hx : x ∈ P.acc hP r ℓ) {t : Tree Pc} (ht : t ∈ (P.parses hP r).filter (fun t => P.word t = x)) :
    ℓ (P.vec t) ≠ 0 := by
  rw [mem_filter] at ht
  rw [← P.pl_acc_live hP hinv ht.1, ht.2]
  exact hx

omit hwt in
/-- `Ẑ` is the sum of the returned accepted masses. -/
theorem Zhat_eq_sum {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ) (ω : P.Tape hP) :
    P.Zhat hP wt thin r ℓ ω = ∑ x ∈ P.acc hP r ℓ, P.Xw hP wt thin r x ω := by
  classical
  have hL := (P.procX_good hP wt hthin ω r).1.2.1
  unfold Zhat
  rw [P.pl_liveMass_eq hP ℓ r hL]
  simp only [P.Xw_eq_sum hP r _ ω hL]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_ite_eq]
  by_cases hl : ℓ (P.vec t) ≠ 0
  · rw [ite_eq_left hl, ite_eq_left ((P.pl_acc_live hP hinv ht).2 hl)]
  · rw [ite_eq_right hl, ite_eq_right (fun h => hl ((P.pl_acc_live hP hinv ht).1 h))]

omit hwt in
/-- Returned masses are nonnegative. -/
theorem Xw_nonneg (r : G) (x : Pos → Option Sym) (ω : P.Tape hP) :
    0 ≤ P.Xw hP wt thin r x ω := by
  unfold Xw
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  exact ((P.procX_good hP wt hthin ω r).1.1.pos p (List.mem_filter.1 hp).1).le

/-- Unbiasedness: `E X_x = w(x)` for every accepted word. -/
theorem Ex_Xw {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ) {x : Pos → Option Sym}
    (hx : x ∈ P.acc hP r ℓ) : Ex (P.Xw hP wt thin r x) = wordWeight wt x := by
  classical
  have e1 : ∀ ω, P.Xw hP wt thin r x ω =
      ∑ t ∈ (P.parses hP r).filter (fun t => P.word t = x), meas (P.procX hP wt thin ω r) t := by
    intro ω
    rw [P.pl_Xw_eq_sum' hP hthin r x ω]
    refine sum_congr rfl fun t ht => ?_
    have hg : P.gate t = r := ((P.mem_parses hP).1 (mem_filter.1 ht).1).2
    unfold pl_mu; rw [hg]
  rw [show P.Xw hP wt thin r x = fun ω => P.Xw hP wt thin r x ω from rfl, Ex_congr e1, Ex_sum]
  have e2 : ∀ t ∈ (P.parses hP r).filter (fun t => P.word t = x),
      Ex (fun ω : P.Tape hP => meas (P.procX hP wt thin ω r) t) = wordWeight wt x * P.flow t := by
    intro t ht
    rw [P.Ex_meas_procX hP hwt hthin (mem_filter.1 ht).1, (mem_filter.1 ht).2]
    have hvt : P.vec t ≠ 0 := fun h => P.pl_acc_parse hP hinv hx ht (by rw [h, map_zero])
    rw [ite_eq_left hvt, mul_one]
  rw [sum_congr rfl e2, ← mul_sum]
  have hxl : x ∈ P.lang hP r := (mem_filter.1 (by unfold acc at hx; exact hx)).1
  rw [P.flow_sum hP hxl, mul_one]

omit hwt hthin in
lemma pl_vec_mem_span_of_meas {L : List (Tree Pc × ℝ)} {s : Tree Pc} (h : meas L s ≠ 0) :
    P.vec s ∈ Submodule.span F ((fun q : Tree Pc × ℝ => P.vec q.1) '' {q | q ∈ L}) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (pl_mem_of_meas_ne h)
  exact Submodule.subset_span ⟨p, hp, rfl⟩

/-- The retained vectors at every gate span the vectors of all positive-weight parses, on every
tape (note §2). -/
theorem pl_span (ω : P.Tape hP) :
    ∀ {t : Tree Pc}, P.Valid t → 0 < wordWeight wt (P.word t) →
      P.vec t ∈ Submodule.span F
        ((fun q : Tree Pc × ℝ => P.vec q.1) '' {q | q ∈ P.procX hP wt thin ω (P.gate t)}) := by
  intro t hv hw
  -- candidate vectors lie in the span of the retained vectors
  have hX : ∀ g, Submodule.span F ((fun q : Tree Pc × ℝ => P.vec q.1) ''
      {q | q ∈ P.cand wt g (fun h => P.procX hP wt thin ω h)}) ≤
      Submodule.span F ((fun q : Tree Pc × ℝ => P.vec q.1) '' {q | q ∈ P.procX hP wt thin ω g}) := by
    intro g
    rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    have hc := (P.procX_good hP wt hthin ω g).2
    rw [P.procX_eq hP wt thin ω g]
    exact hthin.span _ _ hc.1 hc.2.2 (ω g) p hp
  -- a valid parse at `g` with positive candidate measure has its vector among the candidates
  have hC : ∀ s : Tree Pc, P.Valid s →
      (P.vec s ≠ 0 → 0 < P.Gop wt (P.pl_mu hP wt thin ω) s) →
      P.vec s ∈ Submodule.span F ((fun q : Tree Pc × ℝ => P.vec q.1) ''
        {q | q ∈ P.cand wt (P.gate s) (fun h => P.procX hP wt thin ω h)}) := by
    intro s hs hpos
    by_cases hvs : P.vec s = 0
    · rw [hvs]; exact Submodule.zero_mem _
    · refine P.pl_vec_mem_span_of_meas ?_
      have := P.pl_muC_ne hP wt hthin hwt ω hs hvs
      unfold pl_muC at this
      rw [this]
      exact (hpos hvs).ne'
  have hmu : ∀ c, ∀ q ∈ P.procX hP wt thin ω c, 0 < P.pl_mu hP wt thin ω q.1 := by
    intro c q hq
    have hg : P.gate q.1 = c :=
      ((P.mem_parses hP).1 ((P.procX_good hP wt hthin ω c).1.2.1 q hq)).2
    unfold pl_mu; rw [hg]
    exact pl_meas_pos (P.pl_X_pos hP wt hthin ω c) (List.mem_map.2 ⟨q, hq, rfl⟩)
  have hval : ∀ c, ∀ q ∈ P.procX hP wt thin ω c, P.Valid q.1 ∧ P.gate q.1 = c := fun c q hq =>
    (P.mem_parses hP).1 ((P.procX_good hP wt hthin ω c).1.2.1 q hq)
  refine hX _ ?_
  cases t with
  | leaf π =>
    refine hC _ hv fun _ => ?_
    rw [pl_Gop_leaf]
    exact mul_pos (inv_pos.2 (by exact_mod_cast P.pl_mult_pos hv)) hw
  | un π t₁ =>
    obtain ⟨h1, h2, hv1⟩ := P.pl_valid_un.1 hv
    have ih := pl_span ω hv1 (by rwa [pl_word_un] at hw)
    rw [h2] at ih
    rw [pl_vec_un]
    have hm := Submodule.mem_map_of_mem (f := P.unMap π) ih
    rw [Submodule.map_span] at hm
    refine (Submodule.span_le.2 ?_) hm
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨hq1, hq2⟩ := hval _ q hq
    have hs : P.Valid (.un π q.1) := ⟨h1, hq2, hq1⟩
    exact hC (.un π q.1) hs fun _ => by
      rw [pl_Gop_un]
      exact mul_pos (inv_pos.2 (by exact_mod_cast P.pl_mult_pos hs)) (hmu _ q hq)
  | bin π t₁ t₂ =>
    obtain ⟨h1, h2, h3, hv1, hv2⟩ := P.pl_valid_bin.1 hv
    rw [P.pl_wordWeight_bin hP wt hv] at hw
    have n1 := pl_wordWeight_nonneg hwt (P.word t₁)
    have n2 := pl_wordWeight_nonneg hwt (P.word t₂)
    have hw1 : 0 < wordWeight wt (P.word t₁) := by
      rcases n1.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hw; exact absurd hw (lt_irrefl 0)
    have hw2 : 0 < wordWeight wt (P.word t₂) := by
      rcases n2.lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hw; exact absurd hw (lt_irrefl 0)
    have ih1 := pl_span ω hv1 hw1
    have ih2 := pl_span ω hv2 hw2
    rw [h2] at ih1; rw [h3] at ih2
    rw [pl_vec_bin]
    have hm := Submodule.apply_mem_map₂ (P.binMap π) ih1 ih2
    rw [Submodule.map₂_span_span] at hm
    refine (Submodule.span_le.2 ?_) hm
    rintro _ ⟨_, ⟨q₁, hq₁, rfl⟩, _, ⟨q₂, hq₂, rfl⟩, rfl⟩
    obtain ⟨hq1, hq1'⟩ := hval _ q₁ hq₁
    obtain ⟨hq2, hq2'⟩ := hval _ q₂ hq₂
    have hs : P.Valid (.bin π q₁.1 q₂.1) := ⟨h1, hq1', hq2', hq1, hq2⟩
    exact hC (.bin π q₁.1 q₂.1) hs fun _ => by
      rw [pl_Gop_bin]
      exact mul_pos (inv_pos.2 (by exact_mod_cast P.pl_mult_pos hs))
        (mul_pos (hmu _ q₁ hq₁) (hmu _ q₂ hq₂))

/-- Exact zero on every tape: `Ẑ = 0` iff `Z = 0`. -/
theorem Zhat_eq_zero_iff {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ) (ω : P.Tape hP) :
    P.Zhat hP wt thin r ℓ ω = 0 ↔ P.Zacc hP wt r ℓ = 0 := by
  classical
  rw [P.pl_Zhat_eq_sum' hP hthin r ℓ ω]
  have hwx : ∀ x, 0 ≤ wordWeight wt x := pl_wordWeight_nonneg hwt
  constructor
  · intro hZ
    by_contra hne
    obtain ⟨x, hx, hwx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hxpos : 0 < wordWeight wt x := lt_of_le_of_ne (hwx x) (Ne.symm hwx0)
    have hx' := hx
    unfold acc at hx'
    obtain ⟨-, τ, hτ, hτx, hl⟩ := mem_filter.1 hx'
    obtain ⟨hv, hg⟩ := (P.mem_parses hP).1 hτ
    have hsp := P.pl_span hP hwt hthin ω hv (by rw [hτx]; exact hxpos)
    rw [hg] at hsp
    -- some retained record is live
    have : ∃ q ∈ P.procX hP wt thin ω r, ℓ (P.vec q.1) ≠ 0 := by
      by_contra hno
      push Not at hno
      have hle : Submodule.span F ((fun q : Tree Pc × ℝ => P.vec q.1) ''
          {q | q ∈ P.procX hP wt thin ω r}) ≤ LinearMap.ker ℓ := by
        rw [Submodule.span_le]
        rintro _ ⟨q, hq, rfl⟩
        exact LinearMap.mem_ker.2 (hno q hq)
      exact hl (LinearMap.mem_ker.1 (hle hsp))
    obtain ⟨q, hq, hql⟩ := this
    have hqp : q.1 ∈ P.parses hP r := (P.procX_good hP wt hthin ω r).1.2.1 q hq
    have hpos : 0 < ∑ t ∈ P.parses hP r, if ℓ (P.vec t) ≠ 0 then P.pl_mu hP wt thin ω t else 0 := by
      refine Finset.sum_pos' (fun t _ => ?_) ⟨q.1, hqp, ?_⟩
      · split_ifs
        · exact P.pl_mu_nonneg hP wt hthin ω t
        · exact le_rfl
      · rw [ite_eq_left hql]
        have hg' : P.gate q.1 = r := ((P.mem_parses hP).1 hqp).2
        unfold pl_mu; rw [hg']
        exact pl_meas_pos (P.pl_X_pos hP wt hthin ω r) (List.mem_map.2 ⟨q, hq, rfl⟩)
    exact hpos.ne' hZ
  · intro hZ
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hwx x)).1 hZ
    refine sum_eq_zero fun t ht => ?_
    by_cases hl : ℓ (P.vec t) ≠ 0
    · rw [ite_eq_left hl]
      have hacc := (P.pl_acc_live hP hinv ht).2 hl
      obtain ⟨hv, -⟩ := (P.mem_parses hP).1 ht
      rw [P.pl_mu_telescope hP wt hthin hwt ω hv, h0 _ hacc, zero_mul, zero_mul]
    · rw [ite_eq_right hl]

omit hwt hthin in
lemma pl_extra_nonneg (τ : Tree Pc) {a : G → ℝ} (ha : ∀ g, 0 ≤ a g) (t : Tree Pc) :
    0 ≤ P.extra τ a t := by
  unfold extra
  split_ifs
  · exact ha _
  · exact le_rfl

open Classical in
/-- Planting (note §3, displays (2) and (3)). For an accepted word `x` and each parse `τ` of `x`,
`M τ` (the expected thinned measures under the law planted along `τ`) and `a τ` (the expected
excesses of the forced records) are nonnegative and satisfy `H1` (`M_g ≤ B_g + a_g [e_g]`, with
`B_g ≤ Gop wt M`) and `H2` (`a_g ≤ B_g(L)/K` for every linear test live on `e_g`), and
`E[X_x Ẑ] ≤ w(x) ∑_τ Φ_x(τ) E_τ Ẑ` with `E_τ Ẑ = ∑_{t live at r} M τ t`. -/
theorem planting (hK : 0 < K) {r : G} {ℓ : V →ₗ[F] W} (hinv : P.ParseInv hP r ℓ)
    (x : Pos → Option Sym) (hx : x ∈ P.acc hP r ℓ) :
    ∃ (M : Tree Pc → Tree Pc → ℝ) (a : Tree Pc → G → ℝ),
      (∀ τ ∈ (P.parses hP r).filter (fun τ => P.word τ = x),
        (∀ t, 0 ≤ M τ t) ∧ (∀ g, 0 ≤ a τ g) ∧
        (∀ t, P.Valid t → M τ t ≤ P.Gop wt (M τ) t + P.extra τ (a τ) t) ∧
        (∀ g ∈ P.gates τ, ∀ ℓ' : V →ₗ[F] W, ℓ' (P.vec (P.subAt τ g)) ≠ 0 →
          a τ g ≤ (∑ t ∈ P.parses hP g, if ℓ' (P.vec t) ≠ 0 then P.Gop wt (M τ) t else 0) / K)) ∧
      Ex (fun ω => P.Xw hP wt thin r x ω * P.Zhat hP wt thin r ℓ ω) ≤
        wordWeight wt x * ∑ τ ∈ (P.parses hP r).filter (fun τ => P.word τ = x),
          P.flow τ * ∑ t ∈ P.parses hP r, (if ℓ (P.vec t) ≠ 0 then M τ t else 0) := by
  set T := (P.parses hP r).filter (fun τ => P.word τ = x) with hT
  have hXw : ∀ ω, P.Xw hP wt thin r x ω =
      ∑ τ ∈ T, wordWeight wt x * P.flow τ * P.pl_D hP wt thin (P.gates τ) (P.subAt τ) ω := by
    intro ω
    rw [P.pl_Xw_eq_sum' hP hthin r x ω]
    refine sum_congr rfl fun τ hτ => ?_
    obtain ⟨hτp, hτx⟩ := mem_filter.1 hτ
    rw [P.pl_mu_telescope hP wt hthin hwt ω ((P.mem_parses hP).1 hτp).1, hτx]
  rcases (pl_wordWeight_nonneg hwt x).lt_or_eq with hwpos | hw0
  swap
  · -- zero-weight word: everything vanishes
    refine ⟨fun _ _ => 0, fun _ _ => 0, fun τ _ => ⟨fun _ => le_rfl, fun _ => le_rfl, ?_, ?_⟩, ?_⟩
    · intro t _
      exact add_nonneg (P.pl_Gop_nonneg hwt (fun _ => le_rfl) t)
        (P.pl_extra_nonneg τ (fun _ => le_rfl) t)
    · intro g _ ℓ' _
      refine div_nonneg (sum_nonneg fun t _ => ?_) hK.le
      split_ifs
      · exact P.pl_Gop_nonneg hwt (fun _ => le_rfl) t
      · exact le_rfl
    · have : ∀ ω, P.Xw hP wt thin r x ω * P.Zhat hP wt thin r ℓ ω = 0 := by
        intro ω
        rw [hXw ω, ← hw0]
        simp
      rw [Ex_congr this, ← hw0]
      simp [Ex]
  -- positive weight: the planted laws
  refine ⟨fun τ t => P.pl_M hP wt (P.gates τ) (P.subAt τ) t (thin := thin),
    fun τ g => Ex (fun ω => P.pl_D hP wt thin (P.gates τ) (P.subAt τ) ω *
      P.pl_excAt hP wt hthin (P.subAt τ) ω g), fun τ hτ => ?_, ?_⟩
  · obtain ⟨hτp, hτx⟩ := mem_filter.1 hτ
    obtain ⟨hv, -⟩ := (P.mem_parses hP).1 hτp
    have hl := P.pl_acc_parse hP hinv hx hτ
    have hvτ : P.vec τ ≠ 0 := fun h => hl (by rw [h, map_zero])
    have hwτ : 0 < wordWeight wt (P.word τ) := by rw [hτx]; exact hwpos
    have hok : P.pl_PlantOK wt (P.gates τ) (P.subAt τ) := by
      refine ⟨fun g hg => ?_, fun g hg => P.pl_vec_subAt_ne hvτ g hg, fun g hg π he => ?_,
        fun g hg => (P.pl_subAt_spec hP hv g hg).2.2.1, fun g hg => (P.pl_subAt_spec hP hv g hg).2.2.2⟩
      · exact ⟨(P.pl_subAt_spec hP hv g hg).1, (P.pl_subAt_spec hP hv g hg).2.1⟩
      · have := P.pl_wordWeight_subAt_pos hP hwt hv hwτ g hg
        rwa [he, pl_word_leaf] at this
    refine ⟨fun t => P.pl_M_nonneg hP wt hthin _ _ t, fun g => Ex_nonneg fun ω =>
      mul_nonneg (P.pl_D_nonneg hP wt hthin _ _ ω) (P.pl_excAt_nonneg hP wt hthin _ ω g), ?_, ?_⟩
    · intro t ht
      beta_reduce
      have hB := P.pl_EC_le_Gop hP wt hthin hwt hok ht (thin := thin)
      by_cases hg : P.gate t ∈ P.gates τ
      · refine (P.pl_EX_in hP wt hthin hwt hok hg).trans (add_le_add hB (le_of_eq ?_))
        unfold extra
        by_cases he : t = P.subAt τ (P.gate t)
        · rw [ite_eq_left he, ite_eq_left ⟨hg, he⟩]
        · rw [ite_eq_right he, ite_eq_right (fun h => he h.2)]
      · rw [P.pl_EX_notin hP wt hthin hwt hok hg]
        exact hB.trans (le_add_of_nonneg_right (P.pl_extra_nonneg τ (fun g => Ex_nonneg fun ω =>
          mul_nonneg (P.pl_D_nonneg hP wt hthin _ _ ω) (P.pl_excAt_nonneg hP wt hthin _ ω g)) t))
    · intro g _ ℓ' hℓ'
      beta_reduce
      refine (P.pl_a_le hP wt hthin hK g ℓ' hℓ').trans ?_
      refine div_le_div_of_nonneg_right (sum_le_sum fun t ht => ?_) hK.le
      split_ifs
      · exact P.pl_EC_le_Gop hP wt hthin hwt hok ((P.mem_parses hP).1 ht).1
      · exact le_rfl
  · refine le_of_eq ?_
    have e1 : ∀ ω, P.Xw hP wt thin r x ω * P.Zhat hP wt thin r ℓ ω =
        ∑ τ ∈ T, wordWeight wt x * P.flow τ *
          ∑ t ∈ P.parses hP r, if ℓ (P.vec t) ≠ 0 then
            P.pl_D hP wt thin (P.gates τ) (P.subAt τ) ω * P.pl_mu hP wt thin ω t else 0 := by
      intro ω
      rw [hXw ω, sum_mul, P.pl_Zhat_eq_sum' hP hthin r ℓ ω]
      refine sum_congr rfl fun τ _ => ?_
      rw [mul_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [Ex_congr e1, Ex_sum, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [Ex_const_mul, Ex_sum, mul_assoc]
    congr 2
    refine sum_congr rfl fun t _ => ?_
    exact pl_Ex_ite _ _

end Program

end FilteredWords
